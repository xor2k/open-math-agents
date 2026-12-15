import OMAStatements.S_mo_371620

open Filter Topology OMA.S_mo_371620
open scoped Manifold ContDiff
noncomputable section
namespace OMA_Helpers

abbrev V := Plane 1
abbrev E := Model 1
abbrev C := AddCircle (1 : ℝ)
abbrev T := C × C
universe u
abbrev X := ULift.{u} Bool × T

def L : V ≃L[ℝ] ℝ := PiLp.equivOfUnique _ _ _

-- The horizontal line projects to a line of irrational slope on the torus.
def shear : E ≃ₜ ℝ × ℝ where
  toFun x := (L x.1, Real.sqrt 2 * L x.1 + x.2)
  invFun y := (L.symm y.1, y.2 - Real.sqrt 2 * y.1)
  left_inv x := by simp
  right_inv y := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def P : E →+ T where
  toFun x := ((shear x).1, (shear x).2)
  map_zero' := by simp [shear]
  map_add' x y := by
    ext <;> simp [shear, mul_add, add_add_add_comm]

theorem onto : Function.Surjective P := by
  rintro ⟨a,b⟩
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨shear.symm (s,t), by simp [P]⟩

theorem loc : IsLocalHomeomorph P := by
  have h : IsLocalHomeomorph (fun z : ℝ × ℝ => ((z.1 : C), (z.2 : C))) := by
    intro z
    obtain ⟨e,he,fe⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) z.1
    obtain ⟨f,hf,ff⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) z.2
    exact ⟨e.prod f, ⟨he,hf⟩, by funext a; exact Prod.ext (congrFun fe _) (congrFun ff _)⟩
  exact h.comp shear.isLocalHomeomorph

def line : V →+ T where
  toFun u := P (u,0)
  map_zero' := map_zero P
  map_add' u v := by simpa using map_add P (u,0) (v,0)

theorem inj : Function.Injective line := by
  apply (injective_iff_map_eq_zero _).2
  intro u hu
  have h₁ : (↑(L u) : C) = 0 := congrArg Prod.fst hu
  have h₂ : (↑(Real.sqrt 2 * L u + 0) : C) = 0 := congrArg Prod.snd hu
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h₁
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff _).mp h₂
  simp only [zsmul_eq_mul, mul_one, add_zero] at hn hm
  by_cases h : n = 0
  · apply L.injective
    simp [← hn,h]
  · exact (irrational_sqrt_two.ne_rational m n ((eq_div_iff (by exact_mod_cast h)).2
      (by rw [hn,hm]))).elim

theorem lifts (t : T) : ∃ d : OpenPartialHomeomorph T E, t ∈ d.source ∧
    ∀ z, d.symm z = P z := by
  obtain ⟨z,rfl⟩ := onto t
  obtain ⟨e,he,h⟩ := loc z
  exact ⟨e.symm, by rw [h]; exact e.map_source he, fun w => (congrFun h w).symm⟩

def d (t : T) := (lifts t).choose

theorem ds (t : T) : t ∈ (d t).source := (lifts t).choose_spec.1
theorem di (t : T) (z : E) : (d t).symm z = P z := (lifts t).choose_spec.2 z

-- Each chart has source in one copy, but its total function ignores the copy label.
def chart (x : X) : OpenPartialHomeomorph X E where
  toFun y := d x.2 y.2
  invFun z := (x.1, (d x.2).symm z)
  source := {x.1} ×ˢ (d x.2).source
  target := (d x.2).target
  map_source' _ hy := (d x.2).map_source hy.2
  map_target' _ hz := ⟨rfl, (d x.2).map_target hz⟩
  left_inv' _ hy := Prod.ext (Eq.symm hy.1) ((d x.2).left_inv hy.2)
  right_inv' _ hz := (d x.2).right_inv hz
  open_source := (isOpen_discrete _).prod (d x.2).open_source
  open_target := (d x.2).open_target
  continuousOn_toFun := (d x.2).continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2)
  continuousOn_invFun := continuousOn_const.prodMk (d x.2).continuousOn_symm

instance cs : ChartedSpace E X where
  atlas := Set.range chart
  chartAt := chart
  mem_chart_source x := ⟨rfl,ds x.2⟩
  chart_mem_atlas x := ⟨x,rfl⟩

theorem formula (t : T) (z : E) (hz : P z ∈ (d t).source) :
    ∀ᶠ w in 𝓝 z, d t (P w) = d t (P z) + (w - z) := by
  have ht := (d t).map_source hz
  have h : Continuous (fun w : E => d t (P z) + (w - z)) := by fun_prop
  filter_upwards [h.continuousAt.eventually ((d t).open_target.eventually_mem
    (show d t (P z) + (z - z) ∈ (d t).target by simpa using ht))] with w hw
  have he := (d t).right_inv hw
  have hl := (d t).left_inv hz
  rw [di] at hl
  change d t ((d t).symm (d t (P z) + (w - z))) = _ at he
  rw [di, map_add, hl, map_sub, add_sub_cancel] at he
  exact he

instance man : IsManifold 𝓘(ℝ,E) ∞ X := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  have hz' : (d x.2).symm z ∈ (d y.2).source := hz.1.2.2
  rw [di] at hz'
  change ContDiffWithinAt ℝ ∞ (fun w => d y.2 ((d x.2).symm w)) _ z
  simp only [di]
  exact ((show ContDiff ℝ ∞ (fun w : E => d y.2 (P z) + (w - z)) by fun_prop).contDiffAt.congr_of_eventuallyEq
    (formula y.2 z hz')).contDiffWithinAt

theorem chart_good (p : X) : IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chart p) p := by
  let F : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) X E ∞ :=
    { toPartialEquiv := (chart p).toPartialEquiv
      open_source := (chart p).open_source
      open_target := (chart p).open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  exact ⟨F,mem_chart_source E p,fun _ _ => rfl⟩

theorem trans_good (g : V → V) (u c : V) (h : ∀ᶠ v in 𝓝 u, g v = c + (v - u)) :
    IsLocalDiffeomorphAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ g u := by
  obtain ⟨s,hs,ho,hu⟩ := mem_nhds_iff.mp h
  let F : PartialDiffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) V V ∞ :=
    { toFun := fun v => c + (v - u)
      invFun := fun v => (v - c) + u
      source := s
      target := {v | (v - c) + u ∈ s}
      map_source' := by intro v hv; change c + (v - u) - c + u ∈ s; simpa
      map_target' := fun _ h => h
      left_inv' := by intro v _; simp
      right_inv' := by intro v _; simp
      open_source := ho
      open_target := ho.preimage (show Continuous (fun v => (v - c) + u) by fun_prop)
      contMDiffOn_toFun := (show ContDiff ℝ ∞ (fun v => c + (v - u)) by fun_prop).contMDiff.contMDiffOn
      contMDiffOn_invFun := (show ContDiff ℝ ∞ (fun v => (v - c) + u) by fun_prop).contMDiff.contMDiffOn }
  exact ⟨F,hu,fun _ hv => hs hv⟩

-- Exchange the two points over zero. Conjugating translations by this involution
-- changes the copy label along a leaf without changing any chart coordinates.
open Classical in
def twist (x : X) : X := (if x.2 = 0 then ⟨!x.1.down⟩ else x.1, x.2)

@[simp] theorem twice (x : X) : twist (twist x) = x := by
  rcases x with ⟨⟨b⟩,t⟩
  by_cases h : t = 0 <;> simp [twist,h]

def leaf (x : X) (u : V) : X := twist ((twist x).1, x.2 + line u)

theorem leaf_zero (x : X) : leaf x 0 = x := by
  unfold leaf
  rw [map_zero,add_zero]
  exact twice x

theorem leaf_add (x : X) (u v : V) : leaf (leaf x u) v = leaf x (u + v) := by
  have he : (leaf x u).2 = x.2 + line u := rfl
  rw [leaf,he,leaf,twice,leaf,map_add,add_assoc]

theorem fol : PlaneFoliation 1 leaf := by
  refine ⟨?_,fun x => ⟨0, leaf_zero x⟩,?_,?_⟩
  · intro x u v h
    exact inj (add_left_cancel (show x.2 + line u = x.2 + line v from congrArg Prod.snd h))
  · rintro x _ ⟨u,rfl⟩
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨u+v,(leaf_add x u v).symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v-u, by rw [leaf_add,add_sub_cancel]⟩
  · intro p
    refine ⟨chart p,chart_good p,?_⟩
    filter_upwards [(chart p).open_source.mem_nhds (mem_chart_source E p)] with q hq
    rintro x u rfl
    obtain ⟨z,hz⟩ := onto x.2
    have H : ∀ v, P (z + (v,(0:ℝ))) = (leaf x v).2 := by
      intro v
      rw [map_add,hz]
      rfl
    have hh : P (z + (u,(0:ℝ))) ∈ (d p.2).source := by rw [H]; exact hq.2
    have hc : Continuous (fun v : V => z + (v,(0:ℝ))) := by fun_prop
    have he : ∀ᶠ v in 𝓝 u, chart p (leaf x v) = chart p (leaf x u) + (v-u, (0:ℝ)) := by
      filter_upwards [hc.continuousAt.eventually (formula p.2 _ hh)] with v hv
      change d p.2 (P (z + (v,0))) = d p.2 (P (z + (u,0))) + (z + (v,0) - (z + (u,0))) at hv
      rw [H,H,add_sub_add_left_eq_sub] at hv
      rw [Prod.mk_sub_mk,sub_self] at hv
      exact hv
    exact ⟨trans_good _ u (chart p (leaf x u)).1 (he.mono fun _ h => congrArg Prod.fst h),
      he.mono fun _ h => by rw [h,Prod.snd_add,add_zero]⟩

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371620.main) := by
  intro h
  obtain ⟨a,ha,_,hc,_,hr⟩ := h 1 X leaf fol
  let x : X := (⟨false⟩,0)
  obtain ⟨u,hu⟩ := exists_ne (0 : V)
  have hn : line u ≠ 0 := by
    intro he
    exact hu (inj (he.trans (map_zero line).symm))
  obtain ⟨v,hv⟩ := (show leaf x u ∈ Set.range (fun w => a w x) by
    rw [hr x]
    exact ⟨u,rfl⟩)
  -- The copy label of a continuous orbit is constant.
  have hcont : Continuous (fun w => (a w x).1) :=
    (hc.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have he : (a v x).1 = (a 0 x).1 :=
    isPreconnected_univ.constant hcont.continuousOn (Set.mem_univ v) (Set.mem_univ 0)
  change a v x = leaf x u at hv
  rw [hv,ha] at he
  simp [leaf,twist,x,hn] at he
