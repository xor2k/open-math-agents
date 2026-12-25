import OMAStatements.S_mo_456023
import Mathlib

open Filter Topology OMA.S_mo_456023

namespace Aux456023

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : AddSubgroup V}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma cont {f : E → V ⧸ L} (hf : f ∈ An E L) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, hU, hx, F, hF, h⟩ := hf x
  have h1 : ContinuousAt F x := (hF.continuousOn).continuousAt (hU.mem_nhds hx)
  have h2 : ContinuousAt (fun y => (F y : V ⧸ L)) x := (continuous_quotient_mk'.continuousAt).comp h1
  exact h2.congr (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => (h y hy).symm)

/-- a discrete subgroup has a gap -/
lemma gap (hL : IsDiscrete (L : Set V)) : ∃ ε > 0, ∀ l ∈ L, ‖l‖ < ε → l = 0 := by
  haveI : DiscreteTopology L := hL.to_subtype
  obtain ⟨ε, h0, h⟩ := Metric.isOpen_singleton_iff.1 (isOpen_discrete ({0} : Set L))
  exact ⟨ε, h0, fun l hl hn => congrArg Subtype.val (h ⟨l, hl⟩ (by simpa [Subtype.dist_eq, dist_eq_norm] using hn))⟩

/-- continuous functions with values in L are constant on preconnected sets -/
lemma const_on (hL : IsDiscrete (L : Set V)) {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {G : X → V}
    (hG : ContinuousOn G S) (h : ∀ x ∈ S, G x ∈ L) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : G x = G y := by
  exact hS.constant_of_mapsTo hL hG h hx hy

lemma lift [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (hL : IsDiscrete (L : Set V)) {f : E → V ⧸ L} (hf : f ∈ An E L) :
    ∃ F : E → V, Differentiable ℂ F ∧ ∀ y, f y = (F y : V ⧸ L) := by
  have cov : IsCoveringMap (QuotientAddGroup.mk (s := L)) := (L.isAddQuotientCoveringMap_of_comm hL).isCoveringMap
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨f, cont hf⟩ 0 v hv
  have hF' : ∀ y, f y = (F y : V ⧸ L) := fun y => (congrFun hF y).symm
  refine ⟨F, fun x => ?_, hF'⟩
  obtain ⟨U, hU, hx, G, hG, h⟩ := hf x
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU x hx
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have hc : ∀ y ∈ Metric.ball x r, F y = G y + (F x - G x) := by
    intro y hy
    have := const_on hL (convex_ball x r).isPreconnected (G := fun y => F y - G y)
      (F.continuous.continuousOn.sub (hG.continuousOn.mono hb))
      (fun z hz => by
        have h1 : (G z : V ⧸ L) = F z := (h z (hb hz)).symm.trans (hF' z)
        have := QuotientAddGroup.eq.1 h1
        rwa [neg_add_eq_sub] at this) hy (Metric.mem_ball_self hr)
    rw [← this]; abel
  have h1 : DifferentiableAt ℂ (fun y => G y + (F x - G x)) x := ((hG.differentiableAt (hU.mem_nhds hx))).add_const _
  exact h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x hr) hc)

lemma of_diff {F : E → V} (hF : Differentiable ℂ F) : (fun y => (F y : V ⧸ L)) ∈ An E L :=
  fun _ => ⟨Set.univ, isOpen_univ, trivial, F, hF.differentiableOn, fun _ _ => rfl⟩

/-- two continuous lifts have the same period -/
lemma period (hL : IsDiscrete (L : Set V)) {F G : ℂ → V} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ t, (F t : V ⧸ L) = G t) : F 1 - F 0 = G 1 - G 0 := by
  have := const_on hL isPreconnected_univ (G := fun t => F t - G t) (hF.sub hG).continuousOn
    (fun t _ => by have := QuotientAddGroup.eq.1 (h t).symm; rwa [neg_add_eq_sub] at this) (Set.mem_univ (1 : ℂ)) (Set.mem_univ 0)
  have h2 : F 1 - G 1 = F 0 - G 0 := this
  rw [sub_eq_sub_iff_add_eq_add] at h2 ⊢
  rw [h2]; abel

lemma path (a b : V ⧸ L) : ∃ f ∈ An ℂ L, f 1 = a ∧ f 0 = b := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
  refine ⟨_, of_diff (F := fun t : ℂ => v + t • (u - v)) (by fun_prop), by simp, by simp⟩

lemma algebraic (hL : IsDiscrete (L : Set V)) (f : ℂ → V ⧸ L) (hf : f ∈ An ℂ L) (a : V ⧸ L) (ha : Tendsto f (cocompact ℂ) (𝓝 a)) (t : ℂ) : f t = f 0 := by
  obtain ⟨F, hF, h⟩ := lift hL hf
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨ε, h0, hg⟩ := gap hL
  have hop : IsOpenMap (QuotientAddGroup.mk (s := L)) := QuotientAddGroup.isOpenMap_coe
  have hn : (QuotientAddGroup.mk (s := L)) '' Metric.ball v (ε / 4) ∈ 𝓝 (QuotientAddGroup.mk (s := L) v) :=
    hop.image_mem_nhds (Metric.ball_mem_nhds v (by positivity))
  have hev := ha hn
  rw [Filter.mem_map, Metric.mem_cocompact_iff_closedBall_compl_subset (c := (0 : ℂ))] at hev
  obtain ⟨r, hr⟩ := hev
  -- parametrise the outside of a disc
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let S : Set ℂ := {w | Real.log R < w.re}
  have hS : IsPreconnected S := (convex_halfSpace_re_gt _).isPreconnected
  have hexp : ∀ w ∈ S, ∃ l ∈ L, ‖F (Complex.exp w) - v - l‖ < ε / 4 := by
    intro w hw
    have h1 : R < ‖Complex.exp w‖ := by rw [Complex.norm_exp]; exact (Real.log_lt_iff_lt_exp hR).1 hw
    have h2 : Complex.exp w ∈ (Metric.closedBall (0 : ℂ) r)ᶜ := by
      rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact lt_of_le_of_lt (le_max_left _ _) h1
    obtain ⟨u, hu, hu2⟩ := hr h2
    rw [h] at hu2
    refine ⟨-u + F (Complex.exp w), QuotientAddGroup.eq.1 hu2, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu
    rwa [show F (Complex.exp w) - v - (-u + F (Complex.exp w)) = u - v by abel]
  choose! l hl hl2 using hexp
  -- l is constant on S
  have hloc : ∀ w ∈ S, ∀ w' ∈ S, ‖F (Complex.exp w) - F (Complex.exp w')‖ < ε / 4 → l w = l w' := by
    intro w hw w' hw' hd
    refine sub_eq_zero.1 (hg _ (L.sub_mem (hl w hw) (hl w' hw')) ?_)
    have e : l w - l w' = (F (Complex.exp w) - F (Complex.exp w')) - (F (Complex.exp w) - v - l w) + (F (Complex.exp w') - v - l w') := by abel
    rw [e]
    calc _ ≤ ‖F (Complex.exp w) - F (Complex.exp w')‖ + ‖F (Complex.exp w) - v - l w‖ + ‖F (Complex.exp w') - v - l w'‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ < ε := by linarith [hl2 w hw, hl2 w' hw']
  have hlc : ContinuousOn l S := by
    intro w hw
    have hc : ContinuousAt (fun w => F (Complex.exp w)) w := (hF.continuous.comp Complex.continuous_exp).continuousAt
    have h1 : ∀ᶠ w' in 𝓝[S] w, l w' = l w := by
      have h2 := (Metric.continuousAt_iff'.1 hc (ε / 4) (by positivity)).filter_mono (nhdsWithin_le_nhds (s := S))
      filter_upwards [h2, self_mem_nhdsWithin] with w' h3 h4
      exact hloc w' h4 w hw (by rwa [dist_eq_norm] at h3)
    exact (continuousWithinAt_const (b := l w)).congr_of_eventuallyEq h1 rfl
  have hw0 : ((Real.log R + 1 : ℝ) : ℂ) ∈ S := by show _ < Complex.re _; rw [Complex.ofReal_re]; linarith
  have hconst : ∀ w ∈ S, l w = l ((Real.log R + 1 : ℝ) : ℂ) := fun w hw => const_on hL hS hlc hl hw hw0
  -- F is bounded
  have hb : Bornology.IsBounded (Set.range F) := by
    have h1 : Bornology.IsBounded (F '' Metric.closedBall 0 R) := ((isCompact_closedBall 0 R).image hF.continuous).isBounded
    refine (h1.union (Metric.isBounded_ball (x := v + l ((Real.log R + 1 : ℝ) : ℂ)) (r := ε / 4))).subset ?_
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
    · exact Or.inl ⟨z, hz, rfl⟩
    · right
      rw [mem_closedBall_zero_iff, not_le] at hz
      have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; linarith
      have hw : Complex.log z ∈ S := by
        show _ < Complex.re _
        rw [Complex.log_re]; exact Real.log_lt_log hR hz
      have := hl2 _ hw
      rw [Complex.exp_log hz0, hconst _ hw] at this
      rw [Metric.mem_ball, dist_eq_norm, ← sub_sub]
      exact this
  rw [h, h, hF.apply_eq_apply_of_bounded hb t 0]

lemma degree (c : (V ⧸ L) →₀ ℤ) : c ∈ AddSubgroup.closure {b | ∃ f ∈ An ℂ L, b = Finsupp.single (f 1) 1 - Finsupp.single (f 0) 1} ↔ (c.sum fun _ n => n) = 0 := by
  constructor
  · intro h
    let deg : ((V ⧸ L) →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ
    have hd : ∀ c, deg c = c.sum fun _ n => n := fun c => rfl
    rw [← hd]
    show c ∈ deg.ker
    refine (AddSubgroup.closure_le _).2 ?_ h
    rintro _ ⟨f, -, rfl⟩
    show deg _ = 0
    rw [map_sub]
    simp only [deg, Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply, sub_self]
  · intro h
    have key : ∀ (x : V ⧸ L) (n : ℤ), Finsupp.single x n - Finsupp.single 0 n ∈
        AddSubgroup.closure {b | ∃ f ∈ An ℂ L, b = Finsupp.single (f 1) (1 : ℤ) - Finsupp.single (f 0) 1} := by
      intro x n
      obtain ⟨f, hf, h1, h0⟩ := path x (0 : V ⧸ L)
      have hs : Finsupp.single (f 1) (1 : ℤ) - Finsupp.single (f 0) 1 ∈
          AddSubgroup.closure {b | ∃ f ∈ An ℂ L, b = Finsupp.single (f 1) (1 : ℤ) - Finsupp.single (f 0) 1} :=
        AddSubgroup.subset_closure ⟨f, hf, rfl⟩
      have := AddSubgroup.zsmul_mem _ hs n
      rw [h1, h0, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one] at this
      exact this
    have e : c = c.sum fun x n => (Finsupp.single x n - Finsupp.single 0 n) := by
      rw [Finsupp.sum_sub, Finsupp.sum_single]
      have : (c.sum fun _ n => Finsupp.single (0 : V ⧸ L) n) = Finsupp.single 0 (c.sum fun _ n => n) := by
        simp only [Finsupp.sum, Finsupp.single_finset_sum]
      rw [this, h, Finsupp.single_zero, sub_zero]
    rw [e]
    exact AddSubgroup.sum_mem _ fun x _ => key x _

end Aux456023

open Filter Topology OMA.S_mo_456023

namespace Aux456023

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : AddSubgroup V}

lemma h0 : Subsingleton (H0 L) := by
  rw [QuotientAddGroup.subsingleton_iff, eq_top_iff]
  intro a _
  obtain ⟨f, hf, h1, h0⟩ := path a (0 : V ⧸ L)
  exact ⟨f, hf, by show f 1 - f 0 = a; rw [h1, h0, sub_zero]⟩

lemma d2_mem (f : ℂ × ℂ → V ⧸ L) (hf : f ∈ An (ℂ × ℂ) L) : d2 L f ∈ An ℂ L := by
  have pb : ∀ g : ℂ → ℂ × ℂ, Differentiable ℂ g → (fun t => f (g t)) ∈ An ℂ L := by
    intro g hg x
    obtain ⟨U, hU, hx, F, hF, h⟩ := hf (g x)
    exact ⟨g ⁻¹' U, hU.preimage hg.continuous, hx, F ∘ g, hF.comp hg.differentiableOn fun _ h => h, fun y hy => h _ hy⟩
  exact (An ℂ L).add_mem ((An ℂ L).sub_mem (pb (fun t => (1 - t, t)) (by fun_prop)) (pb (fun t => (0, t)) (by fun_prop))) (pb (fun t => (t, 0)) (by fun_prop))

lemma bdry : (An (ℂ × ℂ) L).map (d2 L) ≤ Z1 L := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨d2_mem f hf, ?_⟩
  show (f (1 - 1, 1) - f (0, 1) + f (1, 0)) - (f (1 - 0, 0) - f (0, 0) + f (0, 0)) = 0
  simp

lemma z_mem (z : Z1 L) {F : ℂ → V} (h : ∀ t, z.1 t = (F t : V ⧸ L)) : F 1 - F 0 ∈ L := by
  have h1 : z.1 1 - z.1 0 = 0 := z.2.2
  rw [h, h, sub_eq_zero] at h1
  have := QuotientAddGroup.eq.1 h1.symm
  rwa [neg_add_eq_sub] at this

/-- the period map -/
noncomputable def per (hL : IsDiscrete (L : Set V)) : Z1 L →+ L where
  toFun z := ⟨_, z_mem z (lift hL z.2.1).choose_spec.2⟩
  map_zero' := by
    apply Subtype.ext
    have h := (lift hL (0 : Z1 L).2.1).choose_spec
    exact (period hL h.1.continuous (continuous_const (y := (0 : V))) fun t => (h.2 t).symm).trans (sub_self 0)
  map_add' z w := by
    apply Subtype.ext
    have h := (lift hL (z + w).2.1).choose_spec
    have h1 := (lift hL z.2.1).choose_spec
    have h2 := (lift hL w.2.1).choose_spec
    refine (period hL h.1.continuous (h1.1.continuous.add h2.1.continuous) fun t => ?_).trans ?_
    · rw [← h.2 t]
      show z.1 t + w.1 t = _
      rw [h1.2 t, h2.2 t]; rfl
    · simp only [AddSubgroup.coe_add, Pi.add_apply]; abel

lemma per_eq (hL : IsDiscrete (L : Set V)) (z : Z1 L) (F : ℂ → V) (hF : Continuous F) (h : ∀ t, z.1 t = (F t : V ⧸ L)) :
    ((per hL z : L) : V) = F 1 - F 0 := by
  have h1 := (lift hL z.2.1).choose_spec
  exact period hL h1.1.continuous hF fun t => (h1.2 t).symm.trans (h t)

lemma per_surj (hL : IsDiscrete (L : Set V)) : Function.Surjective (per hL) := by
  rintro ⟨l, hl⟩
  have hF : Differentiable ℂ (fun t : ℂ => t • l) := by fun_prop
  refine ⟨⟨fun t => ((t • l : V) : V ⧸ L), of_diff hF, ?_⟩, ?_⟩
  · show (((1 : ℂ) • l : V) : V ⧸ L) - (((0 : ℂ) • l : V) : V ⧸ L) = 0
    simpa using hl
  · apply Subtype.ext
    rw [per_eq hL _ _ hF.continuous fun t => rfl]; simp

lemma per_ker (hL : IsDiscrete (L : Set V)) : (per hL).ker = ((An (ℂ × ℂ) L).map (d2 L)).addSubgroupOf (Z1 L) := by
  ext z
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  constructor
  · intro h
    obtain ⟨F, hF, hz⟩ := lift hL z.2.1
    have h1 := per_eq hL z F hF.continuous hz
    rw [h] at h1
    have h2 : F 1 = F 0 := sub_eq_zero.1 h1.symm
    refine ⟨_, of_diff (F := fun p : ℂ × ℂ => p.1 • F p.2 + p.2 • F (1 - p.1)) ?_, ?_⟩
    · exact (differentiable_fst.smul (hF.comp differentiable_snd)).add (differentiable_snd.smul (hF.comp (differentiable_fst.const_sub 1)))
    · ext t
      rw [hz t]
      show ((_ : V) : V ⧸ L) - ((_ : V) : V ⧸ L) + ((_ : V) : V ⧸ L) = _
      rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
      congr 1
      simp only [sub_sub_cancel, zero_smul, sub_zero, zero_add, add_zero, h2, sub_smul, one_smul]
      abel
  · rintro ⟨f, hf, h⟩
    obtain ⟨F, hF, hf'⟩ := lift hL hf
    apply Subtype.ext
    rw [per_eq hL z (fun t => F (1 - t, t) - F (0, t) + F (t, 0)) ?_ ?_]
    · simp
    · have := hF.continuous
      fun_prop
    · intro t
      rw [← h]
      show f _ - f _ + f _ = _
      rw [hf', hf', hf']; rfl

noncomputable def iso (hL : IsDiscrete (L : Set V)) : H1 L ≃+ L :=
  (QuotientAddGroup.quotientAddEquivOfEq (per_ker hL).symm).trans (QuotientAddGroup.quotientKerEquivOfSurjective (per hL) (per_surj hL))

end Aux456023

theorem OMA.solution : type_of% @OMA.S_mo_456023.main :=
  fun _ _ _ _ hL => ⟨⟨Aux456023.h0, Aux456023.bdry, Aux456023.iso hL, fun z F hF h => Aux456023.per_eq hL z F hF h⟩,
    fun f hf ⟨a, ha⟩ => Aux456023.algebraic hL f hf a ha, Aux456023.degree⟩
