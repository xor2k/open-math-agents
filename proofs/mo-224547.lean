import OMAStatements.S_mo_224547
open scoped Manifold ContDiff Topology
open OMA.S_mo_224547 Set Filter Topology
noncomputable section
namespace Helper

abbrev C := AddCircle (1 : ℝ)

def p : ℂ →+ Torus where
  toFun z := (z.re, z.im)
  map_zero' := by simp
  map_add' := by intros; ext <;> simp

lemma sur : Function.Surjective p := by
  rintro ⟨x,y⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨⟨a,b⟩, rfl⟩

lemma loc : IsLocalHomeomorph p := by
  let h := Complex.equivRealProdCLM.toHomeomorph
  intro z
  obtain ⟨e, he, ee⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) z.re
  obtain ⟨f, hf, ef⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) z.im
  refine ⟨h.toOpenPartialHomeomorph.trans (e.prod f), ⟨trivial, he, hf⟩, ?_⟩
  funext w
  change ((w.re : C), (w.im : C)) = (e w.re, f w.im)
  rw [← ee, ← ef]

abbrev charts : ChartedSpace ℂ Torus where
  atlas := {e | ⇑e.symm = p}
  chartAt x := loc.localInverseAt (sur x).choose
  mem_chart_source x := by
    have h := (loc.localInverseAt (sur x).choose).map_target
      loc.self_mem_localInverseAt_target
    simpa only [loc.localInverseAt_symm, (sur x).choose_spec] using h
  chart_mem_atlas x := loc.localInverseAt_symm _

local instance : ChartedSpace ℂ Torus := charts

lemma liftDiff (e : OpenPartialHomeomorph Torus ℂ) (he : ⇑e.symm = p)
    (f : ℂ → ℂ) (hf : ContDiff ℂ ω f) (z : ℂ) (hz : p (f z) ∈ e.source) :
    ContDiffAt ℂ ω (fun w => e (p (f w))) z := by
  let c := e (p (f z)) - f z
  have hc : p c = 0 := by
    have h := e.left_inv hz
    rw [he] at h
    simp [c, h]
  apply (hf.add (contDiff_const (c := c))).contDiffAt.congr_of_eventuallyEq
  have ht : f z + c ∈ e.target := by simpa [c] using e.map_source hz
  filter_upwards [((hf.continuous.add continuous_const).continuousAt
    (e.open_target.mem_nhds ht))] with w hw
  change e (p (f w)) = f w + c
  have h := e.right_inv hw
  change e (e.symm (f w + c)) = _ at h
  rwa [he, map_add, hc, add_zero] at h

lemma manifold : IsManifold 𝓘(ℂ) ω Torus := by
  apply isManifold_of_contDiffOn
  intro e g he hg z hz
  change ⇑e.symm = p at he
  have h : e.symm z ∈ g.source := hz.1.2
  change ContDiffWithinAt ℂ ω (fun w => g (e.symm w)) _ z
  rw [he] at h ⊢
  exact (liftDiff g hg id contDiff_id z h).contDiffWithinAt

lemma dc : Continuous doubling := by
  change Continuous (fun x : Torus => (2 : ℕ) • x)
  fun_prop

lemma smooth : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω doubling := by
  intro x
  refine contMDiffAt_iff.mpr ⟨dc.continuousAt, ?_⟩
  let e := chartAt ℂ x
  let g := chartAt ℂ (doubling x)
  have he : ⇑e.symm = p := chart_mem_atlas ℂ x
  have hg : ⇑g.symm = p := chart_mem_atlas ℂ (doubling x)
  have h : ∀ w, doubling (e.symm w) = p (w + w) := by
    intro w
    rw [he, map_add]
    exact two_nsmul _
  change ContDiffWithinAt ℂ ω (fun w => g (doubling (e.symm w))) _ (e x)
  simp_rw [h]
  apply (liftDiff g hg (fun w => w + w) (contDiff_id.add contDiff_id) (e x) _).contDiffWithinAt
  rw [← h, e.left_inv (mem_chart_source ℂ x)]
  exact mem_chart_source ℂ _

lemma fin : Finite doubling.ker := by
  let a : Fin 2 → C := fun m => ↑((m.val : ℝ) / ((2 : ℕ) : ℝ) * 1)
  have h : (doubling.ker : Set Torus) ⊆ range a ×ˢ range a := by
    rintro ⟨x,y⟩ hx
    change ((2 : ℕ) • x, (2 : ℕ) • y) = ((0 : C), (0 : C)) at hx
    obtain ⟨m, hm, em⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp (Prod.mk.inj hx).1
    obtain ⟨n, hn, en⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp (Prod.mk.inj hx).2
    exact ⟨⟨⟨m, hm⟩, em⟩, ⟨⟨n, hn⟩, en⟩⟩
  exact ((finite_range a |>.prod (finite_range a)).subset h).to_subtype

lemma cover : IsAddQuotientCoveringMap doubling doubling.ker := by
  have hs : Function.Surjective doubling := by
    intro x
    obtain ⟨z, rfl⟩ := sur x
    refine ⟨p (z / 2), ?_⟩
    change (2 : ℕ) • p (z / 2) = _
    rw [two_nsmul, ← map_add, add_halves]
  letI := fin
  exact (dc.isClosedMap.isQuotientMap dc hs).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (Set.toFinite _).isDiscrete

lemma nose : ¬ ∃ t : Torus → Torus, Continuous t ∧ Function.RightInverse t doubling := by
  rintro ⟨t, ht, hr⟩
  letI := fin
  let d : Torus → doubling.ker := fun x => ⟨x - t (doubling x), by
    change doubling _ = 0
    rw [map_sub, hr (doubling x), sub_self]⟩
  have hd : Continuous d := (continuous_id.sub (ht.comp dc)).subtype_mk _
  have hi : Function.Injective doubling := by
    intro x y he
    have h := congrArg Subtype.val (PreconnectedSpace.constant
      (inferInstance : PreconnectedSpace Torus) hd (x := x) (y := y))
    change x - t (doubling x) = y - t (doubling y) at h
    rw [he] at h
    exact sub_left_inj.mp h
  let u : C := ↑(((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * 1)
  have hu : addOrderOf u = 2 := AddCircle.addOrderOf_div_of_gcd_eq_one
    (m := 1) (n := 2) (by decide) (by decide)
  have hz : (2 : ℕ) • u = 0 := hu ▸ addOrderOf_nsmul_eq_zero u
  have h : doubling (u,0) = doubling 0 := by
    rw [map_zero]
    exact Prod.ext hz (smul_zero _)
  have he : u = 0 := congrArg Prod.fst (hi h)
  simp [he] at hu

end Helper

open Helper

theorem OMA.solution : type_of% @OMA.S_mo_224547.main := by
  letI : LieRing ZeroLieSpace := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ ZeroLieSpace := LieAlgebra.ofAssociativeAlgebra
  letI : ChartedSpace ℂ Torus := charts
  obtain ⟨x, hx⟩ := LieModule.exists_isRegular ℂ ZeroLieSpace ZeroLieSpace
  refine ⟨charts, manifold, inferInstance, smooth, cover, fin, ?_,
    ⟨fun _ => x, contMDiff_const, fun _ => hx⟩, nose⟩
  constructor
  · exact Subsingleton.elim _ _
  · intro I _
    exact disjoint_iff.mpr (Subsingleton.elim _ _)
  · intro I h
    exact (h.1 (Subsingleton.elim _ _)).elim
