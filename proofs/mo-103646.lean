import OMAStatements.S_mo_103646
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open OMA.S_mo_103646 Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace ContourProof

private theorem paths : PathConnectedSpace Direction := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  apply Module.one_lt_rank_of_one_lt_finrank
  simp [Space]

private theorem quotientPaths (s : Setoid Direction) : PathConnectedSpace (Quotient s) := by
  let := paths
  constructor
  · infer_instance
  · intro x y
    induction x using Quotient.inductionOn with
    | _ n =>
      induction y using Quotient.inductionOn with
      | _ m => exact (PathConnectedSpace.joined n m).map continuous_quotient_mk'

private theorem closedClasses (s : Setoid Direction) :
    T1Space (Quotient s) ↔ ∀ n : Direction, IsClosed {m | s.r m n} := by
  have H (n : Direction) : IsClosed ({Quotient.mk s n} : Set (Quotient s)) ↔
      IsClosed {m | s.r m n} := by
    rw [isQuotientMap_quotient_mk'.isClosed_preimage.symm]
    have e : Quotient.mk s ⁻¹' ({Quotient.mk s n} : Set (Quotient s)) =
        {m | s.r m n} := Set.ext fun _ => Quotient.eq
    exact iff_of_eq (congrArg IsClosed e)
  constructor
  · intro h n
    exact (H n).mp isClosed_singleton
  · intro h
    constructor
    intro x
    induction x using Quotient.inductionOn with
    | _ n => exact (H n).mpr (h n)

private theorem compareTypes (f : Space → ℝ) (k j : ℕ∞ω) (hj : j ≤ k) :
    ∃ q : Quotient (types f k) → Quotient (types f j),
      IsQuotientMap q ∧ ∀ n, q (Quotient.mk (types f k) n) = Quotient.mk (types f j) n := by
  refine ⟨Quotient.map id ?_, ?_, fun _ => rfl⟩
  · rintro n m ⟨h, h₁, h₂, hp, hc⟩
    exact ⟨h, h₁.of_le hj, h₂.of_le hj, hp, hc⟩
  · exact IsQuotientMap.of_comp_isQuotientMap isQuotientMap_quotient_mk'
      (show IsQuotientMap (Quotient.mk (types f j)) from isQuotientMap_quotient_mk')

noncomputable def L : Space →L[ℝ] ℝ := EuclideanSpace.proj 0

noncomputable def axis (i : Fin 3) : Direction :=
  ⟨EuclideanSpace.single i 1, by simp⟩

private theorem reg : RegularLevel L := by
  refine ⟨L.contDiff, fun x _ => ?_⟩
  rw [L.hasFDerivAt.fderiv]
  intro y
  exact ⟨EuclideanSpace.single 0 y, by simp [L]⟩

open scoped Submodule

private theorem emptyCase (n : Direction) (h : L n.val ≠ 0) : contour L n = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
  rw [L.hasFDerivAt.fderiv] at hx
  exact h hx

private theorem same (k : ℕ∞ω) (n m : Direction) (h : L n.val = 0 ↔ L m.val = 0) :
    Quotient.mk (types L k) n = Quotient.mk (types L k) m := by
  let u := (ℝ ∙ (n.val - m.val))ᗮ.reflection
  have hu : u n.val = m.val :=
    Submodule.reflection_sub ((mem_sphere_zero_iff_norm.mp n.property).trans
      (mem_sphere_zero_iff_norm.mp m.property).symm)
  let g := u.toContinuousLinearEquiv
  have hp : g.toHomeomorph '' plane n = plane m := by
    ext y
    obtain ⟨x, rfl⟩ := u.surjective y
    change u x ∈ u '' plane n ↔ ⟪m.val, u x⟫ = 0
    rw [← hu, u.inner_map_map]
    constructor
    · rintro ⟨z, hz, he⟩
      exact u.injective he ▸ (show ⟪n.val, z⟫ = 0 from hz)
    · exact fun hx => ⟨x, hx, rfl⟩
  apply Quotient.sound
  refine ⟨g.toHomeomorph, g.toContinuousLinearMap.contDiff,
    g.symm.toContinuousLinearMap.contDiff, hp, ?_⟩
  by_cases hn : L n.val = 0
  · have hm := h.mp hn
    have e (x : Space) : ⟪(axis 0).val, x⟫ = L x := by
      simp [axis, EuclideanSpace.inner_single_left, L]
    have fixAxis : u (axis 0).val = (axis 0).val := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, e, map_sub, hn, hm, sub_zero]
    have invariant (x : Space) : L (u x) = L x := by
      rw [← e, ← e, ← fixAxis, u.inner_map_map, fixAxis]
    have proj (x : Space) : u (project n x) = project m (u x) := by
      simp only [project, map_sub, map_smul, ← hu, u.inner_map_map]
    change u '' contour L n = contour L m
    unfold contour
    simp only [L.hasFDerivAt.fderiv, hn, hm, and_true]
    rw [image_image]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨u x, (invariant x).trans hx, (proj x).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := u.surjective z
      exact ⟨x, (invariant x).symm.trans hz, proj x⟩
  · rw [emptyCase n hn, emptyCase m (mt h.mpr hn), image_empty]

end ContourProof

open ContourProof

theorem OMA.solution : type_of% @OMA.S_mo_103646.main := by
  constructor
  · intro f _ k
    exact ⟨inferInstance, quotientPaths _, closedClasses _, compareTypes f k⟩
  refine ⟨L, reg, ?_⟩
  intro k
  let s := types L k
  let q := Quotient.mk s
  let a := q (axis 0)
  let b := q (axis 1)
  have ha : L (axis 0).val ≠ 0 := by simp [L, axis]
  have hb : L (axis 1).val = 0 := by simp [L, axis, PiLp.single_apply]
  have iffEmpty (n : Direction) : q n = a ↔ contour L n = ∅ := by
    constructor
    · intro he
      obtain ⟨g, _, _, _, hc⟩ := Quotient.exact (show Quotient.mk (types L k) n =
        Quotient.mk (types L k) (axis 0) from he)
      rw [emptyCase _ ha] at hc
      exact Set.image_eq_empty.mp hc
    · intro he
      apply same
      refine iff_of_false ?_ ha
      intro hn
      have hz : project n 0 ∈ contour L n :=
        ⟨0, ⟨map_zero L, by rw [L.hasFDerivAt.fderiv, hn]⟩, rfl⟩
      rw [he] at hz
      exact hz
  have iffNe (n : Direction) : q n = a ↔ L n.val ≠ 0 := by
    constructor
    · intro h hn
      have hz : project n 0 ∈ contour L n :=
        ⟨0, ⟨map_zero L, by rw [L.hasFDerivAt.fderiv, hn]⟩, rfl⟩
      rw [(iffEmpty n).mp h] at hz
      exact hz
    · exact fun h => (iffEmpty n).mpr (emptyCase _ h)
  have hab : a ≠ b := fun he => (iffNe (axis 1)).mp he.symm hb
  have cover (c : Quotient s) : c = a ∨ c = b := by
    induction c using Quotient.inductionOn with
    | _ n =>
      by_cases hn : L n.val = 0
      · exact Or.inr (same k n (axis 1) (iff_of_true hn hb))
      · exact Or.inl ((iffNe n).mpr hn)
  have op : IsOpen ({a} : Set (Quotient s)) := by
    have eq : q ⁻¹' {a} = {n : Direction | L n.val ≠ 0} := Set.ext iffNe
    have qm : IsQuotientMap q := isQuotientMap_quotient_mk'
    rw [← qm.isOpen_preimage, eq]
    exact isOpen_ne_fun (L.continuous.comp continuous_subtype_val) continuous_const
  refine ⟨a, b, hab, cover, op, ?_, iffEmpty⟩
  intro ob
  let := quotientPaths s
  have comp : ({a} : Set (Quotient s))ᶜ = {b} := by
    ext x
    change x ≠ a ↔ x = b
    exact ⟨fun h => (cover x).resolve_left h, fun h e => hab (e.symm.trans h)⟩
  have cl : IsClosed ({a} : Set (Quotient s)) := isOpen_compl_iff.mp (comp.symm ▸ ob)
  rcases isClopen_iff.mp ⟨cl, op⟩ with h | h
  · exact Set.singleton_ne_empty a h
  · exact hab (show b ∈ ({a} : Set (Quotient s)) from h.symm ▸ mem_univ b).symm
