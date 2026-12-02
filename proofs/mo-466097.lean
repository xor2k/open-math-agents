import OMAStatements.S_mo_466097
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466097.main := by
  intro p q m a b
  constructor
  · rintro ⟨c, d, h0, h1⟩ 
    refine ⟨c, fun hmem => ?_⟩
    have key : ∀ w ∈ Submodule.span (ZMod 2) (Set.range (fun k => OMA.S_mo_466097.row (a k) c)),
        ∑ j, w j * d j = 0 := by
      intro w hw
      let φ : (Fin q → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun w => ∑ j, w j * d j
          map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := by intro r x; simp [Finset.mul_sum, mul_assoc] }
      have : Submodule.span (ZMod 2) (Set.range (fun k => OMA.S_mo_466097.row (a k) c)) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact h0 k
      exact this hw
    have := key _ hmem
    rw [this] at h1
    exact zero_ne_one h1
  · rintro ⟨c, hc⟩
    obtain ⟨f, hf1, hf0⟩ := Submodule.exists_le_ker_of_notMem hc
    have hform : ∀ w : Fin q → ZMod 2, f w = ∑ j, w j * f (fun l => if j = l then 1 else 0) := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      simp
    refine ⟨c, fun j => f (fun l => if j = l then 1 else 0), ?_, ?_⟩
    · intro k
      rw [← hform]
      exact hf0 (Submodule.subset_span ⟨k, rfl⟩)
    · rw [← hform]
      generalize f (OMA.S_mo_466097.row b c) = t at hf1 ⊢
      revert t
      decide
