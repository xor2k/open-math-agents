import OMAStatements.S_mo_168559
import Mathlib.GroupTheory.SpecificGroups.Dihedral

open OMA.S_mo_168559
open DihedralGroup

theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  let f : FreeGroup (Fin 2) →* DihedralGroup 0 :=
    FreeGroup.lift fun i => sr (if i = 0 then 0 else 1)
  have hf : f.comp α = 1 := by
    ext i
    simp [α, f, pow_two]
  -- The product of the two reflections is a unit translation.
  -- adapted from `g₀_eq` in proofs/mo-227394.lean.
  have hab : f ab = r 1 := by
    simp [ab, f]
  have hdistinct : ∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
    rintro j k hjk ⟨w, hw⟩
    have h : f ((ab ^ j)⁻¹ * ab ^ k) = 1 := by
      rw [← hw]
      exact DFunLike.congr_fun hf w
    rw [map_mul, map_inv, map_pow, map_pow, hab, r_one_pow, r_one_pow, inv_mul_eq_one] at h
    apply hjk
    have hcast : (j : ℤ) = (k : ℤ) := r.inj h
    exact Int.ofNat_inj.mp hcast
  refine ⟨hdistinct, Subgroup.index_eq_zero_iff_infinite.mpr ?_⟩
  let coset (n : ℕ) : FreeGroup (Fin 2) ⧸ α.range := ↑(ab ^ n)
  apply Infinite.of_injective coset
  intro j k h
  by_contra hjk
  exact hdistinct j k hjk (QuotientGroup.eq.mp h)
