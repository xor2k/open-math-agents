import OMAStatements.S_mo_168559
import Mathlib

open OMA.S_mo_168559 in
theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  let f : FreeGroup (Fin 2) →* DihedralGroup 0 :=
    FreeGroup.lift fun i => DihedralGroup.sr (i.val : ZMod 0)
  have hα : ∀ x ∈ α.range, f x = 1 := by
    rintro _ ⟨y, rfl⟩
    have : f.comp α = 1 := by
      apply FreeGroup.ext_hom
      intro i
      simp [f, α, pow_two]
    exact DFunLike.congr_fun this y
  have hab : f ab = DihedralGroup.r 1 := by
    simp [f, ab]
  have hpow : ∀ k : ℕ, f (ab ^ k) = DihedralGroup.r (k : ZMod 0) := by
    intro k; rw [map_pow, hab, DihedralGroup.r_one_pow]
  have h1 : ∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
    intro j k hjk hmem
    have := hα _ hmem
    rw [map_mul, map_inv, hpow, hpow] at this
    simp at this
    rw [DihedralGroup.one_def, DihedralGroup.r.injEq] at this
    have h3 : (-(j:ℤ) + k : ℤ) = 0 := by exact_mod_cast this
    omega
  refine ⟨h1, ?_⟩
  by_contra hne
  have hfin := Subgroup.index_ne_zero_iff_finite.mp hne
  have hinj : Function.Injective (fun k : ℕ => (QuotientGroup.mk (ab ^ k) : FreeGroup (Fin 2) ⧸ α.range)) := by
    intro j k h
    by_contra hjk
    exact h1 j k hjk (QuotientGroup.eq.mp h)
  have := Finite.of_injective _ hinj
  exact not_finite ℕ
