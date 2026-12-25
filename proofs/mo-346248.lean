import OMAStatements.S_mo_346248
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346248.main := by
  intro K V W _ _ _ _ _ a b c d mul hc hd ⟨x0, hx0⟩ hno ⟨z, hz0, hz1⟩
  refine ⟨z, fun hmem => ?_⟩
  have hb : ∀ x, b x = b x0 * a x := by
    intro x
    by_contra hne
    apply hno
    have hay : a (x - (a x) • x0) = 0 := by
      rw [map_sub, map_smul, hx0, smul_eq_mul, mul_one, sub_self]
    have hby : b (x - (a x) • x0) ≠ 0 := by
      rw [map_sub, map_smul, smul_eq_mul]
      intro h
      apply hne
      linear_combination h
    refine ⟨(b (x - (a x) • x0))⁻¹ • (x - (a x) • x0), ?_, ?_⟩
    · rw [map_smul, hay, smul_zero]
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hby]
  have hle : Submodule.span K {w | ∃ x y, mul x y = w} ≤ LinearMap.ker (d - (b x0)^2 • c) := by
    rw [Submodule.span_le]
    rintro w ⟨x, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hc, hd]
    rw [hb x, hb y]
    ring
  have h := hle hmem
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hz0, hz1] at h
  norm_num at h
