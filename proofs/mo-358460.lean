import OMAStatements.S_mo_358460

open scoped BigOperators
open OMA.S_mo_358460 (conv laplacian)

theorem OMA.solution : type_of% @OMA.S_mo_358460.main := by
  intro G _ _ n _ _ ρ w f
  have convolution : S_mo_358460.fourier (conv w f) ρ =
      S_mo_358460.fourier w ρ * S_mo_358460.fourier f ρ := by
    simp only [S_mo_358460.fourier, conv, Finset.sum_smul]
    rw [Finset.sum_mul, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun y => ?_
    change (w g • (ρ g : Matrix n n ℂ)) * (f y • (ρ y : Matrix n n ℂ)) =
      (w g * f (g⁻¹ * (g * y))) • (ρ (g * y) : Matrix n n ℂ)
    rw [inv_mul_cancel_left, map_mul, Matrix.GeneralLinearGroup.coe_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul]
  have laplacian_eq : laplacian w f = fun x => (∑ g, w g) * f x - conv w f x := by
    funext x
    simp only [laplacian, conv, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [laplacian_eq, sub_mul, smul_mul_assoc, one_mul, ← convolution]
  simp only [S_mo_358460.fourier, sub_smul, Finset.sum_sub_distrib, mul_smul, Finset.smul_sum]
