import OMAStatements.S_mo_481108
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_481108.main := by
  intro C hC
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C ^ 2) 1)
  have hn₁ : 1 < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hd : 2 ≤ n + 1 := by
    have : 1 < n := by exact_mod_cast hn₁
    omega
  have hC₂ : C ^ 2 < (↑(n + 1) : ℝ) := by
    have : C ^ 2 < (n : ℝ) := (le_max_left _ _).trans_lt hn
    push_cast
    linarith
  refine ⟨n + 1, hd, (Real.lt_sqrt hC.le).2 hC₂, ?_, ?_⟩
  · intro N φ
    have hN : ¬ Function.Injective N := by
      intro hi
      have h := LinearMap.finrank_le_finrank_of_injective hi
      simp only [finrank_euclideanSpace_fin] at h
      omega
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hN
    let u : EuclideanSpace ℝ (Fin (n + 1)) := (‖a - b‖⁻¹ : ℝ) • (a - b)
    have hu : ‖u‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hne)
    have hNu : N u = 0 := by simp [u, hab]
    have hNneg : N (-u) = N u := by simp [hNu]
    have hdiam : ‖u - (-u)‖ = 2 := by
      rw [sub_neg_eq_add, ← two_smul ℝ u, norm_smul, hu]
      norm_num
    have htriangle := dist_triangle u (φ (N u)) (-u)
    rw [dist_comm (φ (N u)) (-u)] at htriangle
    simp only [dist_eq_norm, hdiam] at htriangle
    by_cases h : 1 ≤ ‖u - φ (N u)‖
    · exact ⟨u, hu.le, h⟩
    · refine ⟨-u, by simpa only [norm_neg] using hu.le, ?_⟩
      rw [hNneg]
      linarith
  · let N (i : Fin (n + 1)) :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun x => WithLp.toLp 2 (fun j => x (i.succAbove j))
        map_add' := by
          intro x y
          ext j
          rfl
        map_smul' := by
          intro c x
          ext j
          rfl }
    let φ (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (i.insertNth 0 (fun j => y j))
    refine ⟨N, φ, ?_⟩
    intro x hx
    have herror (i : Fin (n + 1)) : ‖x - φ i (N i x)‖ = |x i| := by
      have heq : x - φ i (N i x) = PiLp.single 2 i (x i) := by
        ext j
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
        · simp [φ, PiLp.sub_apply]
        · simp [φ, N, PiLp.sub_apply, Fin.succAbove_ne]
      rw [heq, PiLp.norm_single, Real.norm_eq_abs]
    simp only [herror]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
      (fun i => |x i|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← EuclideanSpace.real_norm_sq_eq] at hcs
    have hdpos : 0 < (↑(n + 1) : ℝ) := by positivity
    have hsum : (∑ i, |x i|) ≤ Real.sqrt (↑(n + 1) : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have hx₂ : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      exact hcs.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx₂ hdpos.le)
    have hs : 0 < Real.sqrt (↑(n + 1) : ℝ) := Real.sqrt_pos.2 hdpos
    calc
      _ ≤ (1 / (↑(n + 1) : ℝ)) * Real.sqrt (↑(n + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
        field_simp
        nlinarith [Real.sq_sqrt hdpos.le]
