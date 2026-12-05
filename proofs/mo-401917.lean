import OMAStatements.S_mo_401917
open OMA.S_mo_401917

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_401917.main := by
  classical
  intro n a M φ Φ hd hM hφ hΦ
  have hs (X : Phase n) (i : Fin n ⊕ Fin n) : 0 < scale φ Φ X i := by
    cases i <;> first | exact hφ X | exact hΦ X
  constructor
  · intro hc
    choose C hC hb using hc
    refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
    intro X T
    have hT : (∑ i : Fin n ⊕ Fin n, T i • Pi.single i (1 : ℝ)) = T := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Ne.symm hij]
      · simp
    have hcoord (i : Fin n ⊕ Fin n) :
        |T i / scale φ Φ X i| ≤ metricNorm φ Φ X T := by
      have hsq : (T i / scale φ Φ X i)^2 ≤
          ∑ j, (T j / scale φ Φ X j)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (T j / scale φ Φ X j)) (Finset.mem_univ i)
      unfold metricNorm
      calc
        |T i / scale φ Φ X i| = Real.sqrt ((T i / scale φ Φ X i)^2) :=
          (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt hsq
    have hFX (i : Fin n ⊕ Fin n) := hb i X
    generalize fderiv ℝ a X = F at hFX ⊢
    calc
      ‖F T‖ =
          ‖∑ i : Fin n ⊕ Fin n, F (T i • Pi.single i (1 : ℝ))‖ := by
        rw [← map_sum, hT]
      _ ≤ ∑ i : Fin n ⊕ Fin n, ‖F (T i • Pi.single i (1 : ℝ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i, C i * M X * metricNorm φ Φ X T := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        calc
          |T i| * ‖F (Pi.single i 1)‖ ≤
              |T i| * (C i * M X / scale φ Φ X i) :=
            mul_le_mul_of_nonneg_left (hFX i) (abs_nonneg _)
          _ = C i * M X * |T i / scale φ Φ X i| := by
            rw [abs_div, abs_of_pos (hs X i)]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hcoord i)
            (mul_nonneg (hC i) (hM X).le)
      _ = (∑ i, C i) * M X * metricNorm φ Φ X T := by
        simp only [Finset.sum_mul]
  · rintro ⟨C, hC, hc⟩ i
    refine ⟨C, hC, fun X => ?_⟩
    have hm : metricNorm φ Φ X (Pi.single i 1) = 1 / scale φ Φ X i := by
      unfold metricNorm
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, Real.sqrt_sq (div_nonneg zero_le_one (hs X i).le)]
      · intro j _ hji
        simp [hji]
      · simp
    calc
      ‖fderiv ℝ a X (Pi.single i 1)‖ ≤ C * M X * metricNorm φ Φ X (Pi.single i 1) :=
        hc X (Pi.single i 1)
      _ = C * M X / scale φ Φ X i := by rw [hm, mul_one_div]
