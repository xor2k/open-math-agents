import OMAStatements.S_mo_270303

open Finset OMA.S_mo_270303

private lemma ratio_bound {u v : ℂ} {t : ℝ} {K j : ℕ}
    (ht : 1 < t) (hK : ‖u‖ + t * ‖v‖ ≤ (t - 1) * K)
    (hj : K ≤ j) (hv : v + j ≠ 0) : ‖(u + j) / (v + j)‖ ≤ t := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht.le
  have hKj : (K : ℝ) ≤ j := by exact_mod_cast hj
  have hj' : ‖u‖ + t * ‖v‖ ≤ (t - 1) * j :=
    hK.trans (mul_le_mul_of_nonneg_left hKj (sub_nonneg.mpr ht.le))
  have hlow : (j : ℝ) ≤ ‖v + (j : ℂ)‖ + ‖v‖ := by
    simpa only [add_sub_cancel_left, Complex.norm_natCast] using norm_sub_le (v + (j : ℂ)) v
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hv)]
  calc
    ‖u + (j : ℂ)‖ ≤ ‖u‖ + j := by simpa only [Complex.norm_natCast] using norm_add_le u (j : ℂ)
    _ ≤ t * ((j : ℝ) - ‖v‖) := by linarith
    _ ≤ t * ‖v + (j : ℂ)‖ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hlow) ht0

private lemma coefficient_bound {u v : ℂ} {t : ℝ} {K : ℕ}
    (ht : 1 < t) (hK : ‖u‖ + t * ‖v‖ ≤ (t - 1) * K) (hv : ∀ j : ℕ, v + j ≠ 0)
    (m : ℕ) : ‖R u v m‖ ≤ C u v K * t ^ m := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht.le
  have hprefix (j : ℕ) (hj : j ≤ K) : ‖R u v j‖ ≤ C u v K :=
    single_le_sum (f := fun k ↦ ‖R u v k‖) (fun k _ ↦ norm_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hj))
  have hC : 0 ≤ C u v K := (norm_nonneg _).trans (hprefix 0 (Nat.zero_le K))
  have hsmall (j : ℕ) (hj : j ≤ K) : ‖R u v j‖ ≤ C u v K * t ^ j := by
    calc
      ‖R u v j‖ ≤ C u v K := hprefix j hj
      _ = C u v K * 1 := (mul_one _).symm
      _ ≤ C u v K * t ^ j := mul_le_mul_of_nonneg_left (one_le_pow₀ ht.le) hC
  induction m with
  | zero => exact hsmall 0 (Nat.zero_le K)
  | succ j ih =>
    by_cases hj : K ≤ j
    · rw [R, norm_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (ratio_bound ht hK hj (hv j)) (norm_nonneg _)
        (mul_nonneg hC (pow_nonneg ht0 _))
    · exact hsmall (j + 1) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hj))

theorem OMA.solution : type_of% @OMA.S_mo_270303.main := by
  intro d a b c x hc t K N ht q hq ha hb
  have ht0 : 0 ≤ t := le_trans zero_le_one ht.le
  have haR : ∀ m, ‖R a 1 m‖ ≤ C a 1 K * t ^ m := by
    apply coefficient_bound ht (by simpa only [norm_one, mul_one] using ha)
    intro j
    rw [add_comm, ← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hbR (i : Fin d) : ∀ m, ‖R (b i) (c i) m‖ ≤ C (b i) (c i) K * t ^ m :=
    coefficient_bound ht (hb i) (hc i)
  have hca : 0 ≤ C a 1 K := by
    unfold C
    exact sum_nonneg fun _ _ ↦ norm_nonneg _
  let X : Fin d → ℝ := fun i ↦ t * ‖x i‖
  let M := C a 1 K * ∏ i, C (b i) (c i) K
  have hlayer (m : ℕ) : ‖L a b c x m‖ ≤ M * q ^ m := by
    unfold L
    calc
      _ ≤ ∑ k ∈ (univ : Finset (Fin d)).piAntidiag m,
          ‖(Nat.multinomial univ k : ℂ) * R a 1 m *
            ∏ i, (R (b i) (c i) (k i) * x i ^ k i)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ (univ : Finset (Fin d)).piAntidiag m,
          (C a 1 K * t ^ m * (∏ i, C (b i) (c i) K)) *
            ((Nat.multinomial univ k : ℝ) * ∏ i, X i ^ k i) := by
        apply sum_le_sum
        intro k _
        simp only [norm_mul, Complex.norm_natCast, norm_prod, norm_pow]
        calc
          _ ≤ (Nat.multinomial univ k : ℝ) * (C a 1 K * t ^ m) *
              ∏ i, (C (b i) (c i) K * X i ^ k i) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (haR m) (Nat.cast_nonneg _)
            · apply prod_le_prod
              · exact fun i _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
              · intro i _
                dsimp only [X]
                rw [mul_pow, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right (hbR i (k i)) (pow_nonneg (norm_nonneg _) _)
            · positivity
            · positivity
          _ = _ := by rw [prod_mul_distrib]; ring
      _ = M * q ^ m := by
        rw [← mul_sum, ← sum_pow_eq_sum_piAntidiag]
        have hX : ∑ i, X i = t * ∑ i, ‖x i‖ := mul_sum .. |>.symm
        rw [hX, show q = t ^ 2 * ∑ i, ‖x i‖ from rfl, mul_pow, mul_pow, pow_two t, mul_pow]
        dsimp only [M]
        ring
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hgeom := summable_geometric_of_lt_one hq0 hq
  have hsum : Summable (L a b c x) := (hgeom.mul_left M).of_norm_bounded hlayer
  refine ⟨hsum, ?_⟩
  have hshift : Summable (fun n : ℕ ↦ L a b c x (n + N)) :=
    (summable_nat_add_iff N).2 hsum
  have htail : HasSum (fun n : ℕ ↦ M * q ^ N * q ^ n) (M * q ^ N / (1 - q)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq0 hq).mul_left (M * q ^ N)
  rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  apply hshift.hasSum.norm_le_of_bounded htail
  intro n
  simpa only [pow_add, mul_comm (q ^ n) (q ^ N), mul_assoc] using hlayer (n + N)
