import OMAStatements.S_mo_35898

open OMA.S_mo_35898
open MeasureTheory
open scoped BigOperators ENNReal

private lemma mo35898_bound {k : ℕ} (c : ℕ → Fin k → ℂ) (y : ℕ → ℂ)
    (hy : ∀ n, y (n + k) + ∑ j, c n j * y (n + j) = 0)
    (hs : (∑' n, ENNReal.ofReal (coefficientExcess (c n))) < ∞) :
    ∃ B : ℝ, ∀ n, ‖y n‖ ≤ B := by
  let e (n : ℕ) := coefficientExcess (c n)
  have he (n : ℕ) : 0 ≤ e n := le_max_left _ _
  let S (n : ℕ) := ∑ i ∈ Finset.range n, e i
  have hS (n : ℕ) : S (n + 1) = S n + e n := Finset.sum_range_succ _ _
  let C : ℝ := ∑ i ∈ Finset.range k, ‖y i‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hstep (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
      (h : ∀ j : Fin k, ‖y (n + j)‖ ≤ D) :
      ‖y (n + k)‖ ≤ D * Real.exp (e n) := by
    have hneg : y (n + k) = -(∑ j, c n j * y (n + j)) :=
      eq_neg_of_add_eq_zero_left (hy n)
    have hcoeff : (∑ j, ‖c n j‖) ≤ Real.exp (e n) := by
      have hmax : (∑ j, ‖c n j‖) - 1 ≤ e n := le_max_right _ _
      linarith [Real.add_one_le_exp (e n)]
    calc
      ‖y (n + k)‖ = ‖∑ j, c n j * y (n + j)‖ := by rw [hneg, norm_neg]
      _ ≤ ∑ j, ‖c n j * y (n + j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖c n j‖ * D := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
      _ = (∑ j, ‖c n j‖) * D := by rw [Finset.sum_mul]
      _ ≤ Real.exp (e n) * D := mul_le_mul_of_nonneg_right hcoeff hD
      _ = D * Real.exp (e n) := mul_comm _ _
  have hprefix (n : ℕ) : ∀ m < n + k, ‖y m‖ ≤ C * Real.exp (S n) := by
    induction n with
    | zero =>
      intro m hm
      have hmk : m ∈ Finset.range k := Finset.mem_range.mpr (by simpa using hm)
      simpa [S, C] using
        (Finset.single_le_sum (f := fun i : ℕ => ‖y i‖) (fun _ _ => norm_nonneg _) hmk)
    | succ n ih =>
      intro m hm
      by_cases hlt : m < n + k
      · exact (ih m hlt).trans
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by rw [hS]; linarith [he n])) hC)
      · have hm' : m = n + k := by omega
        subst m
        rw [hS, Real.exp_add, ← mul_assoc]
        apply hstep n _ (mul_nonneg hC (Real.exp_pos _).le)
        intro j
        exact ih (n + j) (Nat.add_lt_add_left j.isLt n)
  let T := ∑' n, ENNReal.ofReal (e n)
  have hT : T ≠ ∞ := ne_of_lt hs
  have hsum (n : ℕ) : S n ≤ T.toReal := by
    have hle : ENNReal.ofReal (S n) ≤ T := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => he i)]
      exact ENNReal.sum_le_tsum _
    have ht := ENNReal.toReal_mono hT hle
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => he i))] at ht
  refine ⟨C * Real.exp T.toReal, fun n => ?_⟩
  exact (hprefix (n + 1) n (by omega)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsum (n + 1))) hC)

theorem OMA.solution : type_of% @OMA.S_mo_35898.main := by
  intro Ω _ μ _ k _ c y hc hy hs
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal (coefficientExcess (c ω n))
  have hf (n : ℕ) : Measurable (f n) := by
    dsimp [f, coefficientExcess]
    exact ((measurable_const).max
      ((Finset.measurable_sum _ fun j _ => (hc n j).norm).sub measurable_const)).ennreal_ofReal
  have hi : (∫⁻ ω, ∑' n, f n ω ∂μ) < ∞ := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    exact hs
  have ha : ∀ᵐ ω ∂μ, (∑' n, f n ω) < ∞ :=
    ae_lt_top (Measurable.tsum hf) (ne_of_lt hi)
  filter_upwards [hy, ha] with ω hω hfin
  exact mo35898_bound (c ω) (y ω) hω hfin
