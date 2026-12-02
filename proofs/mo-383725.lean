import OMAStatements.S_mo_383725
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith

open scoped BigOperators ComplexOrder Topology
open Filter Matrix
open OMA.S_mo_383725

private lemma unitary_overlap_sums {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix.unitaryGroup ι ℂ) :
    (∀ i, ∑ j, Complex.normSq ((W : Matrix ι ι ℂ) i j) = 1) ∧
    (∀ j, ∑ i, Complex.normSq ((W : Matrix ι ι ℂ) i j) = 1) := by
  constructor
  · intro i
    have h := congrArg (fun M : Matrix ι ι ℂ => M i i) (Unitary.coe_mul_star_self W)
    simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
      Complex.mul_conj, Matrix.one_apply_eq] at h
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sum, Complex.ofReal_one] using h)
  · intro j
    have h := congrArg (fun M : Matrix ι ι ℂ => M j j) (Unitary.coe_star_mul_self W)
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Matrix.one_apply_eq] at h
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sum, Complex.ofReal_one] using h)

private lemma partition_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (C : ℝ)
    (h : ((C : ℂ) • (1 : Matrix ι ι ℂ) + B - A).PosSemidef) :
    ∑ i, Real.exp (hA.eigenvalues i) ≤ Real.exp C * ∑ j, Real.exp (hB.eigenvalues j) := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let W : Matrix.unitaryGroup ι ℂ := star U * V
  let D := diagonal (fun j => (hB.eigenvalues j : ℂ))
  let w (i j : ι) := Complex.normSq ((W : Matrix ι ι ℂ) i j)
  obtain ⟨hrow, hcol⟩ : (∀ i, ∑ j, w i j = 1) ∧ (∀ j, ∑ i, w i j = 1) :=
    unitary_overlap_sums W
  have hAdiag : star (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ) =
      diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_eq_complex_ofReal, Function.comp_def]
      using hA.conjStarAlgAut_star_eigenvectorUnitary
  have hBdiag : B = (V : Matrix ι ι ℂ) * D * star (V : Matrix ι ι ℂ) := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal, Function.comp_def]
      using hB.spectral_theorem
  have hBrel : star (U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ) =
      (W : Matrix ι ι ℂ) * D * star (W : Matrix ι ι ℂ) := by
    rw [hBdiag]
    simp only [W, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, Matrix.mul_assoc]
  have hBentry (i : ι) : ((W : Matrix ι ι ℂ) * D * star (W : Matrix ι ι ℂ)) i i =
      ((∑ j, w i j * hB.eigenvalues j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [D]
    rw [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def, mul_right_comm,
      Complex.mul_conj, Complex.ofReal_mul]
  have hpsd := h.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)
  change (star (U : Matrix ι ι ℂ) * ((C : ℂ) • (1 : Matrix ι ι ℂ) + B - A) *
    (U : Matrix ι ι ℂ)).PosSemidef at hpsd
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Unitary.coe_star_mul_self,
    hAdiag, hBrel] at hpsd
  have hmean (i : ι) : hA.eigenvalues i ≤ C + ∑ j, w i j * hB.eigenvalues j := by
    have hi := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, mul_one, Matrix.diagonal_apply_eq, hBentry,
      Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hi
    exact sub_nonneg.mp hi
  calc
    ∑ i, Real.exp (hA.eigenvalues i) ≤
        ∑ i, Real.exp C * ∑ j, w i j * Real.exp (hB.eigenvalues j) := by
      apply Finset.sum_le_sum
      intro i _
      have hJ : Real.exp (∑ j, w i j * hB.eigenvalues j) ≤
          ∑ j, w i j * Real.exp (hB.eigenvalues j) := by
        simpa only [smul_eq_mul] using
          convexOn_exp.map_sum_le (t := Finset.univ) (w := w i)
            (p := hB.eigenvalues) (fun j _ => Complex.normSq_nonneg _) (hrow i)
            (fun j _ => Set.mem_univ _)
      calc
        Real.exp (hA.eigenvalues i) ≤ Real.exp (C + ∑ j, w i j * hB.eigenvalues j) :=
          Real.exp_le_exp.mpr (hmean i)
        _ = Real.exp C * Real.exp (∑ j, w i j * hB.eigenvalues j) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hJ (Real.exp_pos C).le
    _ = Real.exp C * ∑ j, Real.exp (hB.eigenvalues j) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, hcol j, one_mul]

private lemma logPartition_sub_le {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (C : ℝ)
    (h : ((C : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + B - A).PosSemidef) :
    logPartition hA - logPartition hB ≤ C := by
  have exp_sum_pos (f : Fin (n + 1) → ℝ) : 0 < ∑ i, Real.exp (f i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog := Real.log_le_log (exp_sum_pos hA.eigenvalues) (partition_sum_le hA hB C h)
  rw [Real.log_mul (Real.exp_ne_zero _) (exp_sum_pos hB.eigenvalues).ne',
    Real.log_exp] at hlog
  unfold logPartition
  linarith

private lemma subadditive_shift_limit (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : Subadditive (fun n => a n + C))
    (hlower : ∀ n : ℕ, (n : ℝ) * (a 1 - C) ≤ a n) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 p) ∧
      ∀ n : ℕ, 0 < n → p ≤ (a n + C) / (n : ℝ) := by
  have hbdd : BddBelow (Set.range fun n : ℕ => (a n + C) / (n : ℝ)) := by
    refine ⟨min 0 (a 1 - C), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [hn]
    · have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      refine (min_le_right _ _).trans ((le_div_iff₀ hp).2 ?_)
      linarith [hlower n]
  have hdecay : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨h.lim, ?_, fun n hn => h.lim_le_div hbdd hn.ne'⟩
  simpa only [sub_zero, add_div, add_sub_cancel_right] using (h.tendsto_lim hbdd).sub hdecay

private lemma almost_additive_limit (a : ℕ → ℝ) (C : ℝ) (h0 : a 0 = 0) (hC : 0 ≤ C)
    (h : ∀ m n, |a (m + n) - a m - a n| ≤ C) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 p) ∧
      ∀ n : ℕ, 0 < n → |a n / (n : ℝ) - p| ≤ C / (n : ℝ) := by
  have hg (b : ℕ → ℝ) (hb0 : b 0 = 0)
      (hb : ∀ m n, |b (m + n) - b m - b n| ≤ C) :
      ∃ p : ℝ, Tendsto (fun n : ℕ => b n / (n : ℝ)) atTop (𝓝 p) ∧
        ∀ n : ℕ, 0 < n → p ≤ (b n + C) / (n : ℝ) := by
    apply subadditive_shift_limit b C hC
    · intro m n
      linarith [(abs_le.mp (hb m n)).2]
    · intro n
      induction n with
      | zero => simp [hb0]
      | succ n ih =>
        rw [Nat.cast_succ]
        linarith [(abs_le.mp (hb n 1)).1]
  obtain ⟨p, hp, hp_upper⟩ := hg a h0 h
  have hneg (m n : ℕ) : |(-a (m + n)) - (-a m) - (-a n)| ≤ C := by
    rw [show -a (m + n) - -a m - -a n = -(a (m + n) - a m - a n) by ring, abs_neg]
    exact h m n
  obtain ⟨q, hq, hq_upper⟩ := hg (fun n => -a n) (by simp [h0]) hneg
  have hq_eq : q = -p := tendsto_nhds_unique
    (by simpa only [neg_div] using hq) hp.neg
  refine ⟨p, hp, fun n hn => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hp_upper n hn, add_div (a n) C (n : ℝ)]
  · have hq_bound := hq_upper n hn
    simp only [hq_eq, add_div, neg_div] at hq_bound
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_383725.main := by
  refine ⟨?_, almost_additive_limit⟩
  intro n A B hA hB C hAB hBA
  refine abs_le.mpr ⟨?_, logPartition_sub_le hA hB C hAB⟩
  linarith [logPartition_sub_le hB hA C hBA]
