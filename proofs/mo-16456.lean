import OMAStatements.S_mo_16456

open OMA.S_mo_16456

namespace OMAHelper

lemma H0_even (k : ℕ) : H 0 (2*k) = (-1)^k * ((2*k).factorial : ℝ) / (k.factorial : ℝ) := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    have : 2*(k+1) = 2*k + 2 := by ring
    rw [this, H, ih]
    rw [show 2*k+2 = (2*k+1)+1 from rfl, Nat.factorial_succ, Nat.factorial_succ (2*k),
      Nat.factorial_succ k]
    push_cast
    field_simp
    ring

lemma hexp (y : ℝ) : HasSum (fun k : ℕ => y ^ k / k.factorial) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

lemma alg (W L : ℂ) (k : ℕ) :
    W * ((L/2)^2)^k / k.factorial = W * (-Complex.I*L/2)^(2*k) * ((-1)^k/k.factorial) := by
  have : (-Complex.I * L / 2)^2 = -((L/2)^2) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hm : ((-1:ℂ))^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  rw [pow_mul, this, neg_pow]
  linear_combination (-(W*((L/2)^2)^k/k.factorial)) * hm

end OMAHelper

open OMAHelper in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16456.main) := by
  intro hmain
  obtain ⟨c, hc, hs⟩ := hmain 0
  set w : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1) ^ (1/2 + Real.log ((n:ℝ)+1)/4) with hw
  set y : ℕ → ℝ := fun n => (Real.log ((n:ℝ)+1) / 2)^2 with hy
  set f : ℕ → ℕ → ℝ := fun n k => w n * y n ^ k / k.factorial with hf
  have hf0 : ∀ n k, 0 ≤ f n k := by
    intro n k; simp only [hf, hw, hy]; positivity
  have key : ∀ k, HasSum (fun n => ((f n k : ℝ) : ℂ)) (c (2*k) * H 0 (2*k) / (2*k).factorial) := by
    intro k
    have h1 := (hc (2*k)).mul_right ((-1 : ℂ)^k / (k.factorial : ℂ))
    have e1 : (fun n => ((f n k : ℝ) : ℂ)) = fun n => a (2*k) n * ((-1 : ℂ)^k / (k.factorial : ℂ)) := by
      funext n
      simp only [a, hf, hy]
      push_cast
      have hwn : ((w n : ℝ) : ℂ) = 1 / ((((n:ℝ)+1) ^ (1/2 + Real.log ((n:ℝ)+1)/4) : ℝ) : ℂ) := by
        simp [hw]
      rw [hwn]
      exact alg _ _ _
    have e2 : c (2*k) * H 0 (2*k) / (2*k).factorial = c (2*k) * ((-1 : ℂ)^k / (k.factorial : ℂ)) := by
      have h3 : ((2*k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h4 : ((k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [H0_even]; push_cast; field_simp
    rw [e1, e2]; exact h1
  have hsumR : ∀ k, Summable (fun n => f n k) := fun k => Complex.summable_ofReal.mp (key k).summable
  have hg : ∀ k, c (2*k) * H 0 (2*k) / (2*k).factorial = ((∑' n, f n k : ℝ) : ℂ) := fun k =>
    (key k).unique (by rw [Complex.ofReal_tsum]; exact (Complex.summable_ofReal.mpr (hsumR k)).hasSum)
  have hsF : Summable (fun k => ∑' n, f n k) := by
    have := hs.summable.comp_injective (i := fun k : ℕ => 2*k) (fun a b h => by simpa using h)
    rw [← Complex.summable_ofReal]
    refine this.congr (fun k => ?_)
    simp only [Function.comp_apply]
    exact hg k
  have hprod : Summable (fun p : ℕ × ℕ => f p.2 p.1) := by
    rw [summable_prod_of_nonneg (fun p => hf0 _ _)]
    exact ⟨hsumR, hsF⟩
  have hsN : Summable (fun n => ∑' k, f n k) := hprod.prod_symm.prod
  have hval : ∀ n, ∑' k, f n k = w n * Real.exp (y n) := by
    intro n
    simp only [hf, mul_div_assoc]
    rw [tsum_mul_left, (hexp (y n)).tsum_eq]
  have hle : ∀ n : ℕ, 1 / ((n:ℝ)+1) ≤ ∑' k, f n k := by
    intro n
    rw [hval]
    have ht : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hL : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
    simp only [hw, hy]
    rw [Real.rpow_def_of_pos ht]
    have e1 : 1 / ((n:ℝ)+1) = Real.exp (-Real.log ((n:ℝ)+1)) := by
      rw [Real.exp_neg, Real.exp_log ht, one_div]
    rw [e1, one_div, ← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hs1 : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)) :=
    hsN.of_nonneg_of_le (fun n => by positivity) hle
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  simpa using hs1
