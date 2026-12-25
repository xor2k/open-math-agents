import OMAStatements.S_mo_294365
import Mathlib

open OMA.S_mo_294365

private lemma poly_deg2_zero (A B C z1 z2 z3 : ℂ) (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (h1 : A * z1 ^ 2 + B * z1 + C = 0) (h2 : A * z2 ^ 2 + B * z2 + C = 0)
    (h3 : A * z3 ^ 2 + B * z3 + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hd12 : A * (z1 + z2) + B = 0 := by
    have : (z1 - z2) * (A * (z1 + z2) + B) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
  have hd13 : A * (z1 + z3) + B = 0 := by
    have : (z1 - z3) * (A * (z1 + z3) + B) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)
  have hA : A = 0 := by
    have : (z2 - z3) * A = 0 := by linear_combination hd12 - hd13
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h23)
  have hB : B = 0 := by rw [hA] at hd12; simpa using hd12
  have hC : C = 0 := by rw [hA, hB] at h1; simpa using h1
  exact ⟨hA, hB, hC⟩

theorem OMA.solution : type_of% @OMA.S_mo_294365.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Sharpness: exp(z) and exp(-z) share {0, 1, -1, infty}
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have h2 : Complex.exp (2 : ℂ) = 1 := by
        have := congr_arg (fun w => w * Complex.exp (1 : ℂ)) h
        simp only [← Complex.exp_add] at this
        norm_num at this
        exact this
      have hre : Real.exp 2 = 1 := by
        have := congr_arg norm h2
        rw [Complex.norm_exp] at this
        simp at this
      have : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    · intro z; simp [Complex.exp_ne_zero]
    · intro z
      rw [Complex.exp_neg]
      constructor
      · intro h; rw [h, inv_one]
      · intro h; exact inv_eq_one.mp h
    · intro z
      rw [Complex.exp_neg]
      constructor
      · intro h; rw [h]; norm_num
      · intro h
        have := congr_arg Inv.inv h
        simp at this
        exact this
  · -- (2) Nevanlinna Second Main Theorem deduction for q >= 5
    intro q Tf Tg S ef eg e0 hq hf hg hS
    have hq4 : (0 : ℝ) < (q : ℝ) - 4 := by
      have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    rw [le_div_iff₀ hq4]
    have hsum : ((q : ℝ) - 2) * (Tf + Tg) ≤ 2 * S + ef + eg := by linarith
    have h2S : 2 * S ≤ 2 * (Tf + Tg) + 2 * e0 := by linarith
    have hrew : (Tf + Tg) * ((q : ℝ) - 4) = ((q : ℝ) - 2) * (Tf + Tg) - 2 * (Tf + Tg) := by ring
    linarith
  · -- (3) Rigidity of Mobius maps agreeing at 3 distinct points
    intro a b c d a' b' c' d' z1 z2 z3 _ _ h12 h13 h23 hagree z hz hz'
    have hcross : ∀ w, c * w + d ≠ 0 → c' * w + d' ≠ 0 →
        (a * w + b) / (c * w + d) = (a' * w + b') / (c' * w + d') →
        (a * c' - a' * c) * w ^ 2 + (a * d' + b * c' - a' * d - b' * c) * w +
          (b * d' - b' * d) = 0 := fun w hw hw' heq => by
      have hmul : (a * w + b) * (c' * w + d') = (a' * w + b') * (c * w + d) := by
        exact (div_eq_div_iff hw hw').mp heq
      linear_combination hmul
    have h1 := hagree z1 (by simp)
    have h2 := hagree z2 (by simp)
    have h3 := hagree z3 (by simp)
    obtain ⟨hA, hB, hC⟩ := poly_deg2_zero _ _ _ z1 z2 z3 h12 h13 h23
      (hcross z1 h1.1 h1.2.1 h1.2.2) (hcross z2 h2.1 h2.2.1 h2.2.2) (hcross z3 h3.1 h3.2.1 h3.2.2)
    have hmul : (a * z + b) * (c' * z + d') = (a' * z + b') * (c * z + d) := by
      linear_combination hA * z ^ 2 + hB * z + hC
    rw [div_eq_div_iff hz hz']
    exact hmul
  · -- (4) Defect sum bound arithmetic for completely ramified values
    intro q r hsum hr
    have hle : ∑ _ : Fin q, (1 / 2 : ℝ) ≤ ∑ i : Fin q, (1 - r i) :=
      Finset.sum_le_sum fun i _ => by linarith [hr i]
    have hcard : ∑ _ : Fin q, (1 / 2 : ℝ) = (q : ℝ) / 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hq4 : (q : ℝ) ≤ 4 := by linarith
    exact_mod_cast hq4
