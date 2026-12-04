import OMAStatements.S_mo_179242
import Mathlib

open OMA.S_mo_179242

namespace OMA.S_mo_179242

lemma weight_bounds {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : n.Prime) :
    let w := -Real.log (1 - (n : ℝ) ^ (-s))
    0 < w ∧ w ≤ 2 * (n : ℝ) ^ (-s) := by
  have hn₂ : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.two_le
  have hn₀ : (0 : ℝ) < (n : ℝ) := by linarith
  have hpow : (2 : ℝ) ≤ (n : ℝ) ^ s := by
    calc
      (2 : ℝ) ≤ (n : ℝ) := hn₂
      _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
  let x : ℝ := (n : ℝ) ^ (-s)
  have hx : 0 < x := Real.rpow_pos_of_pos hn₀ _
  have hx₂ : x ≤ 1 / 2 := by
    change (n : ℝ) ^ (-s) ≤ 1 / 2
    rw [Real.rpow_neg hn₀.le, ← one_div]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ s)).2 (by linarith)
  have hy : 0 < 1 - x := by linarith
  change 0 < -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ 2 * x
  refine ⟨neg_pos.mpr (Real.log_neg hy (by linarith)), ?_⟩
  calc
    -Real.log (1 - x) = Real.log (1 - x)⁻¹ := (Real.log_inv _).symm
    _ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
    _ = x / (1 - x) := by field_simp; ring
    _ ≤ 2 * x := by
      apply (div_le_iff₀ hy).2
      nlinarith [mul_nonneg hx.le (show 0 ≤ 1 - 2 * x by linarith)]

end OMA.S_mo_179242

theorem OMA.solution : type_of% @OMA.S_mo_179242.main := by
  classical
  intro s hs
  dsimp only
  intro P Q R hP hQ hR
  let weight : ℕ → ℝ := fun n => -Real.log (1 - (n : ℝ) ^ (-s))
  let d : Set ℕ → Set ℕ → ℝ := fun A B =>
    ∑' n : ↥(symmDiff A B), weight n
  change d P P = 0 ∧ d P Q = d Q P ∧ (d P Q = 0 → P = Q) ∧
    d P R ≤ d P Q + d Q R
  let f : Set ℕ → Set ℕ → ℕ → ℝ := fun A B => (symmDiff A B).indicator weight
  have hd (A B : Set ℕ) : d A B = ∑' n, f A B n :=
    tsum_subtype (symmDiff A B) weight
  have hprime {A B : Set ℕ} (hA : ∀ n ∈ A, Nat.Prime n)
      (hB : ∀ n ∈ B, Nat.Prime n) {n : ℕ} (hn : n ∈ symmDiff A B) : n.Prime := by
    rcases Set.mem_symmDiff.mp hn with h | h
    · exact hA n h.1
    · exact hB n h.1
  have hnonneg {A B : Set ℕ} (hA : ∀ n ∈ A, Nat.Prime n)
      (hB : ∀ n ∈ B, Nat.Prime n) (n : ℕ) : 0 ≤ f A B n := by
    by_cases hn : n ∈ symmDiff A B
    · simpa only [f, Set.indicator_of_mem hn] using
        (weight_bounds hs (hprime hA hB hn)).1.le
    · simp [f, Set.indicator_of_notMem hn]
  have hsum {A B : Set ℕ} (hA : ∀ n ∈ A, Nat.Prime n)
      (hB : ∀ n ∈ B, Nat.Prime n) : Summable (f A B) := by
    refine Summable.of_nonneg_of_le (hnonneg hA hB) ?_
      ((Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).mul_left 2)
    intro n
    by_cases hn : n ∈ symmDiff A B
    · simpa only [f, Set.indicator_of_mem hn] using
        (weight_bounds hs (hprime hA hB hn)).2
    · simp only [f, Set.indicator_of_notMem hn]
      positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [d, symmDiff_self]
  · exact congrArg (fun A : Set ℕ => ∑' n : A, weight n) (symmDiff_comm P Q)
  · intro hzero
    rw [hd] at hzero
    have hno (n : ℕ) : n ∉ symmDiff P Q := by
      intro hn
      have hle := (hsum hP hQ).le_tsum n (fun j _ => hnonneg hP hQ j)
      rw [hzero] at hle
      have hpos : 0 < f P Q n := by
        simpa only [f, Set.indicator_of_mem hn] using
          (weight_bounds hs (hprime hP hQ hn)).1
      exact (not_lt_of_ge hle) hpos
    apply Set.ext
    intro n
    have hn := hno n
    rw [Set.mem_symmDiff] at hn
    tauto
  · rw [hd, hd, hd, ← (hsum hP hQ).tsum_add (hsum hQ hR)]
    refine (hsum hP hR).tsum_mono ((hsum hP hQ).add (hsum hQ hR)) ?_
    intro n
    by_cases hp : n ∈ P <;> by_cases hq : n ∈ Q <;> by_cases hr : n ∈ R <;>
      simp [f, Set.mem_symmDiff, hp, hq, hr]
    all_goals
      exact (weight_bounds hs (by first | exact hP n hp | exact hQ n hq)).1.le
