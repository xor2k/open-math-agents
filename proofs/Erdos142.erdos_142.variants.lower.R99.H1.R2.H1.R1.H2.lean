import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R1
import Mathlib

open OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R1
open scoped BigOperators

namespace OMA.Erdos142Dyadic

lemma weight_le (j n : ℕ) (hl : 2 ^ j ≤ n) (hu : n < 2 ^ (j + 1)) :
    Real.log (n : ℝ) ^ 2 / (n : ℝ) ≤ ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j := by
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  have hl' : (2 : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast hl
  have hu' : (n : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hu
  have hn : 0 < (n : ℝ) := hp.trans_le hl'
  have hnNat : 0 < n := by exact_mod_cast hn
  have hnOne : 1 ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnOne
  have hlogTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hj : 0 ≤ (j : ℝ) + 1 := by positivity
  have hlog : Real.log (n : ℝ) ≤ (j : ℝ) + 1 := by
    calc
      Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
        (Real.log_lt_log hn hu').le
      _ = ((j : ℝ) + 1) * Real.log 2 := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      _ ≤ (j : ℝ) + 1 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hlogTwo hj
  calc
    Real.log (n : ℝ) ^ 2 / (n : ℝ) ≤ ((j : ℝ) + 1) ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hlogn hlog 2) hn.le
    _ ≤ ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j :=
      div_le_div_of_nonneg_left (sq_nonneg _) hp hl'

lemma shell_sum_le (B : Finset ℕ) (D : ℝ) (j : ℕ)
    (hcard : ((B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ) ≤
      D * 2 ^ j / ((j : ℝ) + 1) ^ 4) :
    (∑ n ∈ B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)),
      Real.log (n : ℝ) ^ 2 / (n : ℝ)) ≤ D / ((j : ℝ) + 1) ^ 2 := by
  let S := B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))
  let a : ℝ := (j : ℝ) + 1
  let b : ℝ := 2 ^ j
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hb : 0 < b := by
    dsimp [b]
    positivity
  change (S.card : ℝ) ≤ D * b / a ^ 4 at hcard
  change (∑ n ∈ S, Real.log (n : ℝ) ^ 2 / (n : ℝ)) ≤ D / a ^ 2
  calc
    (∑ n ∈ S, Real.log (n : ℝ) ^ 2 / (n : ℝ)) ≤ ∑ _n ∈ S, a ^ 2 / b := by
      apply Finset.sum_le_sum
      intro n hn
      dsimp only [S] at hn
      obtain ⟨_, hl, hu⟩ := Finset.mem_filter.mp hn
      exact weight_le j n hl hu
    _ = (S.card : ℝ) * (a ^ 2 / b) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * b / a ^ 4 * (a ^ 2 / b) :=
      mul_le_mul_of_nonneg_right hcard (div_nonneg (sq_nonneg a) hb.le)
    _ = D / a ^ 2 := by
      field_simp [ne_of_gt ha, ne_of_gt hb] <;> ring

lemma sum_below_split (B : Finset ℕ) (w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ n ∈ B.filter (fun n => n < b), w n) =
      (∑ n ∈ B.filter (fun n => n < a), w n) +
        (∑ n ∈ B.filter (fun n => a ≤ n ∧ n < b), w n) := by
  have hleft : (B.filter (fun n => n < b)).filter (fun n => n < a) =
      B.filter (fun n => n < a) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hab⟩, h.2⟩⟩
  have hright : (B.filter (fun n => n < b)).filter (fun n => ¬ n < a) =
      B.filter (fun n => a ≤ n ∧ n < b) := by
    ext n
    simp only [Finset.mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  have h := Finset.sum_filter_add_sum_filter_not (B.filter (fun n => n < b))
    (fun n => n < a) w
  simpa only [hleft, hright] using h.symm

lemma reciprocal_square_le (a D : ℝ) (ha : 1 ≤ a) (hD : 0 ≤ D) :
    D / a ^ 2 ≤ 2 * D * (1 / a - 1 / (a + 1)) := by
  have ha₀ : 0 < a := by linarith
  have ha₁ : 0 < a + 1 := by positivity
  have h : 1 / a ^ 2 ≤ 2 / (a * (a + 1)) := by
    apply (div_le_div_iff₀ (pow_pos ha₀ 2) (mul_pos ha₀ ha₁)).2
    nlinarith only [mul_nonneg ha₀.le (sub_nonneg.mpr ha)]
  calc
    D / a ^ 2 = D * (1 / a ^ 2) := by simp only [div_eq_mul_inv, one_mul]
    _ ≤ D * (2 / (a * (a + 1))) := mul_le_mul_of_nonneg_left h hD
    _ = 2 * D * (1 / a - 1 / (a + 1)) := by
      field_simp [ne_of_gt ha₀, ne_of_gt ha₁] <;> ring

end OMA.Erdos142Dyadic

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R1.H2 := by
  unfold H2
  refine ⟨2, ?_⟩
  intro D hD B hB
  let w : ℕ → ℝ := fun n => Real.log (n : ℝ) ^ 2 / (n : ℝ)
  let T : ℕ → Finset ℕ := fun j => B.filter (fun n => n < 2 ^ j)
  have hbound : ∀ j : ℕ,
      (∑ n ∈ T j, w n) ≤ 2 * D * (1 - 1 / ((j : ℝ) + 1)) := by
    intro j
    induction j with
    | zero =>
      have hz : (∑ n ∈ T 0, w n) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        change n ∈ B.filter (fun m => m < 2 ^ (0 : ℕ)) at hn
        have hn' := (Finset.mem_filter.mp hn).2
        rw [pow_zero] at hn'
        have hzero : n = 0 := by omega
        subst n
        simp [w]
      rw [hz]
      norm_num
    | succ j ih =>
      have hp : (2 : ℕ) ^ j ≤ 2 ^ (j + 1) := by
        rw [pow_succ]
        omega
      have hj₀ : (0 : ℝ) ≤ (j : ℝ) := by positivity
      have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
      have hinc := (OMA.Erdos142Dyadic.shell_sum_le B D j (hB j)).trans
        (OMA.Erdos142Dyadic.reciprocal_square_le ((j : ℝ) + 1) D hj hD)
      calc
        (∑ n ∈ T (j + 1), w n) =
            (∑ n ∈ T j, w n) +
              (∑ n ∈ B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)), w n) :=
          OMA.Erdos142Dyadic.sum_below_split B w hp
        _ ≤ 2 * D * (1 - 1 / ((j : ℝ) + 1)) +
            2 * D * (1 / ((j : ℝ) + 1) - 1 / (((j : ℝ) + 1) + 1)) :=
          add_le_add ih hinc
        _ = _ := by
          simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one] <;> ring
  have hpow : ∀ j : ℕ, j < 2 ^ j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      omega
  let J := B.sup id
  have hfull : T J = B := by
    ext n
    change n ∈ B.filter (fun m => m < 2 ^ J) ↔ n ∈ B
    rw [Finset.mem_filter]
    refine ⟨And.left, ?_⟩
    intro hn
    have hnJ : n ≤ J := Finset.le_sup (f := id) hn
    exact ⟨hn, hnJ.trans_lt (hpow J)⟩
  have h := hbound J
  rw [hfull] at h
  change (∑ n ∈ B, w n) ≤ 2 * D
  refine h.trans ?_
  have hrec : 0 ≤ (1 : ℝ) / ((J : ℝ) + 1) := by positivity
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) hD) (sub_le_self 1 hrec)
