import OMAStatements.S_mo_346642
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_346642

lemma gen_dense {X : Type} [TopologicalSpace X] [BaireSpace X] (S : Set X)
    (h : IsGenericSet S) : Dense S := by
  obtain ⟨U, hU, hS⟩ := h
  exact (dense_iInter_of_isOpen_nat (fun n => (hU n).1) (fun n => (hU n).2)).mono hS

lemma key (m a : ℝ) (hm : 0 < m) (ha : 0 < a) (hne : a ≠ m) :
    a ^ m * Real.exp (-a) < (m / Real.exp 1) ^ m := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos (by positivity), ← Real.exp_add,
    Real.exp_lt_exp, Real.log_div hm.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have h1 : a / m ≠ 1 := fun h => hne ((div_eq_one_iff_eq hm.ne').1 h)
  have h := Real.log_lt_sub_one_of_pos (div_pos ha hm) h1
  rw [Real.log_div ha.ne' hm.ne'] at h
  have h2 := mul_lt_mul_of_pos_right h hm
  have h3 : (a / m - 1) * m = a - m := by field_simp
  rw [h3] at h2
  linarith

lemma key_eq (m : ℝ) (hm : 0 < m) :
    m ^ m * Real.exp (-m) = (m / Real.exp 1) ^ m := by
  rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos (by positivity), ← Real.exp_add,
    Real.log_div hm.ne' (Real.exp_pos 1).ne', Real.log_exp]
  congr 1; ring

lemma F_eq (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hR : 0 < R) :
    sphereF n R (R ^ 2 / (2 * (n : ℝ))) = sphereEntropy n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : R ^ 2 / (4 * (R ^ 2 / (2 * (n : ℝ)))) = (n : ℝ) / 2 := by field_simp; norm_num
  unfold sphereF sphereEntropy
  rw [e, mul_assoc, key_eq _ (by positivity), div_div]

lemma F_lt (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hR : 0 < R) (t : ℝ) (ht : 0 < t)
    (hne : t ≠ R ^ 2 / (2 * (n : ℝ))) : sphereF n R t < sphereEntropy n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : R ^ 2 / (4 * t) ≠ (n : ℝ) / 2 := by
    intro h
    apply hne
    field_simp at h ⊢
    linarith
  have hk := key ((n : ℝ) / 2) (R ^ 2 / (4 * t)) (by positivity) (by positivity) h
  have hG : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  unfold sphereF sphereEntropy
  rw [mul_assoc]
  rw [div_div] at hk
  exact mul_lt_mul_of_pos_left hk (by positivity)

lemma E1 : sphereEntropy 1 = Real.sqrt (2 * Real.pi / Real.exp 1) := by
  unfold sphereEntropy
  have h : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h, Real.Gamma_one, Nat.cast_one, ← Real.sqrt_eq_rpow]
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  symm
  have a := Real.mul_self_sqrt Real.pi_pos.le
  have b := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 / (2 * Real.exp 1) by positivity)
  calc _ = 4 * (√Real.pi * √Real.pi) *
      (√(1 / (2 * Real.exp 1)) * √(1 / (2 * Real.exp 1))) := by ring
    _ = _ := by rw [a, b]; field_simp; norm_num

lemma E2 : sphereEntropy 2 = 4 / Real.exp 1 := by
  unfold sphereEntropy
  have h : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [h, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.rpow_one]
  have := Real.sqrt_pos.2 Real.pi_pos
  push_cast
  field_simp
  try norm_num

lemma E3 : sphereEntropy 3 = Real.sqrt (27 * Real.pi / (2 * Real.exp 1 ^ 3)) := by
  unfold sphereEntropy
  have h : (((3 : ℕ) : ℝ) + 1) / 2 = 1 + 1 := by norm_num
  have h2 : ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 := by norm_num
  rw [h, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one,
    Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow]
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  symm
  have a := Real.mul_self_sqrt Real.pi_pos.le
  have b := Real.mul_self_sqrt (show (0 : ℝ) ≤ ((3 : ℕ) : ℝ) / (2 * Real.exp 1) by positivity)
  calc _ = 4 * (√Real.pi * √Real.pi) * (((3 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ 2 *
      (√(((3 : ℕ) : ℝ) / (2 * Real.exp 1)) * √(((3 : ℕ) : ℝ) / (2 * Real.exp 1))) := by ring
    _ = _ := by rw [a, b]; push_cast; field_simp; norm_num

end OMA_Helpers

open OMA.S_mo_346642 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_346642.main := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  refine ⟨?_, ⟨?_, E1, E2, E3, ?_, ?_, ?_⟩, ?_⟩
  · intro X _ _
    refine ⟨gen_dense, ?_, ?_, ?_, ?_⟩
    · rintro S T ⟨U, hU, hS⟩ hST
      exact ⟨U, hU, hS.trans hST⟩
    · intro A hA
      choose U hU hS using hA
      refine ⟨fun k => U k.unpair.1 k.unpair.2, fun k => hU _ _, ?_⟩
      intro x hx
      refine Set.mem_iInter.2 fun n => hS n (Set.mem_iInter.2 fun m => ?_)
      have := Set.mem_iInter.1 hx (Nat.pair n m)
      simpa using this
    · intro f c hf h
      have ho : IsOpen {x | f x < c} := isOpen_lt hf continuous_const
      have hd : Dense {x | f x < c} := by
        intro x
        rw [mem_closure_iff_nhds]
        intro U hU
        by_cases hx : f x < c
        · exact ⟨x, mem_of_mem_nhds hU, hx⟩
        · obtain ⟨y, hy, hy'⟩ := h x (not_lt.1 hx) U hU
          exact ⟨y, hy, hy'⟩
      exact ⟨ho, hd, fun _ => {x | f x < c}, fun _ => ⟨ho, hd⟩, Set.iInter_subset _ 0⟩
    · intro f c hf h
      have hg : IsGenericSet {x | ∀ n, f x ≠ c n} := by
        refine ⟨fun n => {x | f x ≠ c n}, fun n => ⟨isOpen_ne_fun hf continuous_const, ?_⟩, ?_⟩
        · intro x
          rw [mem_closure_iff_nhds]
          intro U hU
          by_cases hx : f x = c n
          · obtain ⟨y, hy, hy'⟩ := h n x hx U hU
            exact ⟨y, hy, hy'⟩
          · exact ⟨x, mem_of_mem_nhds hU, hx⟩
        · intro x hx n
          exact Set.mem_iInter.1 hx n
      exact ⟨hg, gen_dense _ hg⟩
  · intro n hn R hR
    refine ⟨F_eq n hn R hR, fun t ht => ?_, fun t ht => ⟨fun h => ?_, fun h => ?_⟩,
      F_lt n hn R hR⟩
    · by_cases h : t = R ^ 2 / (2 * (n : ℝ))
      · rw [h, F_eq n hn R hR]
      · exact (F_lt n hn R hR t ht h).le
    · by_contra h'
      exact (F_lt n hn R hR t ht h').ne h
    · rw [h, F_eq n hn R hR]
  · rw [E3, Real.lt_sqrt (by norm_num), one_pow, one_lt_div (by positivity)]
    have : Real.exp 1 ^ 3 < 21 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ he2 (Real.exp_pos 1).le (by norm_num)) (by norm_num)
    linarith
  · rw [E3, E2, Real.sqrt_lt' (by positivity), div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h : 27 * Real.pi < 32 * Real.exp 1 := by linarith
    have := mul_lt_mul_of_pos_right h (show 0 < Real.exp 1 ^ 2 by positivity)
    linarith
  · rw [E1, E2, Real.lt_sqrt (by positivity), div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h : 8 < Real.pi * Real.exp 1 := by nlinarith
    have := mul_lt_mul_of_pos_right h (Real.exp_pos 1)
    linarith
  · intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h0 : shrinkerEigenvalue n 0 = -1 := by simp [shrinkerEigenvalue]
    have h1 : shrinkerEigenvalue n 1 = -(1 / 2 : ℝ) := by
      unfold shrinkerEigenvalue; push_cast; field_simp; ring
    have h2 : shrinkerEigenvalue n 2 = 1 / (n : ℝ) := by
      unfold shrinkerEigenvalue; push_cast; field_simp; ring
    have h3 : ∀ k : ℕ, 2 ≤ k → 1 / (n : ℝ) ≤ shrinkerEigenvalue n k := by
      intro k hk
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      rw [← h2]
      unfold shrinkerEigenvalue
      push_cast
      gcongr
      linarith
    refine ⟨h0, h1, h2, h3, fun k => ⟨fun h => ?_, ?_⟩⟩
    · by_contra hc
      have := h3 k (by omega)
      have h4 : 0 < 1 / (n : ℝ) := by positivity
      linarith
    · rintro (rfl | rfl)
      · rw [h0]; norm_num
      · rw [h1]; norm_num
