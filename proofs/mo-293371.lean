import OMAStatements.S_mo_293371
import Mathlib

namespace OMA.H293371
open OMA.S_mo_293371

lemma sq2_le_one : Real.sqrt 2 ≤ 3/2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma step (y : ℝ) (hy : Real.sqrt 2 ≤ y) : Real.sqrt 2 ≤ f y := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  unfold f
  split_ifs with h
  · exact Real.sqrt_le_sqrt (by linarith)
  · rw [not_le] at h
    have : 0 < 2 - y := by linarith
    rw [le_div_iff₀ this]
    nlinarith

lemma f_x0 : f ((1 + Real.sqrt 5) / 2) = 2 + Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h5'' : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold f
  rw [if_neg (by linarith)]
  have : 2 - (1 + Real.sqrt 5) / 2 ≠ 0 := by linarith
  rw [div_eq_iff this]
  nlinarith

lemma bound (n : ℕ) : Real.sqrt 2 ≤ f^[n] (2 + Real.sqrt 5) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id]
    have : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
    linarith
  | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih

lemma xb (n : ℕ) (hn : 1 ≤ n) : Real.sqrt 2 ≤ x n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold x
  rw [Function.iterate_succ_apply, f_x0]
  exact bound k

end OMA.H293371

theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  refine ⟨OMA.H293371.xb, ?_, ?_⟩
  · have := OMA.H293371.xb 11 (by norm_num)
    have : 0 < Real.sqrt 2 := by positivity
    linarith
  · intro ht
    have hs : 0 < Real.sqrt 2 := by positivity
    have := ht.eventually (Iio_mem_nhds hs)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 this
    have := OMA.H293371.xb (N + 1) (by omega)
    have := hN (N + 1) (by omega)
    linarith
