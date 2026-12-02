import OMAStatements.S_arxiv_2510_09588
import Mathlib

namespace OMA.S_arxiv_2510_09588

lemma inv_eq (k : ℕ) : inv (k + 2) = (3 ^ (k + 2), 3 ^ k + 2) := by
  induction k with
  | zero => simp [inv, tripleCover]
  | succ k ih =>
    show tripleCover 2 0 (inv (k + 2)) = _
    rw [ih]
    simp only [tripleCover, Prod.mk.injEq]
    constructor <;> ring

lemma lim : Filter.Tendsto (fun n : ℕ => ((inv n).1 : ℝ) / ((inv n).2 : ℝ)) Filter.atTop (nhds 9) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have h : Filter.Tendsto (fun k : ℕ => (9 : ℝ) / (1 + 2 * (1/3 : ℝ) ^ k)) Filter.atTop (nhds (9 / (1 + 2 * 0))) := by
    apply Filter.Tendsto.div tendsto_const_nhds
    · exact tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    · norm_num
  norm_num at h
  refine h.congr (fun k => ?_)
  rw [inv_eq]
  have : (0:ℝ) < 3 ^ k := by positivity
  push_cast
  rw [one_div, inv_pow]
  field_simp
  ring

theorem key_result :
    (∀ n : ℕ, 1 < n →
      (inv n).1 = 3 ^ n ∧ (inv n).2 = 3 ^ (n - 2) + 2 ∧
      (invS n).1 = 3 ^ (n + 1) ∧ (invS n).2 = 3 ^ (n - 1) ∧
      (inv n).1 = 9 * (inv n).2 - 18) ∧
    Filter.Tendsto (fun n : ℕ => ((inv n).1 : ℝ) / ((inv n).2 : ℝ)) Filter.atTop (nhds 9) := by
  refine ⟨fun n hn => ?_, lim⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e : k + 2 - 2 = k := by omega
  have e2 : k + 2 - 1 = k + 1 := by omega
  simp only [invS, tripleCover, inv_eq, e, e2, Prod.mk.injEq]
  refine ⟨trivial, trivial, ?_, ?_, ?_⟩ <;> ring

end OMA.S_arxiv_2510_09588

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_09588.main := OMA.S_arxiv_2510_09588.key_result
