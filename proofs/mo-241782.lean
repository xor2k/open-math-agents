import OMAStatements.S_mo_241782
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_241782.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht0 ht n
    induction n with
    | zero => norm_num [OMA.S_mo_241782.jonesP]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 : OMA.S_mo_241782.jonesP t (n + 2) =
          OMA.S_mo_241782.jonesP t (n + 1) - t * OMA.S_mo_241782.jonesP t n := by
        rw [OMA.S_mo_241782.jonesP]
      have h4 := mul_le_mul_of_nonneg_right ht h1.le
      refine ⟨by linarith, ?_⟩
      change _ ≤ 2 * OMA.S_mo_241782.jonesP t (n + 2)
      rw [h3]
      linarith
  · constructor <;> norm_num [OMA.S_mo_241782.jonesP]
  · intro d hd C
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hd
    exact ⟨n, hn.trans (pow_lt_pow_right₀ hd (Nat.lt_succ_self n))⟩
