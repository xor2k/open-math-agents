import OMAStatements.S_oeis_a218543

open OMA.S_oeis_a218543

namespace OMA_Helpers

private theorem weight_step {x : ℕ} (hx : x ≠ 0) :
    popcount x = x % 2 + popcount (x / 2) := by
  unfold popcount
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hx, List.sum_cons]

private theorem weight_bounds (n k : ℕ) (hk : k < 2 ^ n) :
    1 ≤ popcount (2 ^ n + k) ∧ popcount (2 ^ n + k) ≤ k + 1 := by
  induction n generalizing k with
  | zero =>
    have h : k = 0 := by simpa using hk
    subst k
    decide
  | succ n ih =>
    rw [pow_succ] at hk ⊢
    have hq : k / 2 < 2 ^ n := by omega
    have h := ih (k / 2) hq
    have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    have hd : (2 ^ n * 2 + k) / 2 = 2 ^ n + k / 2 := by omega
    have hm : (2 ^ n * 2 + k) % 2 = k % 2 := by omega
    rw [weight_step (by omega), hd, hm]
    omega

private theorem reaches (n x : ℕ) (hx : 2 ^ n ≤ x) (hu : x < 2 ^ (n + 1)) :
    ∃ t, 1 ≤ t ∧ f^[t] x = 2 ^ n - 1 ∧ ∀ j < t, 2 ^ n ≤ f^[j] x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hk : x - 2 ^ n < 2 ^ n := by rw [pow_succ] at hu; omega
    have he : 2 ^ n + (x - 2 ^ n) = x := by omega
    have hw := weight_bounds n (x - 2 ^ n) hk
    rw [he] at hw
    have hlt : f x < x := by
      unfold f
      have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
      omega
    by_cases h : f x < 2 ^ n
    · have hlast : f x = 2 ^ n - 1 := by unfold f at h ⊢; omega
      refine ⟨1, by decide, by simpa using hlast, ?_⟩
      intro j hj
      have : j = 0 := by omega
      subst j
      simpa using hx
    · obtain ⟨t, ht, he, hj⟩ := ih (f x) hlt (by omega) (by omega)
      refine ⟨t + 1, by omega, ?_, ?_⟩
      · rwa [Function.iterate_succ_apply]
      · intro j hjt
        cases j with
        | zero => simpa using hx
        | succ j =>
          rw [Function.iterate_succ_apply]
          exact hj j (by omega)

private theorem before (x b t : ℕ) (h : b ≤ f^[t - 1] x) :
    ∀ j < t, b ≤ f^[j] x := by
  have ha : Antitone (fun k : ℕ => f^[k] x) :=
    antitone_nat_of_succ_le fun k => by
      rw [Function.iterate_succ_apply']
      unfold f
      omega
  intro j hj
  exact h.trans (ha (show j ≤ t - 1 by omega))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a218543.main := by
  constructor
  · intro n
    have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    apply OMA_Helpers.reaches
    · rw [pow_succ]
      omega
    · rw [pow_succ]
      omega
  · intro n
    let t : Fin 10 → ℕ := ![1, 1, 2, 3, 5, 9, 17, 30, 54, 98]
    refine ⟨t n, ?_, ?_, ?_, ?_⟩
    · fin_cases n <;> decide +kernel
    · fin_cases n <;> decide +kernel
    · apply OMA_Helpers.before
      fin_cases n <;> decide +kernel
    · fin_cases n <;> decide +kernel
