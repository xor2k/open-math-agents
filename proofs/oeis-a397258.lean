import OMAStatements.S_oeis_a397258

open OMA.S_oeis_a397258

namespace OMA.A397258Proof

lemma next_spec (r : ℕ) : (r + next r).Prime ∧ 1 < next r := by
  let S : Set ℕ := {p | p.Prime ∧ r + 1 < p}
  have hS : S.Nonempty := by
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (r + 2)
    exact ⟨p, hprime, by omega⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hS
  have hp : (sInf S).Prime ∧ r + 1 < sInf S := hmem
  change (r + (sInf S - r)).Prime ∧ 1 < sInf S - r
  have he : r + (sInf S - r) = sInf S := by omega
  exact ⟨he.symm ▸ hp.1, by omega⟩

lemma history_prod_pos (j : ℕ) : 0 < (history j).prod := by
  induction j with
  | zero => simp [history]
  | succ j ih =>
    change 0 < next (history j).prod * (history j).prod
    exact Nat.mul_pos (lt_trans Nat.zero_lt_one (next_spec _).2) ih

lemma prior_mem {a b : ℕ} (h : a ≤ b) : B (a + 1) ∈ history b := by
  induction h with
  | refl => cases a <;> simp [B, history]
  | step h ih => exact List.mem_cons_of_mem _ ih

lemma earlier_ne_later {j k : ℕ} (hj : 0 < j) (hjk : j < k) : B j ≠ B k := by
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 2 := ⟨k - 2, by omega⟩
  have hab : a ≤ b := by omega
  intro heq
  have hd : B (a + 1) ∣ (history b).prod := List.dvd_prod (prior_mem hab)
  let r := (history b).prod
  have he : B (b + 2) = next r := rfl
  rw [heq, he] at hd
  have hdiv : next r ∣ r + next r := dvd_add hd (dvd_refl _)
  obtain ⟨hp, hq⟩ := next_spec r
  have hr : 0 < r := history_prod_pos b
  rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

end OMA.A397258Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a397258.main := by
  intro hall m hm
  constructor
  · intro hlate k hmk
    by_contra! hsmall
    have hprime : (B k).Prime := (hall (B k)).2 ⟨k, by omega, rfl⟩
    obtain ⟨j, hj, hjm, hjk⟩ := hlate (B k) hprime hsmall
    exact (OMA.A397258Proof.earlier_ne_later hj (lt_trans hjm hmk)) hjk
  · intro hsuffix p hp hpm
    obtain ⟨k, hk, hkp⟩ := (hall p).1 hp
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · exact ⟨k, hk, hlt, hkp⟩
    · omega
    · have hle := hsuffix k hgt
      omega
