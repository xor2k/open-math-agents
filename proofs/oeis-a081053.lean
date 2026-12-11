import OMAStatements.S_oeis_a081053

namespace OMA.S_oeis_a081053.Helper

private def isSmallPrime (q : Nat) : Bool :=
  q == 2 || q == 3 || q == 5 || q == 7 ||
    (2 ≤ q && q % 2 != 0 && q % 3 != 0 && q % 5 != 0 && q % 7 != 0)

private def checkGood (k : Nat) : Bool :=
  [2, 3, 5, 7].any fun p => decide (p ^ 2 < k) && isSmallPrime (k - p ^ 2)

private def termsList : List Nat :=
  [6, 7, 9, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 26, 27, 28, 30, 32, 33, 35, 36, 38, 40,
    41, 42, 44, 45, 46, 47, 48, 50, 51, 52, 54, 56, 57, 60, 62, 63, 65, 66, 68, 70, 71, 72, 75,
    76, 77, 78, 80, 82, 83, 84, 86, 87, 88, 90, 92, 93, 96, 98, 101, 102, 104, 105, 106, 107,
    108]

private lemma small_prime_cases_aux :
    ∀ m ∈ List.range 11, m.Prime → m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by
  decide

private lemma small_prime_cases {p : Nat} (hp : p.Prime) (hp10 : p ≤ 10) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 :=
  small_prime_cases_aux p (List.mem_range.mpr (by omega)) hp

private lemma isSmallPrime_iff_prime {q : Nat} (hq : q ≤ 108) :
    isSmallPrime q = true ↔ q.Prime := by
  constructor
  · intro hs
    simp only [isSmallPrime, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at hs
    rcases hs with (((rfl | rfl) | rfl) | rfl) | ⟨⟨⟨⟨hq2, h2⟩, h3⟩, h5⟩, h7⟩
    · decide
    · decide
    · decide
    · decide
    · by_contra hnp
      have hm_prime : q.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : q.minFac ∣ q := Nat.minFac_dvd q
      have hm_sq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
      have hm10 : q.minFac ≤ 10 := by nlinarith
      have hmod : q % q.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
      rcases small_prime_cases hm_prime hm10 with h | h | h | h <;> rw [h] at hmod <;> contradiction
  · intro hp
    have hq2 : 2 ≤ q := hp.two_le
    by_cases h2 : q = 2
    · subst h2; decide
    by_cases h3 : q = 3
    · subst h3; decide
    by_cases h5 : q = 5
    · subst h5; decide
    by_cases h7 : q = 7
    · subst h7; decide
    have hdvd : ∀ d : Nat, d.Prime → q ≠ d → q % d ≠ 0 := by
      intro d hd hne hmod
      have : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hp).mp this with rfl | rfl
      · exact hd.ne_one rfl
      · exact hne rfl
    simp only [isSmallPrime, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne, ne_eq]
    right
    refine ⟨⟨⟨⟨hq2, hdvd 2 (by decide) h2⟩, hdvd 3 (by decide) h3⟩,
      hdvd 5 (by decide) h5⟩, hdvd 7 (by decide) h7⟩

private lemma checkGood_iff_good {k : Nat} (hk : k ≤ 108) :
    checkGood k = true ↔ OMA.S_oeis_a081053.Good k := by
  constructor
  · intro h
    simp only [checkGood, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨p, hp_mem, hlt, hsp⟩
    have hp : p.Prime := by
      rcases hp_mem with rfl | rfl | rfl | rfl <;> decide
    have hq : (k - p ^ 2).Prime := (isSmallPrime_iff_prime (by omega)).mp hsp
    exact ⟨p, k - p ^ 2, hp, hq, by omega⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hp10 : p ≤ 10 := by nlinarith
    have hq2 : 2 ≤ q := hq.two_le
    have hsp : isSmallPrime (p ^ 2 + q - p ^ 2) = true := by
      rw [Nat.add_sub_cancel_left]
      exact (isSmallPrime_iff_prime (by omega)).mpr hq
    simp only [checkGood, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨p, small_prime_cases hp hp10, by omega, hsp⟩

private lemma checkGood_eq_mem_termsList :
    (List.range 109).all (fun k => k == 0 || (checkGood k == termsList.contains k)) = true := by
  decide

private lemma mem_termsList_iff_mem_terms (k : Nat) :
    k ∈ termsList ↔ k ∈ OMA.S_oeis_a081053.terms := by
  simp only [termsList, OMA.S_oeis_a081053.terms, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton]

end OMA.S_oeis_a081053.Helper

theorem OMA.solution : type_of% @OMA.S_oeis_a081053.main := by
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk108⟩
  have hall := List.all_eq_true.mp OMA.S_oeis_a081053.Helper.checkGood_eq_mem_termsList
  have hk_eq := hall k (List.mem_range.mpr (by omega))
  have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
  simp only [hk0, Bool.false_or, beq_iff_eq] at hk_eq
  rw [← OMA.S_oeis_a081053.Helper.checkGood_iff_good hk108, hk_eq, List.contains_iff_mem,
    OMA.S_oeis_a081053.Helper.mem_termsList_iff_mem_terms]
