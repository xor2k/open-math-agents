import OMAStatements.S_mo_50831

namespace OMA.Mo50831

private def Good (n : ℕ) : Prop := 2 ∉ Nat.digits 3 n

private theorem good_div (n : ℕ) : Good n ↔ n % 3 ≤ 1 ∧ Good (n / 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Good, Nat.digits_zero]
  · unfold Good
    rw [Nat.digits_def' (by decide : 1 < 3) hn, List.mem_cons, not_or]
    have hmod := Nat.mod_lt n (by decide : 0 < 3)
    exact and_congr_left' (by omega)

private theorem good_append {n d : ℕ} (hn : Good n) (hd : d ≤ 1) : Good (3 * n + d) := by
  exact (good_div _).2 ⟨by omega, by rwa [show (3 * n + d) / 3 = n by omega]⟩

-- adapted from `binaryTernary_noTriple` in proofs/Green14.green_14_variant_2r2.lean
private theorem good_no_progression {a b c : ℕ} (ha : Good a) (hb : Good b) (hc : Good c)
    (h : a + c = b + b) : a = b ∧ c = b := by
  induction b using Nat.strong_induction_on generalizing a c with
  | h b ih =>
    by_cases hb0 : b = 0
    · omega
    obtain ⟨ha₀, ha₁⟩ := (good_div a).1 ha
    obtain ⟨hb₀, hb₁⟩ := (good_div b).1 hb
    obtain ⟨hc₀, hc₁⟩ := (good_div c).1 hc
    have hmod := congrArg (fun x : ℕ => x % 3) h
    change (a + c) % 3 = (b + b) % 3 at hmod
    rw [Nat.add_mod a c, Nat.add_mod b b,
      Nat.mod_eq_of_lt (show a % 3 + c % 3 < 3 by omega),
      Nat.mod_eq_of_lt (show b % 3 + b % 3 < 3 by omega)] at hmod
    have h₀ : a % 3 = b % 3 ∧ c % 3 = b % 3 := by omega
    have h₁ : a / 3 + c / 3 = b / 3 + b / 3 := by omega
    obtain ⟨hab, hcb⟩ := ih (b / 3) (by omega) ha₁ hb₁ hc₁ h₁
    omega

/-- A ternary digit 2 can be written as twice 1 minus 0, while 0 and 1 can repeat. -/
private theorem good_progression (n : ℕ) :
    ∃ a b, Good a ∧ Good b ∧ b ≤ n ∧ a + n = 2 * b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hzero : Good 0 := by simp [Good, Nat.digits_zero]
      exact ⟨0, 0, hzero, hzero, by omega, by omega⟩
    obtain ⟨a, b, ha, hb, hle, heq⟩ := ih (n / 3) (by omega)
    by_cases hd : n % 3 = 2
    · exact ⟨3 * a + 0, 3 * b + 1, good_append ha (by decide),
        good_append hb (by decide), by omega, by omega⟩
    · have hr : n % 3 ≤ 1 := by omega
      exact ⟨3 * a + n % 3, 3 * b + n % 3, good_append ha hr,
        good_append hb hr, by omega, by omega⟩

open OMA.S_mo_50831

private theorem mem_candidates {k n : ℕ} :
    k ∈ (List.range' 1 n).filter cantor ↔ (1 ≤ k ∧ k ≤ n) ∧ Good (k - 1) := by
  simp only [List.mem_filter, List.mem_range'_1, cantor, decide_eq_true_eq, Good]
  rw [Nat.add_comm 1 n, ← Nat.succ_eq_add_one, Nat.lt_succ_iff]

private theorem completes_progression (n : ℕ) :
    (∃ a ∈ (List.range' 1 n).filter cantor, ∃ b ∈ (List.range' 1 n).filter cantor,
      a + (n + 1) = 2 * b) ↔ ¬ Good n := by
  constructor
  · rintro ⟨a, ha, b, hb, heq⟩ hn
    obtain ⟨⟨ha₀, _⟩, ha₁⟩ := mem_candidates.1 ha
    obtain ⟨⟨hb₀, hbn⟩, hb₁⟩ := mem_candidates.1 hb
    have h : (a - 1) + n = (b - 1) + (b - 1) := by omega
    have hnb := (good_no_progression ha₁ hb₁ hn h).2
    omega
  · intro hn
    obtain ⟨a, b, ha, hb, hle, heq⟩ := good_progression n
    have hlt : b < n := lt_of_le_of_ne hle (fun h => hn (h ▸ hb))
    refine ⟨a + 1, mem_candidates.2 ⟨⟨by omega, by omega⟩, ?_⟩,
      b + 1, mem_candidates.2 ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    · simpa only [Nat.add_sub_cancel] using ha
    · simpa only [Nat.add_sub_cancel] using hb

end OMA.Mo50831

open OMA.S_mo_50831 OMA.Mo50831 in
theorem OMA.solution : type_of% @OMA.S_mo_50831.main := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [greedyList, ih, List.range'_concat, List.filter_append]
    simp only [one_mul, Nat.add_comm 1 n, List.filter_cons, List.filter_nil]
    have hc : cantor (n + 1) = true ↔ Good n := by simp [cantor, Good]
    by_cases hn : Good n
    · rw [if_neg (fun h => (completes_progression n).1 h hn), if_pos (hc.2 hn)]
    · rw [if_pos ((completes_progression n).2 hn), if_neg (fun h => hn (hc.1 h)),
        List.append_nil]
