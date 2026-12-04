import OMAStatements.S_oeis_a121065
open OMA.S_oeis_a121065

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma block_bound : ∀ i : Fin 1000, blockEs i ≤ 7 ∧ (7 ≤ blockEs i → 317 ≤ i.val) := by
  decide

private lemma small_count (suffix : ℕ → ℕ) {m : ℕ} (hm : m < 1000000) :
    letterCount suffix m = if m = 0 then 1 else blockEs (m % 1000) + blockEs (m / 1000) := by
  have h1 : m / 1000 < 1000 := by omega
  have h2 : m / 1000000 = 0 := Nat.div_eq_of_lt hm
  have h3 : m / 1000000000 = 0 := Nat.div_eq_of_lt (by omega)
  have h4 : m / 1000000000000 = 0 := Nat.div_eq_of_lt (by omega)
  have h5 : m / 1000000000000000 = 0 := Nat.div_eq_of_lt (by omega)
  have h6 : m / 1000000000000000000 = 0 := Nat.div_eq_of_lt (by omega)
  have h7 : m / 1000000000000000000000 = 0 := Nat.div_eq_of_lt (by omega)
  have h8 : m < 1000^8 := by omega
  by_cases hz : m = 0
  · simp [letterCount, hz]
  · simp only [letterCount, if_neg hz, if_pos h8]
    have hb : blockEs 0 = 0 := by decide
    norm_num [lowEs, List.range_succ, List.foldl_append, h2, h3, h4, h5, h6, h7,
      Nat.mod_eq_of_lt h1, hb]

private lemma least_eq_of (suffix : ℕ → ℕ) {n m : ℕ}
    (hm : letterCount suffix m = n)
    (hmin : ∀ k < m, letterCount suffix k ≠ n) : leastWord suffix n = m := by
  apply le_antisymm
  · exact Nat.sInf_le hm
  · apply Nat.le_of_not_gt
    intro h
    have hmem : sInf {j : ℕ | letterCount suffix j = n} ∈
        {j : ℕ | letterCount suffix j = n} := Nat.sInf_mem ⟨m, hm⟩
    exact hmin _ h hmem

private lemma sample : letterCount (fun _ => 0) 1117317317317317317317 = 50 := by decide

private lemma initial_two : leastWord (fun _ => 0) 2 = 3 := by
  apply least_eq_of
  · decide
  · intro k hk
    interval_cases k <;> decide

private lemma initial_eight : leastWord (fun _ => 0) 8 = 1317 := by
  apply least_eq_of
  · decide
  · intro k hk hc
    rw [small_count _ (by omega)] at hc
    split at hc
    · omega
    · obtain ⟨hb, hb'⟩ := block_bound ⟨k % 1000, Nat.mod_lt _ (by decide)⟩
      change blockEs (k % 1000) ≤ 7 at hb
      change 7 ≤ blockEs (k % 1000) → 317 ≤ k % 1000 at hb'
      generalize hq : k / 1000 = q at hc
      have hqb : q ≤ 1 := by omega
      interval_cases q
      · have d : blockEs 0 = 0 := by decide
        rw [d] at hc
        omega
      · have d : blockEs 1 = 1 := by decide
        rw [d] at hc
        have hr := hb' (by omega)
        omega

private lemma initial_nine : leastWord (fun _ => 0) 9 = 3317 := by
  apply least_eq_of
  · decide
  · intro k hk hc
    rw [small_count _ (by omega)] at hc
    split at hc
    · omega
    · obtain ⟨hb, hb'⟩ := block_bound ⟨k % 1000, Nat.mod_lt _ (by decide)⟩
      change blockEs (k % 1000) ≤ 7 at hb
      change 7 ≤ blockEs (k % 1000) → 317 ≤ k % 1000 at hb'
      generalize hq : k / 1000 = q at hc
      have hqb : q ≤ 3 := by omega
      interval_cases q
      · have d : blockEs 0 = 0 := by decide
        rw [d] at hc
        omega
      · have d : blockEs 1 = 1 := by decide
        rw [d] at hc
        omega
      · have d : blockEs 2 = 0 := by decide
        rw [d] at hc
        omega
      · have d : blockEs 3 = 2 := by decide
        rw [d] at hc
        have hr := hb' (by omega)
        omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a121065.main) := by
  intro h
  have hrec := (h (fun _ => 0)).1
  let a (n : ℕ) : ℤ := leastWord (fun _ => 0) n
  change ∀ n : ℕ, 9 < n → a n = a (n - 1) + 1000 * a (n - 7) - 1000 * a (n - 8) at hrec
  have hbase : ∀ k : ℕ, a (k + 9) - 1000 * a (k + 2) = 317 := by
    intro k
    induction k with
    | zero =>
      norm_num [a, initial_two, initial_nine]
    | succ k ih =>
      have he := hrec (k.succ + 9) (by omega)
      rw [show k.succ + 9 - 1 = k + 9 by omega,
        show k.succ + 9 - 7 = k.succ + 2 by omega,
        show k.succ + 9 - 8 = k + 2 by omega] at he
      change a (k.succ + 9) - 1000 * a (k.succ + 2) = 317
      rw [he]
      omega
  have hstep (n : ℕ) (hn : 2 ≤ n) : a (n + 7) = 1000 * a n + 317 := by
    have hh := hbase (n - 2)
    rw [show n - 2 + 9 = n + 7 by omega, show n - 2 + 2 = n by omega] at hh
    omega
  have h8 : a 8 = 1317 := by norm_num [a, initial_eight]
  have h15 := hstep 8 (by decide)
  have h22 := hstep 15 (by decide)
  have h29 := hstep 22 (by decide)
  have h36 := hstep 29 (by decide)
  have h43 := hstep 36 (by decide)
  have h50 := hstep 43 (by decide)
  norm_num at h15 h22 h29 h36 h43 h50
  have hupper : leastWord (fun _ => 0) 50 ≤ 1117317317317317317317 := Nat.sInf_le sample
  have hupper' : a 50 ≤ 1117317317317317317317 := by
    change (leastWord (fun _ => 0) 50 : ℤ) ≤ _
    exact_mod_cast hupper
  omega
