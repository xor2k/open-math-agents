import OMAStatements.S_oeis_a398792

open OMA.S_oeis_a398792

private theorem oddCount_succ (n x : ℕ) :
    oddCount (n + 1) x = oddCount n x + (collatz^[n]) x % 2 := by
  have hn : n ∉ (Finset.range n).filter (fun i => (collatz^[i]) x % 2 = 1) := by
    simp
  unfold oddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hn, h]
  · have hzero : (collatz^[n]) x % 2 = 0 := by omega
    rw [hzero, Nat.add_zero]

private theorem collatz_add_even (x d : ℕ) :
    collatz (x + 2 * d) = collatz x + 3 ^ (x % 2) * d := by
  have hp : (x + 2 * d) % 2 = x % 2 := by omega
  by_cases hx : x % 2 = 0
  · simp only [collatz, hp, hx, if_true, pow_zero, one_mul]
    omega
  · have hodd : x % 2 = 1 := by omega
    simp only [collatz, hp, hodd, Nat.one_ne_zero, if_false, pow_one]
    omega

/-- A shift by a multiple of (2^n) changes the endpoint by a multiple of
(3^{mathrm{oddCount}(n,x)}) and preserves the odd count. -/
private theorem iterate_translate (n x k : ℕ) :
    (collatz^[n]) (x + 2 ^ n * k) = (collatz^[n]) x + 3 ^ (oddCount n x) * k ∧
      oddCount n (x + 2 ^ n * k) = oddCount n x := by
  induction n generalizing k with
  | zero => simp [oddCount]
  | succ n ih =>
    have hshift : 2 ^ (n + 1) * k = 2 ^ n * (2 * k) := by
      rw [pow_succ, mul_assoc]
    obtain ⟨hiter, hcount⟩ := ih (2 * k)
    rw [← hshift, mul_left_comm (3 ^ (oddCount n x)) 2 k] at hiter
    rw [← hshift] at hcount
    have hparity : (collatz^[n]) (x + 2 ^ (n + 1) * k) % 2 = (collatz^[n]) x % 2 := by
      rw [hiter]
      omega
    constructor
    · simp only [Function.iterate_succ_apply']
      rw [hiter, collatz_add_even, oddCount_succ, pow_add]
      ac_rfl
    · simp only [oddCount_succ, hcount, hparity]

private abbrev Merges (n r : ℕ) : Prop :=
  (collatz^[n]) r = (collatz^[n]) (r + 1) ∧ oddCount n r = oddCount n (r + 1)

private theorem merges_succ {n r : ℕ} (h : Merges n r) : Merges (n + 1) r := by
  obtain ⟨hiter, hcount⟩ := h
  constructor
  · simp only [Function.iterate_succ_apply', hiter]
  · simp only [oddCount_succ, hiter, hcount]

private theorem merges_translate {n r : ℕ} (h : Merges n r) : Merges n (r + 2 ^ n) := by
  obtain ⟨hiter, hcount⟩ := h
  obtain ⟨hleft, hleftCount⟩ := iterate_translate n r 1
  obtain ⟨hright, hrightCount⟩ := iterate_translate n (r + 1) 1
  simp only [mul_one] at hleft hleftCount hright hrightCount
  have hr : r + 2 ^ n + 1 = r + 1 + 2 ^ n := by ac_rfl
  constructor
  · rw [hr, hleft, hright, hiter, hcount]
  · rw [hr, hleftCount, hrightCount, hcount]

theorem OMA.solution : type_of% @OMA.S_oeis_a398792.main := by
  intro n
  let good (j : ℕ) := (Finset.range (2 ^ j)).filter (Merges j)
  let shift := addRightEmbedding (2 ^ n : ℕ)
  have hdisj : Disjoint (good n) ((good n).map shift) := by
    rw [Finset.disjoint_left]
    intro r hr hrshift
    have hlt : r < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    obtain ⟨s, _, hs⟩ := Finset.mem_map.mp hrshift
    change s + 2 ^ n = r at hs
    omega
  have hsubset : good n ∪ (good n).map shift ⊆ good (n + 1) := by
    intro r hr
    change r ∈ (Finset.range (2 ^ (n + 1))).filter (Merges (n + 1))
    simp only [Finset.mem_filter, Finset.mem_range, pow_succ]
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨hlt, hm⟩ := Finset.mem_filter.mp hr
      exact ⟨by have := Finset.mem_range.mp hlt; omega, merges_succ hm⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hr
      obtain ⟨hlt, hm⟩ := Finset.mem_filter.mp hs
      change s + 2 ^ n < 2 ^ n * 2 ∧ Merges (n + 1) (s + 2 ^ n)
      exact ⟨by have := Finset.mem_range.mp hlt; omega, merges_succ (merges_translate hm)⟩
  change 2 * (good n).card ≤ (good (n + 1)).card
  calc
    2 * (good n).card = (good n ∪ (good n).map shift).card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, two_mul]
    _ ≤ (good (n + 1)).card := Finset.card_le_card hsubset
