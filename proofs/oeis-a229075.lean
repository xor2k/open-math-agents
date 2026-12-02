import OMAStatements.S_oeis_a229075
import Mathlib
import Mathlib.Tactic.Eval

namespace OMA.S_oeis_a229075
namespace Verification

/-- Above the cutoff, and below its square, primality is equivalent to being coprime
to the product of the primes below the cutoff. -/
private theorem coprime_prod_iff_prime {l : List ℕ} {bound n : ℕ}
    (hl : ∀ p, p ∈ l ↔ p < bound ∧ p.Prime)
    (hbound : bound ≤ n) (hn : 2 ≤ n) (hsq : n < bound ^ 2) :
    n.Coprime l.prod ↔ n.Prime := by
  constructor
  · intro hc
    by_contra hp
    have hfac : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hlt : n.minFac < bound := by
      by_contra! h
      exact (not_lt_of_ge ((Nat.pow_le_pow_left h 2).trans
        (Nat.minFac_sq_le_self (by omega) hp))) hsq
    have hd := List.dvd_prod ((hl _).mpr ⟨hlt, hfac⟩)
    have hg := Nat.dvd_gcd (Nat.minFac_dvd n) hd
    change n.gcd l.prod = 1 at hc
    rw [hc] at hg
    exact hfac.ne_one (Nat.dvd_one.mp hg)
  · intro hp
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hm := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
      (fun p h => Nat.prime_iff.mp ((hl p).mp h).2) hd
    exact (not_lt_of_ge hbound) ((hl _).mp hm).1

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (n.minFac == n)

private theorem smallPrime_spec (n : ℕ) : smallPrime n = true ↔ n.Prime := by
  simp [smallPrime, Nat.prime_def_minFac]

private def smallPrimes : List ℕ := (List.range 264).filter smallPrime

private def tinyProd : ℕ := eval% smallPrimes.foldl (· * ·) 1

set_option maxHeartbeats 0 in
private theorem tinyProd_eq : tinyProd = smallPrimes.prod := by
  have h : tinyProd = smallPrimes.foldl (· * ·) 1 := by decide +kernel
  exact h.trans List.prod_eq_foldl_nat.symm

private theorem mem_smallPrimes (p : ℕ) : p ∈ smallPrimes ↔ p < 264 ∧ p.Prime := by
  simp [smallPrimes, smallPrime_spec]

private def mediumPrime (n : ℕ) : Bool :=
  if n < 264 then smallPrime n else n.gcd tinyProd == 1

private theorem mediumPrime_spec {n : ℕ} (hn : n < 69000) :
    mediumPrime n = true ↔ n.Prime := by
  unfold mediumPrime
  split
  · exact smallPrime_spec n
  · rename_i h
    rw [beq_iff_eq]
    rw [tinyProd_eq]
    exact coprime_prod_iff_prime mem_smallPrimes (by omega) (by omega)
      (hn.trans (by decide : 69000 < 264 ^ 2))

private def mediumPrimes (bound : ℕ) : List ℕ := (List.range bound).filter mediumPrime

private theorem mem_mediumPrimes {bound : ℕ} (hb : bound ≤ 69000) (p : ℕ) :
    p ∈ mediumPrimes bound ↔ p < bound ∧ p.Prime := by
  simp only [mediumPrimes, List.mem_filter, List.mem_range]
  exact and_congr_right fun h => mediumPrime_spec (h.trans_le hb)

private def primeBlocks (width blocks : ℕ) : List (List ℕ) :=
  (List.range blocks).map fun i => (List.range' (width * i) width).filter mediumPrime

private theorem primeBlocks_flatten (width blocks : ℕ) :
    (primeBlocks width blocks).flatten = mediumPrimes (width * blocks) := by
  induction blocks with
  | zero => simp [primeBlocks, mediumPrimes]
  | succ blocks ih =>
    simp only [primeBlocks, List.range_succ, List.map_append, List.flatten_append,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    change (primeBlocks width blocks).flatten ++
        (List.range' (width * blocks) width).filter mediumPrime = _
    rw [ih]
    simp only [mediumPrimes, Nat.mul_succ, List.range_add, ← List.range'_eq_map_range,
      List.filter_append]

private theorem list_eq_of_checked_entries {α : Type} {l r : List α} {n : ℕ}
    (hl : l.length = n) (hr : r.length = n) (h : ∀ i < n, l[i]? = r[i]?) : l = r := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · exact h i hi
  · rw [List.getElem?_eq_none (show l.length ≤ i by omega),
      List.getElem?_eq_none (show r.length ≤ i by omega)]

private theorem prod_map_prod (l : List (List ℕ)) :
    (l.map List.prod).prod = l.flatten.prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.flatten_cons, List.prod_append, ih]

private def productChunks : List ℕ := eval% (primeBlocks 1000 69).map List.prod

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem productChunks_eq : productChunks = (primeBlocks 1000 69).map List.prod := by
  apply list_eq_of_checked_entries (n := 69)
  · decide +kernel
  · simp [primeBlocks]
  · intro i hi
    interval_cases i <;> decide +kernel

private def largeProd : ℕ := eval% productChunks.prod

set_option maxHeartbeats 0 in
private theorem largeProd_eq : largeProd = (mediumPrimes 69000).prod := by
  have h : largeProd = productChunks.prod := by decide +kernel
  rw [h, productChunks_eq, prod_map_prod, primeBlocks_flatten]

private def primeTest (n : ℕ) : Bool :=
  if n < 69000 then mediumPrime n
  else (n.gcd tinyProd == 1) && (n.gcd largeProd == 1)

private theorem primeTest_spec {n : ℕ} (hn : n < 69000 ^ 2) :
    primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split
  · apply mediumPrime_spec
    assumption
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [tinyProd_eq, largeProd_eq]
    have hlarge := coprime_prod_iff_prime (mem_mediumPrimes (le_refl 69000))
      (show 69000 ≤ n by omega) (show 2 ≤ n by omega) hn
    refine ⟨fun hc => hlarge.mp hc.2, fun hp => ⟨?_, hlarge.mpr hp⟩⟩
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hm := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
      (fun p hm => Nat.prime_iff.mp ((mem_smallPrimes p).mp hm).2) hd
    have := ((mem_smallPrimes n).mp hm).1
    omega

private theorem length_mediumPrimes {bound : ℕ} (hb : bound ≤ 69000) :
    (mediumPrimes bound).length = Nat.count Nat.Prime bound := by
  rw [Nat.count, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  exact Bool.eq_iff_iff.mpr ((mediumPrime_spec ((List.mem_range.mp hp).trans_le hb)).trans
    (Iff.of_eq decide_eq_true_eq).symm)

private theorem nth_mediumPrimes {bound : ℕ} (hb : bound ≤ 69000)
    (i : ℕ) (hi : i < (mediumPrimes bound).length) :
    Nat.nth Nat.Prime i = (mediumPrimes bound)[i] := by
  induction bound with
  | zero => simp [mediumPrimes] at hi
  | succ bound ih =>
    have hb' : bound ≤ 69000 := by omega
    have hstep : mediumPrimes (bound + 1) =
        mediumPrimes bound ++ [bound].filter mediumPrime := by
      simp only [mediumPrimes, List.range_succ, List.filter_append]
    by_cases h : i < (mediumPrimes bound).length
    · simpa only [hstep, List.getElem_append_left h] using ih hb' h
    · have hp : mediumPrime bound = true := by
        by_contra! hp
        simp [hstep, hp] at hi
        exact h hi
      have hp' : bound.Prime := (mediumPrime_spec (by omega)).mp hp
      have heq : i = (mediumPrimes bound).length := by
        simp [hstep, hp] at hi
        omega
      have happ : mediumPrimes (bound + 1) = mediumPrimes bound ++ [bound] := by
        simpa [hp] using hstep
      have hsub : i - (mediumPrimes bound).length = 0 := by omega
      calc
        Nat.nth Nat.Prime i = bound := by
          rw [heq, length_mediumPrimes hb', Nat.nth_count hp']
        _ = (mediumPrimes (bound + 1))[i] := by
          simp only [happ, List.getElem_append_right (Nat.le_of_not_gt h), hsub,
            List.getElem_cons_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def initialPrimeBlocks : List (List ℕ) := eval% primeBlocks 1105 44

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem initialPrimeBlocks_eq : initialPrimeBlocks = primeBlocks 1105 44 := by
  apply list_eq_of_checked_entries (n := 44)
  · decide +kernel
  · simp [primeBlocks]
  · intro i hi
    interval_cases i <;> decide +kernel

private def initialPrimes : List ℕ := initialPrimeBlocks.flatten

private theorem initialPrimes_eq : initialPrimes = mediumPrimes 48620 := by
  rw [initialPrimes, initialPrimeBlocks_eq, primeBlocks_flatten]

private theorem initialPrimes_mem_bound {p : ℕ} (h : p ∈ initialPrimes) : p < 48620 :=
  ((mem_mediumPrimes (bound := 48620) (by decide) p).mp (initialPrimes_eq ▸ h)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem initialPrimes_length : initialPrimes.length = 5001 := by
  decide +kernel

private def squareSums : List ℕ :=
  initialPrimes.zipWith (fun p q => p ^ 2 + q ^ 2) initialPrimes.tail

private theorem squareSums_length : squareSums.length = 5000 := by
  simp [squareSums, initialPrimes_length]

private theorem squareSums_getElem (i : ℕ) (hi : i < squareSums.length) :
    squareSums[i] = Nat.nth Nat.Prime i ^ 2 + Nat.nth Nat.Prime (i + 1) ^ 2 := by
  have hi' : i < initialPrimes.length := by
    rw [squareSums_length] at hi
    rw [initialPrimes_length]
    omega
  have hi'' : i + 1 < initialPrimes.length := by
    rw [squareSums_length] at hi
    rw [initialPrimes_length]
    omega
  simp only [squareSums, List.getElem_zipWith, List.getElem_tail]
  have h₀ := nth_mediumPrimes (by decide : 48620 ≤ 69000) i (initialPrimes_eq ▸ hi')
  have h₁ := nth_mediumPrimes (by decide : 48620 ≤ 69000) (i + 1) (initialPrimes_eq ▸ hi'')
  simp only [initialPrimes_eq, h₀, h₁]

private theorem squareSums_bound {s c : ℕ} (hs : s ∈ squareSums) (hc : c ≤ 150) :
    s + c < 69000 ^ 2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have h : i < min initialPrimes.length initialPrimes.tail.length := by
    simpa only [squareSums, List.length_zipWith] using hi
  have hp : i < initialPrimes.length := lt_of_lt_of_le h (min_le_left _ _)
  have hq : i < initialPrimes.tail.length := lt_of_lt_of_le h (min_le_right _ _)
  have hp' := initialPrimes_mem_bound (List.getElem_mem hp)
  have hq' := initialPrimes_mem_bound (List.mem_of_mem_tail (List.getElem_mem hq))
  simp only [squareSums, List.getElem_zipWith]
  calc
    _ ≤ 48619 ^ 2 + 48619 ^ 2 + 150 :=
      Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left (by omega) 2)
        (Nat.pow_le_pow_left (by omega) 2)) hc
    _ < 69000 ^ 2 := by decide

private def computedCount (c : ℕ) : ℕ :=
  squareSums.countP fun s => primeTest (s + c)

private theorem computedCount_eq_count {c : ℕ} (hc : c ≤ 150) :
    computedCount c = count c := by
  have hs : squareSums = (List.range 5000).map fun i =>
      Nat.nth Nat.Prime i ^ 2 + Nat.nth Nat.Prime (i + 1) ^ 2 := by
    apply List.ext_getElem
    · simp [squareSums_length]
    · intro i hi _
      rw [List.getElem_map, List.getElem_range]
      exact squareSums_getElem i hi
  unfold computedCount count
  rw [← Nat.count_eq_card_filter_range, Nat.count]
  change _ = (List.range 5000).countP
    ((fun s : ℕ => decide (s + c).Prime) ∘
      fun i => Nat.nth Nat.Prime i ^ 2 + Nat.nth Nat.Prime (i + 1) ^ 2)
  rw [← List.countP_map, ← hs]
  apply List.countP_congr
  intro s hm
  simp [primeTest_spec (squareSums_bound hm hc)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem computedCount_twentyOne : computedCount 21 = 1154 := by
  decide +kernel

private theorem count_even_le {c : ℕ} (hc : c % 2 = 0) : count c ≤ 1 := by
  have hsub : ((Finset.range 5000).filter fun i =>
      (Nat.nth Nat.Prime i ^ 2 + Nat.nth Nat.Prime (i + 1) ^ 2 + c).Prime) ⊆ {0} := by
    intro i hi
    rw [Finset.mem_singleton]
    by_contra hne
    have hp := Nat.add_two_le_nth_prime i
    have hq := Nat.add_two_le_nth_prime (i + 1)
    have hp' : Odd (Nat.nth Nat.Prime i) := (Nat.prime_nth_prime i).odd_iff.mpr (by omega)
    have hq' : Odd (Nat.nth Nat.Prime (i + 1)) :=
      (Nat.prime_nth_prime (i + 1)).odd_iff.mpr (by omega)
    have he := ((hp'.pow (n := 2)).add_odd (hq'.pow (n := 2))).add (Nat.even_iff.mpr hc)
    have hlt : 2 < Nat.nth Nat.Prime i ^ 2 + Nat.nth Nat.Prime (i + 1) ^ 2 + c := by
      have hsq := Nat.pow_le_pow_left (show 3 ≤ Nat.nth Nat.Prime i by omega) 2
      omega
    rcases (Finset.mem_filter.mp hi).2.eq_two_or_odd' with h | h
    · omega
    · exact (Nat.not_odd_iff_even.mpr he) h
  simpa only [count, Finset.card_singleton] using Finset.card_le_card hsub

private def checkOffsets (block : ℕ) : Bool :=
  (List.range' (3 * block) 3).all fun k =>
    let c := 2 * k + 1
    (c == 21) || decide (computedCount c ≤ 1083)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem offsets_ok (i : ℕ) (hi : i < 25) : checkOffsets i = true := by
  interval_cases i <;> decide +kernel

private theorem computedCount_odd_le {c : ℕ} (h₁ : c % 2 ≠ 0) (h₂ : c ≤ 150) (h₃ : c ≠ 21) :
    computedCount c ≤ 1083 := by
  let k := c / 2
  let i := k / 3
  have hi : i < 25 := by dsimp [i, k]; omega
  have hm : k ∈ List.range' (3 * i) 3 := by
    rw [List.mem_range'_1]
    dsimp [i]
    omega
  have h := List.all_eq_true.mp (offsets_ok i hi) k hm
  have hk : 2 * k + 1 = c := by dsimp [k]; omega
  simpa [hk, h₃] using h

end Verification
end OMA.S_oeis_a229075

open OMA.S_oeis_a229075.Verification in
theorem OMA.solution : type_of% @OMA.S_oeis_a229075.main := by
  intro c _ hc hne
  rw [← computedCount_eq_count (by decide : 21 ≤ 150), computedCount_twentyOne]
  by_cases he : c % 2 = 0
  · exact (count_even_le he).trans_lt (by decide)
  · rw [← computedCount_eq_count hc]
    exact (computedCount_odd_le he hc hne).trans_lt (by decide)
