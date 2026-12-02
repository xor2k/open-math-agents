import OMAReductions.R_oeis_a060199_R1
import Mathlib

/-!
For each lower cube, search the next 320 integers for four primes below the upper cube.
Primality is checked by taking a gcd against a product containing every possible
divisor up to the square root.
-/

namespace A060199

/-- The product of the `2 ^ k` consecutive integers starting at `a`. -/
private def intervalProduct : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => intervalProduct k a * intervalProduct k (a + 2 ^ k)

private theorem dvd_intervalProduct (k a d : ℕ) (ha : a ≤ d) (hd : d < a + 2 ^ k) :
    d ∣ intervalProduct k a := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero] at hd
    have h : d = a := by omega
    subst d
    exact dvd_rfl
  | succ k ih =>
    rw [intervalProduct]
    rw [pow_succ] at hd
    by_cases h : d < a + 2 ^ k
    · exact dvd_mul_of_dvd_left (ih a ha h) _
    · exact dvd_mul_of_dvd_right (ih (a + 2 ^ k) (by omega) (by omega)) _

private def primeTest (bound product p : ℕ) : Bool :=
  2 ≤ p && p < (bound + 1) ^ 2 && Nat.gcd p product == 1

private theorem primeTest_sound (k p : ℕ)
    (h : primeTest (2 ^ k) (intervalProduct k 1) p = true) : p.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hp, hsq⟩, hg⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, fun m hm hmp hdiv => ?_⟩
  have hsqrt : p.sqrt < 2 ^ k + 1 := Nat.sqrt_lt.mpr (by simpa only [pow_two] using hsq)
  have hprod := dvd_intervalProduct k 1 m (by omega) (by omega)
  have hgcd := Nat.dvd_gcd hdiv hprod
  rw [hg] at hgcd
  have := Nat.dvd_one.mp hgcd
  omega

/-- Search at most `fuel` consecutive integers starting at `p`, stopping after `need` hits. -/
private def search (test : ℕ → Bool) : (fuel p need : ℕ) → Bool
  | _, _, 0 => true
  | 0, _, _ + 1 => false
  | fuel + 1, p, need + 1 =>
    if test p then search test fuel (p + 1) need
    else search test fuel (p + 1) (need + 1)

private theorem le_card_of_search {test : ℕ → Bool} {s : Finset ℕ}
    (fuel p need : ℕ) (htest : ∀ q, p ≤ q → test q = true → q ∈ s)
    (h : search test fuel p need = true) :
    need ≤ (s.filter (p ≤ ·)).card := by
  induction fuel generalizing p need with
  | zero =>
    cases need with
    | zero => exact Nat.zero_le _
    | succ need => simp [search] at h
  | succ fuel ih =>
    cases need with
    | zero => exact Nat.zero_le _
    | succ need =>
      have hsub : s.filter (p + 1 ≤ ·) ⊆ s.filter (p ≤ ·) := by
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨hq.1, by omega⟩
      have hnext (q : ℕ) (hq : p + 1 ≤ q) := htest q (by omega)
      cases ht : test p
      · simp only [search, ht, Bool.false_eq_true, if_false] at h
        exact (ih (p + 1) (need + 1) hnext h).trans (Finset.card_le_card hsub)
      · simp only [search, ht, if_true] at h
        have hstrict : s.filter (p + 1 ≤ ·) ⊂ s.filter (p ≤ ·) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
          intro heq
          have hm : p ∈ s.filter (p ≤ ·) :=
            Finset.mem_filter.mpr ⟨htest p le_rfl ht, le_rfl⟩
          rw [← heq, Finset.mem_filter] at hm
          omega
        exact (ih (p + 1) need hnext h).trans_lt (Finset.card_lt_card hstrict)

private def checkRange (k first count : ℕ) : Bool :=
  let product := intervalProduct k 1
  (List.range' first count).all (fun n =>
    search (fun p => p < (n + 1) ^ 3 && primeTest (2 ^ k) product p) 320 (n ^ 3 + 1) 4)

private def cubePrimes (n : ℕ) : Finset ℕ :=
  (Finset.Ioo (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime

private theorem checkedRange (k first count : ℕ) (h : checkRange k first count = true)
    (n : ℕ) (hlo : first ≤ n) (hhi : n < first + count) : 4 ≤ (cubePrimes n).card := by
  have hmem : n ∈ List.range' first count := by
    refine List.mem_range'.mpr ⟨n - first, by omega, ?_⟩
    simp only [one_mul]
    omega
  have hsearch := List.all_eq_true.mp h n hmem
  have htest (p : ℕ) (hlo' : n ^ 3 + 1 ≤ p) (hp : (decide (p < (n + 1) ^ 3) &&
      primeTest (2 ^ k) (intervalProduct k 1) p) = true) : p ∈ cubePrimes n := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hlo', hp.1⟩, primeTest_sound k p hp.2⟩
  exact (le_card_of_search 320 (n ^ 3 + 1) 4 htest hsearch).trans
    (Finset.card_filter_le _ _)

private theorem cubeOne : 4 ≤ (cubePrimes 1).card := by
  have hs : ({2, 3, 5, 7} : Finset ℕ) ⊆ cubePrimes 1 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [cubePrimes, Finset.mem_filter, Finset.mem_Ioo]
  calc
    4 = ({2, 3, 5, 7} : Finset ℕ).card := by decide
    _ ≤ _ := Finset.card_le_card hs

private theorem check_2_3 : checkRange 3 2 2 = true := by decide +kernel
private theorem check_4_9 : checkRange 5 4 6 = true := by decide +kernel
private theorem check_10_63 : checkRange 9 10 54 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem check_64_255 : checkRange 12 64 192 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem check_256_400 : checkRange 13 256 145 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem check_401_600 : checkRange 14 401 200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem check_601_800 : checkRange 15 601 200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem check_801_1000 : checkRange 15 801 200 = true := by decide +kernel

private theorem finite_range (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 1000) :
    4 ≤ (cubePrimes n).card := by
  by_cases h : n = 1
  · subst n
    exact cubeOne
  by_cases h : n < 4
  · exact checkedRange 3 2 2 check_2_3 n (by omega) h
  by_cases h : n < 10
  · exact checkedRange 5 4 6 check_4_9 n (by omega) h
  by_cases h : n < 64
  · exact checkedRange 9 10 54 check_10_63 n (by omega) h
  by_cases h : n < 256
  · exact checkedRange 12 64 192 check_64_255 n (by omega) h
  by_cases h : n < 401
  · exact checkedRange 13 256 145 check_256_400 n (by omega) h
  by_cases h : n < 601
  · exact checkedRange 14 401 200 check_401_600 n (by omega) h
  by_cases h : n < 801
  · exact checkedRange 15 601 200 check_601_800 n (by omega) h
  exact checkedRange 15 801 200 check_801_1000 n (by omega) (by omega)

end A060199

theorem OMA.solution : OMA.R_oeis_a060199_R1.H1 := A060199.finite_range
