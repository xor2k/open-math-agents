import OMAReductions.R_oeis_a343564_R1

/-!
# Finite range verification for A343564 (`n ≤ 120`)

Proves `OMA.R_oeis_a343564_R1.H1`: for `1 ≤ n ≤ 120`, `a n ≤ n` holds if and only if
`n ∈ {1, 2, 3, 5, 7, 11, 19, 31}`.
- For the 8 exceptional values, `a n ≤ n` is verified directly.
- For `{8, 13, 17, 22, 29, 43}`, `n < a n` is verified directly.
- For all remaining `1 ≤ n ≤ 120`, an explicit prime `p` with `p < n`, `2 * n < 3 * p`, and
  `2 * n - p` prime yields `n < a n` via `OMA.R_oeis_a343564_R1.lt_a_of_prime_pair`.
-/

namespace OMA.Proof_oeis_a343564_R1_H1

open OMA.S_oeis_a343564
open OMA.R_oeis_a343564_R1

private def exceptions : Finset ℕ := {1, 2, 3, 5, 7, 11, 19, 31}

private def noClosePair : Finset ℕ := {8, 13, 17, 22, 29, 43}

private def w1 (n : ℕ) : ℕ :=
  match n with
  | 4 => 3 | 6 => 5 | 9 => 7 | 10 => 7 | 12 => 11 | 14 => 11 | 15 => 13 | 16 => 13
  | 18 => 17 | 20 => 17 | _ => 0

private def w2 (n : ℕ) : ℕ :=
  match n with
  | 21 => 19 | 23 => 17 | 24 => 19 | 25 => 19 | 26 => 23 | 27 => 23 | 28 => 19 | 30 => 29
  | 32 => 23 | 33 => 29 | 34 => 31 | 35 => 29 | 36 => 31 | 37 => 31 | 38 => 29 | 39 => 37
  | 40 => 37 | _ => 0

private def w3 (n : ℕ) : ℕ :=
  match n with
  | 41 => 29 | 42 => 41 | 44 => 41 | 45 => 43 | 46 => 31 | 47 => 41 | 48 => 43 | 49 => 37
  | 50 => 47 | 51 => 43 | 52 => 43 | 53 => 47 | 54 => 47 | 55 => 43 | 56 => 53 | 57 => 53
  | 58 => 43 | 59 => 47 | 60 => 59 | _ => 0

private def w4 (n : ℕ) : ℕ :=
  match n with
  | 61 => 43 | 62 => 53 | 63 => 59 | 64 => 61 | 65 => 59 | 66 => 61 | 67 => 61 | 68 => 53
  | 69 => 67 | 70 => 67 | 71 => 59 | 72 => 71 | 73 => 67 | 74 => 59 | 75 => 71 | 76 => 73
  | 77 => 71 | 78 => 73 | 79 => 61 | 80 => 71 | _ => 0

private def w5 (n : ℕ) : ℕ :=
  match n with
  | 81 => 79 | 82 => 67 | 83 => 59 | 84 => 79 | 85 => 73 | 86 => 83 | 87 => 73 | 88 => 79
  | 89 => 71 | 90 => 83 | 91 => 79 | 92 => 83 | 93 => 89 | 94 => 79 | 95 => 89 | 96 => 89
  | 97 => 67 | 98 => 89 | 99 => 97 | 100 => 97 | _ => 0

private def w6 (n : ℕ) : ℕ :=
  match n - 101 with
  | 0 => 89 | 1 => 101 | 2 => 97 | 3 => 101 | 4 => 103 | 5 => 103 | 6 => 101
  | 7 => 107 | 8 => 79 | 9 => 107 | 10 => 109 | 11 => 97 | 12 => 89 | 13 => 101
  | 14 => 103 | 15 => 101 | 16 => 107 | 17 => 109 | 18 => 107 | 19 => 113 | _ => 0

private lemma exceptions_le : ∀ n ∈ exceptions, a n ≤ n := by
  unfold exceptions a
  decide

private lemma noClosePair_gt : ∀ n ∈ noClosePair, n < a n := by
  unfold noClosePair a
  decide

private abbrev closeProp (w : ℕ → ℕ) (n : ℕ) : Prop :=
  (w n).Prime ∧ (2 * n - w n).Prime ∧ w n < n ∧ 2 * n < 3 * w n

private lemma close_1_20 :
    ∀ n ∈ Finset.Icc 1 20, n ∉ exceptions → n ∉ noClosePair → closeProp w1 n := by
  unfold exceptions noClosePair closeProp w1
  decide

private lemma close_21_40 :
    ∀ n ∈ Finset.Icc 21 40, n ∉ exceptions → n ∉ noClosePair → closeProp w2 n := by
  unfold exceptions noClosePair closeProp w2
  decide

private lemma close_41_60 :
    ∀ n ∈ Finset.Icc 41 60, n ∉ exceptions → n ∉ noClosePair → closeProp w3 n := by
  unfold exceptions noClosePair closeProp w3
  decide

private lemma close_61_80 :
    ∀ n ∈ Finset.Icc 61 80, n ∉ exceptions → n ∉ noClosePair → closeProp w4 n := by
  unfold exceptions noClosePair closeProp w4
  decide

private lemma close_81_100 :
    ∀ n ∈ Finset.Icc 81 100, n ∉ exceptions → n ∉ noClosePair → closeProp w5 n := by
  unfold exceptions noClosePair closeProp w5
  decide

private lemma close_101_110 :
    ∀ n ∈ Finset.Icc 101 110, closeProp w6 n := by
  decide

private lemma close_111_120 :
    ∀ n ∈ Finset.Icc 111 120, closeProp w6 n := by
  decide

private lemma exists_close {n : ℕ} (hn1 : 1 ≤ n) (hn120 : n ≤ 120)
    (hex : n ∉ exceptions) (hnc : n ∉ noClosePair) :
    ∃ p : ℕ, p.Prime ∧ (2 * n - p).Prime ∧ p < n ∧ 2 * n < 3 * p := by
  by_cases h20 : n ≤ 20
  · exact ⟨w1 n, close_1_20 n (Finset.mem_Icc.mpr ⟨hn1, h20⟩) hex hnc⟩
  · by_cases h40 : n ≤ 40
    · exact ⟨w2 n, close_21_40 n (Finset.mem_Icc.mpr ⟨by omega, h40⟩) hex hnc⟩
    · by_cases h60 : n ≤ 60
      · exact ⟨w3 n, close_41_60 n (Finset.mem_Icc.mpr ⟨by omega, h60⟩) hex hnc⟩
      · by_cases h80 : n ≤ 80
        · exact ⟨w4 n, close_61_80 n (Finset.mem_Icc.mpr ⟨by omega, h80⟩) hex hnc⟩
        · by_cases h100 : n ≤ 100
          · exact ⟨w5 n, close_81_100 n (Finset.mem_Icc.mpr ⟨by omega, h100⟩) hex hnc⟩
          · by_cases h110 : n ≤ 110
            · exact ⟨w6 n, close_101_110 n (Finset.mem_Icc.mpr ⟨by omega, h110⟩)⟩
            · exact ⟨w6 n, close_111_120 n (Finset.mem_Icc.mpr ⟨by omega, hn120⟩)⟩

end OMA.Proof_oeis_a343564_R1_H1

theorem OMA.solution : OMA.R_oeis_a343564_R1.H1 := by
  intro n hn120 hn1
  constructor
  · intro ha
    by_contra hmem
    have hlt : n < OMA.S_oeis_a343564.a n := by
      by_cases hnc : n ∈ OMA.Proof_oeis_a343564_R1_H1.noClosePair
      · exact OMA.Proof_oeis_a343564_R1_H1.noClosePair_gt n hnc
      · obtain ⟨p, hp, hq, hpn, hclose⟩ :=
          OMA.Proof_oeis_a343564_R1_H1.exists_close hn1 hn120 hmem hnc
        exact OMA.R_oeis_a343564_R1.lt_a_of_prime_pair hp hq hpn hclose
    omega
  · intro hmem
    exact OMA.Proof_oeis_a343564_R1_H1.exceptions_le n hmem
