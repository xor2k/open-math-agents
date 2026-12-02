import OMAReductions.R_OeisA234694_conjecture_1_R2
import Mathlib

/-! Finite cases 10 ≤ n ≤ 60 of A234694 conjecture (i).

For each n we exhibit a k with 0 < k < n such that p = k + prime(n - k) and prime(p) - p + 1
are prime. The relevant primes are below 33^2 = 1089, so primality is decided by trial
division up to 32, and `nth Nat.Prime i = q` follows from `count Nat.Prime q = i`. -/

namespace A234694Small

/-- Trial division up to 32, valid below 33^2. -/
def PB (m : ℕ) : Prop := 2 ≤ m ∧ ∀ d < 33, 2 ≤ d → d * d ≤ m → ¬ d ∣ m

instance : DecidablePred PB := fun m => by unfold PB; infer_instance

lemma prime_iff_PB {m : ℕ} (hm : m < 1089) : m.Prime ↔ PB m := by
  rw [Nat.prime_def_le_sqrt]
  unfold PB
  refine and_congr_right fun _ => ⟨fun h d _ hd2 hdd => h d hd2 (Nat.le_sqrt.mpr hdd), fun h d hd2 hds => ?_⟩
  have hdd : d * d ≤ m := Nat.le_sqrt.mp hds
  have hd : d < 33 := by nlinarith
  exact h d hd hd2 hdd

lemma count_eq {x : ℕ} (hx : x ≤ 1089) : Nat.count Nat.Prime x = Nat.count PB x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (by omega)]
    by_cases h : x.Prime
    · rw [if_pos h, if_pos ((prime_iff_PB (by omega)).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((prime_iff_PB (by omega)).mpr h'))]

lemma nth_eq {q i : ℕ} (hq : q < 1089) (hp : PB q) (hc : Nat.count PB q = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← hc, ← count_eq hq.le]
  exact Nat.nth_count ((prime_iff_PB hq).mpr hp)

lemma good (n k q r : ℕ) (hk : 1 ≤ k ∧ k < n)
    (h : q < 1089 ∧ PB q ∧ Nat.count PB q = n - k - 1 ∧ r < 1089 ∧ PB r ∧
      Nat.count PB r = k + q - 1 ∧ k + q < 1089 ∧ PB (k + q) ∧ r - (k + q) + 1 < 1089 ∧
      PB (r - (k + q) + 1)) : 0 < OeisA234694.a n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hq := nth_eq h1 h2 h3
  have hr := nth_eq h4 h5 h6
  unfold OeisA234694.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨k, Finset.mem_Ico.mpr hk, ?_⟩
  dsimp only
  rw [hq, hr, if_pos ⟨(prime_iff_PB h7).mpr h8, (prime_iff_PB h9).mpr h10⟩]
  norm_num

theorem case10 : 0 < OeisA234694.a 10 :=
  good 10 6 7 41 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case11 : 0 < OeisA234694.a 11 :=
  good 11 8 5 41 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case12 : 0 < OeisA234694.a 12 :=
  good 12 10 3 41 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case13 : 0 < OeisA234694.a 13 :=
  good 13 6 17 83 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case14 : 0 < OeisA234694.a 14 :=
  good 14 10 7 59 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case15 : 0 < OeisA234694.a 15 :=
  good 15 12 5 59 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case16 : 0 < OeisA234694.a 16 :=
  good 16 14 3 59 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case17 : 0 < OeisA234694.a 17 :=
  good 17 12 11 83 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case18 : 0 < OeisA234694.a 18 :=
  good 18 6 37 191 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case19 : 0 < OeisA234694.a 19 :=
  good 19 2 59 283 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case20 : 0 < OeisA234694.a 20 :=
  good 20 16 7 83 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case21 : 0 < OeisA234694.a 21 :=
  good 21 18 5 83 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case22 : 0 < OeisA234694.a 22 :=
  good 22 20 3 83 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case23 : 0 < OeisA234694.a 23 :=
  good 23 12 31 191 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case24 : 0 < OeisA234694.a 24 :=
  good 24 18 13 127 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case25 : 0 < OeisA234694.a 25 :=
  good 25 20 11 127 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case26 : 0 < OeisA234694.a 26 :=
  good 26 4 79 431 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case27 : 0 < OeisA234694.a 27 :=
  good 27 18 23 179 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case28 : 0 < OeisA234694.a 28 :=
  good 28 24 7 127 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case29 : 0 < OeisA234694.a 29 :=
  good 29 26 5 127 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case30 : 0 < OeisA234694.a 30 :=
  good 30 28 3 127 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case31 : 0 < OeisA234694.a 31 :=
  good 31 24 17 179 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case32 : 0 < OeisA234694.a 32 :=
  good 32 24 19 191 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case33 : 0 < OeisA234694.a 33 :=
  good 33 26 17 191 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case34 : 0 < OeisA234694.a 34 :=
  good 34 28 13 179 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case35 : 0 < OeisA234694.a 35 :=
  good 35 30 11 179 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case36 : 0 < OeisA234694.a 36 :=
  good 36 30 13 191 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case37 : 0 < OeisA234694.a 37 :=
  good 37 32 11 191 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case38 : 0 < OeisA234694.a 38 :=
  good 38 34 7 179 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case39 : 0 < OeisA234694.a 39 :=
  good 39 36 5 179 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case40 : 0 < OeisA234694.a 40 :=
  good 40 38 3 179 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case41 : 0 < OeisA234694.a 41 :=
  good 41 38 5 191 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case42 : 0 < OeisA234694.a 42 :=
  good 42 40 3 191 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case43 : 0 < OeisA234694.a 43 :=
  good 43 30 41 353 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case44 : 0 < OeisA234694.a 44 :=
  good 44 20 89 599 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case45 : 0 < OeisA234694.a 45 :=
  good 45 6 167 1031 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case46 : 0 < OeisA234694.a 46 :=
  good 46 34 37 353 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case47 : 0 < OeisA234694.a 47 :=
  good 47 38 23 283 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case48 : 0 < OeisA234694.a 48 :=
  good 48 10 163 1031 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case49 : 0 < OeisA234694.a 49 :=
  good 49 26 83 599 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case50 : 0 < OeisA234694.a 50 :=
  good 50 42 19 283 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case51 : 0 < OeisA234694.a 51 :=
  good 51 44 17 283 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case52 : 0 < OeisA234694.a 52 :=
  good 52 42 29 353 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case53 : 0 < OeisA234694.a 53 :=
  good 53 16 157 1031 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case54 : 0 < OeisA234694.a 54 :=
  good 54 48 13 283 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case55 : 0 < OeisA234694.a 55 :=
  good 55 50 11 283 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case56 : 0 < OeisA234694.a 56 :=
  good 56 26 113 797 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case57 : 0 < OeisA234694.a 57 :=
  good 57 48 23 353 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case58 : 0 < OeisA234694.a 58 :=
  good 58 54 7 283 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case59 : 0 < OeisA234694.a 59 :=
  good 59 56 5 283 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

theorem case60 : 0 < OeisA234694.a 60 :=
  good 60 58 3 283 ⟨by norm_num, by norm_num⟩ (by decide +kernel)

end A234694Small

theorem OMA.solution : OMA.R_OeisA234694_conjecture_1_R2.H1 := by
  intro n h1 h2
  interval_cases n
  · exact A234694Small.case10
  · exact A234694Small.case11
  · exact A234694Small.case12
  · exact A234694Small.case13
  · exact A234694Small.case14
  · exact A234694Small.case15
  · exact A234694Small.case16
  · exact A234694Small.case17
  · exact A234694Small.case18
  · exact A234694Small.case19
  · exact A234694Small.case20
  · exact A234694Small.case21
  · exact A234694Small.case22
  · exact A234694Small.case23
  · exact A234694Small.case24
  · exact A234694Small.case25
  · exact A234694Small.case26
  · exact A234694Small.case27
  · exact A234694Small.case28
  · exact A234694Small.case29
  · exact A234694Small.case30
  · exact A234694Small.case31
  · exact A234694Small.case32
  · exact A234694Small.case33
  · exact A234694Small.case34
  · exact A234694Small.case35
  · exact A234694Small.case36
  · exact A234694Small.case37
  · exact A234694Small.case38
  · exact A234694Small.case39
  · exact A234694Small.case40
  · exact A234694Small.case41
  · exact A234694Small.case42
  · exact A234694Small.case43
  · exact A234694Small.case44
  · exact A234694Small.case45
  · exact A234694Small.case46
  · exact A234694Small.case47
  · exact A234694Small.case48
  · exact A234694Small.case49
  · exact A234694Small.case50
  · exact A234694Small.case51
  · exact A234694Small.case52
  · exact A234694Small.case53
  · exact A234694Small.case54
  · exact A234694Small.case55
  · exact A234694Small.case56
  · exact A234694Small.case57
  · exact A234694Small.case58
  · exact A234694Small.case59
  · exact A234694Small.case60
