import OMAStatements.S_mo_210286

open OMA.S_mo_210286

namespace Mo210286

open ArithmeticFunction

def rankList : ℕ → List ℕ
  | 1 => [1]
  | 2 => []
  | 3 => [2]
  | 4 => [3]
  | 5 => [5]
  | 6 => [4, 8]
  | 7 => [13]
  | 8 => [7, 21]
  | 9 => [17, 34]
  | 10 => [11, 55]
  | 11 => [89]
  | 12 => [6, 9, 12, 16, 18, 24, 36, 48, 72, 144]
  | 13 => [233]
  | 14 => [29, 377]
  | 15 => [10, 61, 122, 305, 610]
  | 16 => [47, 141, 329, 987]
  | 17 => [1597]
  | 18 => [19, 38, 68, 76, 136, 152, 323, 646, 1292, 2584]
  | 19 => [37, 113, 4181]
  | 20 => [15, 33, 41, 123, 165, 205, 451, 615, 1353, 2255, 6765]
  | _ => []

lemma rankFinset_of_check (n b : ℕ) (l : List ℕ)
    (hpos : 0 < Nat.fib n) (hbound : Nat.fib n < b * b)
    (hcheck : ∀ a < b, a ∣ Nat.fib n →
      (HasRank a n ↔ a ∈ l) ∧
        (HasRank (Nat.fib n / a) n ↔ Nat.fib n / a ∈ l))
    (hlisted : l.all (fun d => decide (HasRank d n)) = true) :
    (Nat.fib n).divisors.filter (fun d => HasRank d n) = l.toFinset := by
  apply Finset.ext
  intro d
  simp only [Finset.mem_filter, Nat.mem_divisors, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hd, _⟩, hr⟩
    by_cases hsmall : d < b
    · exact (hcheck d hsmall hd).1.mp hr
    · obtain ⟨q, hq⟩ := hd
      have hqb : q < b := by
        by_contra hbq
        apply (not_le_of_gt hbound)
        calc
          b * b ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
          _ = Nat.fib n := hq.symm
      have hqd : q ∣ Nat.fib n := ⟨d, hq.trans (Nat.mul_comm d q)⟩
      have hquot : Nat.fib n / q = d :=
        Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos hqd hpos) hq
      have hc := (hcheck q hqb hqd).2
      rw [hquot] at hc
      exact hc.mp hr
  · intro hm
    have hr : HasRank d n := of_decide_eq_true (List.all_eq_true.mp hlisted d hm)
    exact ⟨⟨hr.2.1, Nat.ne_of_gt hpos⟩, hr⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma rankList_spec (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) :
    (Nat.fib n).divisors.filter (fun d => HasRank d n) = (rankList n).toFinset := by
  refine rankFinset_of_check n 83 (rankList n) ?_ ?_ ?_ ?_
  · exact Nat.fib_pos.mpr (by omega)
  · interval_cases n <;> decide
  · interval_cases n <;> decide +kernel
  · interval_cases n <;> decide +kernel

lemma mu_of_square_dvd {n p : ℕ} (hp : p ≠ 1) (hd : p * p ∣ n) :
    moebius n = 0 :=
  moebius_eq_zero_of_not_squarefree (fun h => hp (Nat.isUnit_iff.mp (h p hd)))

lemma mu_of_coprime_product {n a b : ℕ} {u v w : ℤ}
    (ha : moebius a = u) (hb : moebius b = v) (hn : n = a * b)
    (hab : Nat.Coprime a b) (hw : u * v = w) : moebius n = w := by
  rw [hn, isMultiplicative_moebius.map_mul_of_coprime hab, ha, hb]
  exact hw

@[local simp] lemma mu2 : moebius 2 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu3 : moebius 3 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu5 : moebius 5 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu7 : moebius 7 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu11 : moebius 11 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu13 : moebius 13 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu17 : moebius 17 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu19 : moebius 19 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu29 : moebius 29 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu37 : moebius 37 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu41 : moebius 41 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu47 : moebius 47 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu61 : moebius 61 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu89 : moebius 89 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu113 : moebius 113 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu233 : moebius 233 = -1 := moebius_apply_prime (by norm_num)
@[local simp] lemma mu1597 : moebius 1597 = -1 := moebius_apply_prime (by norm_num)

@[local simp] lemma mu4 : moebius 4 = 0 :=
  mu_of_square_dvd (p := 2) (by decide) (by decide)
@[local simp] lemma mu8 : moebius 8 = 0 :=
  mu_of_square_dvd (p := 2) (by decide) (by decide)
@[local simp] lemma mu9 : moebius 9 = 0 :=
  mu_of_square_dvd (p := 3) (by decide) (by decide)
@[local simp] lemma mu12 : moebius 12 = 0 :=
  mu_of_square_dvd (p := 2) (by decide) (by decide)
@[local simp] lemma mu18 : moebius 18 = 0 :=
  mu_of_square_dvd (p := 3) (by decide) (by decide)
@[local simp] lemma mu24 : moebius 24 = 0 :=
  mu_of_square_dvd (p := 2) (by decide) (by decide)
@[local simp] lemma mu36 : moebius 36 = 0 :=
  mu_of_square_dvd (p := 2) (by decide) (by decide)
@[local simp] lemma mu68 : moebius 68 = 0 :=
  mu_of_square_dvd (p := 2) (by decide) (by decide)
@[local simp] lemma mu72 : moebius 72 = 0 :=
  mu_of_square_dvd (p := 2) (by decide) (by decide)
@[local simp] lemma mu76 : moebius 76 = 0 :=
  mu_of_square_dvd (p := 2) (by decide) (by decide)
@[local simp] lemma mu1292 : moebius 1292 = 0 :=
  mu_of_square_dvd (p := 2) (by decide) (by decide)

@[local simp] lemma mu6 : moebius 6 = 1 :=
  mu_of_coprime_product mu2 mu3 rfl (by decide) (by decide)
@[local simp] lemma mu10 : moebius 10 = 1 :=
  mu_of_coprime_product mu2 mu5 rfl (by decide) (by decide)
@[local simp] lemma mu15 : moebius 15 = 1 :=
  mu_of_coprime_product mu3 mu5 rfl (by decide) (by decide)
@[local simp] lemma mu21 : moebius 21 = 1 :=
  mu_of_coprime_product mu3 mu7 rfl (by decide) (by decide)
@[local simp] lemma mu33 : moebius 33 = 1 :=
  mu_of_coprime_product mu3 mu11 rfl (by decide) (by decide)
@[local simp] lemma mu34 : moebius 34 = 1 :=
  mu_of_coprime_product mu2 mu17 rfl (by decide) (by decide)
@[local simp] lemma mu38 : moebius 38 = 1 :=
  mu_of_coprime_product mu2 mu19 rfl (by decide) (by decide)
@[local simp] lemma mu55 : moebius 55 = 1 :=
  mu_of_coprime_product mu5 mu11 rfl (by decide) (by decide)
@[local simp] lemma mu123 : moebius 123 = 1 :=
  mu_of_coprime_product mu3 mu41 rfl (by decide) (by decide)
@[local simp] lemma mu141 : moebius 141 = 1 :=
  mu_of_coprime_product mu3 mu47 rfl (by decide) (by decide)
@[local simp] lemma mu165 : moebius 165 = -1 :=
  mu_of_coprime_product mu3 mu55 rfl (by decide) (by decide)
@[local simp] lemma mu205 : moebius 205 = 1 :=
  mu_of_coprime_product mu5 mu41 rfl (by decide) (by decide)
@[local simp] lemma mu305 : moebius 305 = 1 :=
  mu_of_coprime_product mu5 mu61 rfl (by decide) (by decide)
@[local simp] lemma mu323 : moebius 323 = 1 :=
  mu_of_coprime_product mu17 mu19 rfl (by decide) (by decide)
@[local simp] lemma mu329 : moebius 329 = 1 :=
  mu_of_coprime_product mu7 mu47 rfl (by decide) (by decide)
@[local simp] lemma mu377 : moebius 377 = 1 :=
  mu_of_coprime_product mu13 mu29 rfl (by decide) (by decide)
@[local simp] lemma mu451 : moebius 451 = 1 :=
  mu_of_coprime_product mu11 mu41 rfl (by decide) (by decide)
@[local simp] lemma mu615 : moebius 615 = -1 :=
  mu_of_coprime_product mu3 mu205 rfl (by decide) (by decide)
@[local simp] lemma mu646 : moebius 646 = -1 :=
  mu_of_coprime_product mu2 mu323 rfl (by decide) (by decide)
@[local simp] lemma mu987 : moebius 987 = -1 :=
  mu_of_coprime_product mu3 mu329 rfl (by decide) (by decide)
@[local simp] lemma mu1353 : moebius 1353 = -1 :=
  mu_of_coprime_product mu3 mu451 rfl (by decide) (by decide)
@[local simp] lemma mu2255 : moebius 2255 = -1 :=
  mu_of_coprime_product mu5 mu451 rfl (by decide) (by decide)
@[local simp] lemma mu4181 : moebius 4181 = 1 :=
  mu_of_coprime_product mu37 mu113 rfl (by decide) (by decide)
@[local simp] lemma mu6765 : moebius 6765 = 1 :=
  mu_of_coprime_product mu15 mu451 rfl (by decide) (by decide)

set_option maxHeartbeats 0 in
lemma rankList_sum (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) :
    ∑ d ∈ (rankList n).toFinset, f d = f n := by
  have hnodup : (rankList n).Nodup := by
    interval_cases n <;> decide
  rw [List.sum_toFinset f hnodup]
  interval_cases n <;>
    norm_num [rankList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      f, moebius_apply_one]

end Mo210286

theorem OMA.solution : type_of% @OMA.S_mo_210286.main := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
  rw [Mo210286.rankList_spec n hlo hhi]
  exact Mo210286.rankList_sum n hlo hhi
