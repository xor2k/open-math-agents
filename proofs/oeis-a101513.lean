import OMAStatements.S_oeis_a101513
open OMA.S_oeis_a101513

namespace A101513

def eligible (k m : ℕ) : Prop :=
  0 < m ∧ m ∉ (st k).2 ∧ ∃ x ∈ row k, 1 < Nat.gcd m x

lemma row_next (k : ℕ) :
    row (k + 2) = (Finset.range (k + 3)).image (Nat.nth (eligible (k + 1))) := by
  rfl

lemma used_next (k : ℕ) : (st (k + 1)).2 = (st k).2 ∪ row (k + 1) := by
  cases k with
  | zero => decide +revert
  | succ k => rfl

lemma mem_used {m k : ℕ} : m ∈ (st k).2 ↔ ∃ j ≤ k, m ∈ row j := by
  induction k with
  | zero => simp [row, st]
  | succ k ih =>
    rw [used_next, Finset.mem_union, ih]
    constructor
    · rintro (⟨j, hj, hm⟩ | hm)
      · exact ⟨j, by omega, hm⟩
      · exact ⟨k + 1, le_rfl, hm⟩
    · rintro ⟨j, hj, hm⟩
      by_cases h : j ≤ k
      · exact Or.inl ⟨j, h, hm⟩
      · have he : j = k + 1 := by omega
        exact Or.inr (he ▸ hm)

lemma gcd_gt_of_dvd {d x y : ℕ} (hd : 1 < d) (hx : 0 < x)
    (h₁ : d ∣ x) (h₂ : d ∣ y) : 1 < Nat.gcd x y := by
  exact hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) (Nat.dvd_gcd h₁ h₂))

lemma eligible_infinite {k x : ℕ} (hx : x ∈ row k) (hx' : 1 < x) :
    (Set.ofPred (eligible k)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  let c := max b (((st k).2).sup id) + 1
  let m := c * x
  have hc : b < c := by dsimp [c]; omega
  have hcu : ((st k).2).sup id < c := by dsimp [c]; omega
  have hcm : c ≤ m := by dsimp [m]; nlinarith
  have hm : 0 < m := by omega
  have hmu : m ∉ (st k).2 := by
    intro h
    have hh : m ≤ ((st k).2).sup id := Finset.le_sup (f := id) h
    omega
  have hxm : x ∣ m := by dsimp [m]; exact dvd_mul_left x c
  exact ⟨m, ⟨hm, hmu, x, hx, gcd_gt_of_dvd hx' hm hxm dvd_rfl⟩, hc.trans_le hcm⟩

lemma row_later (k : ℕ) :
    (row (k + 1)).card = k + 2 ∧ ∀ x ∈ row (k + 1), 1 < x := by
  induction k with
  | zero => norm_num [row, st]
  | succ k ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (row (k + 1)).card by rw [ih.1]; omega)
    have hi := eligible_infinite hx (ih.2 x hx)
    change (row (k + 2)).card = k + 3 ∧ ∀ x ∈ row (k + 2), 1 < x
    rw [row_next]
    constructor
    · rw [Finset.card_image_iff.mpr (Nat.nth_strictMono hi).injective.injOn, Finset.card_range]
    · intro m hm
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hpos, _, y, _, hy⟩ := Nat.nth_mem i (fun hf => (hi hf).elim)
      exact hy.trans_le (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _))

lemma row_inf (k : ℕ) : (Set.ofPred (eligible (k + 1))).Infinite := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (row (k + 1)).card by
    rw [(row_later k).1]
    omega)
  exact eligible_infinite hx ((row_later k).2 x hx)

lemma row_mem_next {k m : ℕ} (hm : m ∈ row (k + 2)) : eligible (k + 1) m := by
  rw [row_next] at hm
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
  exact Nat.nth_mem i (fun hf => (row_inf k hf).elim)

lemma row_mem_small {k m : ℕ} (hm : eligible (k + 1) m) (hk : m < k + 3) :
    m ∈ row (k + 2) := by
  classical
  rw [row_next]
  exact Finset.mem_image.mpr
    ⟨Nat.count (eligible (k + 1)) m,
      Finset.mem_range.mpr ((Nat.count_le _).trans_lt hk), Nat.nth_count hm⟩

lemma row_mem_le {k m x : ℕ} (hm : eligible (k + 1) m)
    (hx : x ∈ row (k + 2)) (hle : m ≤ x) : m ∈ row (k + 2) := by
  classical
  rw [row_next] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hc := Nat.nth_count hm
  refine Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr ?_, hc⟩
  have h := (Nat.nth_strictMono (row_inf k)).le_iff_le.mp (hc.le.trans hle)
  exact h.trans_lt (Finset.mem_range.mp hi)

lemma row_pos (k m : ℕ) (hm : m ∈ row k) : 0 < m := by
  cases k with
  | zero =>
    simp [row, st] at hm
    omega
  | succ k => exact (by decide : 0 < 1).trans ((row_later k).2 m hm)

lemma row_card (k : ℕ) : (row k).card = k + 1 := by
  cases k with
  | zero => simp [row, st]
  | succ k => exact (row_later k).1

lemma row_disjoint {k l : ℕ} (h : k < l) : Disjoint (row k) (row l) := by
  apply Finset.disjoint_left.mpr
  intro m hm hn
  cases l with
  | zero => omega
  | succ l =>
    cases l with
    | zero =>
      have hk : k = 0 := by omega
      subst k
      simp [row, st] at hm hn
      omega
    | succ l =>
      exact (row_mem_next hn).2.1 (mem_used.mpr ⟨k, by omega, hm⟩)

lemma bounded_primes {q : ℕ} (hq : 0 < q)
    (havoid : ∀ k x, x ∈ row k → ¬ q ∣ x) :
    ∀ k x, x ∈ row (k + 1) → ∀ p : ℕ, Nat.Prime p → p ∣ x →
      p ≤ max q ((row 1).sup id) := by
  intro k
  induction k with
  | zero =>
    intro x hx p hp hd
    exact (Nat.le_of_dvd (row_pos 1 x hx) hd).trans
      ((Finset.le_sup (f := id) hx).trans (le_max_right _ _))
  | succ k ih =>
    intro x hx p hp hpdx
    obtain ⟨_, _, y, hy, hg⟩ := row_mem_next hx
    let d := Nat.gcd x y
    have hd : 1 < d := hg
    have hdy : d ∣ y := Nat.gcd_dvd_right x y
    have hdx : d ∣ x := Nat.gcd_dvd_left x y
    have hqd : q ∣ q * d := dvd_mul_right q d
    have hpos : 0 < q * d := Nat.mul_pos hq (by omega)
    have hel : eligible (k + 1) (q * d) :=
      ⟨hpos, fun hm => by
        obtain ⟨j, _, hj⟩ := mem_used.mp hm
        exact havoid j _ hj hqd,
        y, hy, gcd_gt_of_dvd hd hpos (dvd_mul_left d q) hdy⟩
    have hlt : x < q * d := by
      by_contra! h
      exact havoid (k + 2) _ (row_mem_le hel hx h) hqd
    obtain ⟨t, ht⟩ := hdx
    rcases hp.dvd_mul.mp (ht ▸ hpdx) with hpd | hpt
    · exact ih y hy p hp (hpd.trans hdy)
    · have htt : t < q := by
        by_contra! hh
        have hle := Nat.mul_le_mul_left d hh
        rw [Nat.mul_comm d q, ← ht] at hle
        omega
      have htpos : 0 < t := by
        by_contra! h
        have hz : t = 0 := by omega
        have hxpos := row_pos (k + 2) x hx
        rw [ht, hz, Nat.mul_zero] at hxpos
        omega
      exact ((Nat.le_of_dvd htpos hpt).trans htt.le).trans (le_max_left _ _)

lemma row_surjective (m : ℕ) (hm : 0 < m) : ∃ k, m ∈ row k := by
  by_contra hn
  have hmused (k : ℕ) : m ∉ (st k).2 := by
    intro h
    obtain ⟨j, _, hj⟩ := mem_used.mp h
    exact hn ⟨j, hj⟩
  have hm1 : 1 < m := by
    by_contra! h
    have he : m = 1 := by omega
    exact hn ⟨0, by simp [he, row, st]⟩
  have hlate (k : ℕ) (hk : m ≤ k) (x : ℕ) (hx : x ∈ row k) : ¬ m ∣ x := by
    intro hd
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have he : eligible (j + 1) m :=
      ⟨hm, hmused _, x, hx, gcd_gt_of_dvd hm1 hm dvd_rfl hd⟩
    exact hn ⟨j + 2, row_mem_small he (by omega)⟩
  let q := m * (((st m).2).sup id + 1)
  have hq : ((st m).2).sup id < q := by
    have h := Nat.mul_le_mul_right (((st m).2).sup id + 1) (show 1 ≤ m by omega)
    rw [Nat.one_mul] at h
    exact (Nat.lt_succ_self _).trans_le h
  have hqpos : 0 < q := by omega
  have havoid (k x : ℕ) (hx : x ∈ row k) : ¬ q ∣ x := by
    intro hd
    by_cases hk : m ≤ k
    · exact hlate k hk x hx ((dvd_mul_right m _ : m ∣ q).trans hd)
    · have hused : x ∈ (st m).2 := mem_used.mpr ⟨k, by omega, hx⟩
      have hbound : x ≤ ((st m).2).sup id := Finset.le_sup (f := id) hused
      have hle := Nat.le_of_dvd (row_pos k x hx) hd
      omega
  let B := max q ((row 1).sup id)
  let k := q * B
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (row (k + 1)).card by rw [row_card]; omega)
  have hx1 := (row_later k).2 x hx
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  have hpB : p ≤ B := bounded_primes hqpos havoid k x hx p hp hpx
  have hqp : q ∣ q * p := dvd_mul_right q p
  have hpos : 0 < q * p := Nat.mul_pos hqpos hp.pos
  have hel : eligible (k + 1) (q * p) :=
    ⟨hpos, fun he => by
      obtain ⟨j, _, hj⟩ := mem_used.mp he
      exact havoid j _ hj hqp,
      x, hx, gcd_gt_of_dvd hp.one_lt hpos (dvd_mul_left p q) hpx⟩
  have hle : q * p ≤ k := Nat.mul_le_mul_left q hpB
  exact havoid (k + 2) _ (row_mem_small hel (by omega)) hqp

end A101513

theorem OMA.solution : type_of% @OMA.S_oeis_a101513.main := by
  refine ⟨A101513.row_pos, A101513.row_card, ?_, A101513.row_surjective⟩
  intro k l h
  rcases lt_or_gt_of_ne h with hkl | hlk
  · exact A101513.row_disjoint hkl
  · exact (A101513.row_disjoint hlk).symm
