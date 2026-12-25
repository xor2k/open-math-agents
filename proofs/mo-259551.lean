import OMAStatements.S_mo_259551

open OMA.S_mo_259551

namespace Aux259551

/-- Real number core of the Newton polygon step. -/
lemma real_step (a t m : ℝ) (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N) (ha0 : 0 < a) (ha1 : a < 1)
    (ht : 0 ≤ t) (hm : 0 ≤ m) (hmN : m ^ (N * (q - 1)) = a)
    (hle : m ≤ max (a * t) (t ^ q)) (hge : t ^ q ≤ max m (a * t)) : t ^ q = m := by
  have hq1 : q = (q - 1) + 1 := by omega
  have htq : t ^ q = t * t ^ (q - 1) := by
    conv_lhs => rw [hq1, pow_succ]
    ring
  have hlt : a < t ^ (q - 1) := by
    by_contra hcon
    have hcon : t ^ (q - 1) ≤ a := not_lt.mp hcon
    have h1 : t ^ q ≤ a * t := by
      rw [htq, mul_comm a t]
      exact mul_le_mul_of_nonneg_left hcon ht
    have h2 : m ≤ a * t := le_trans hle (max_le le_rfl h1)
    have h3 : m ^ (N * (q - 1) * (q - 1)) ≤ (a * t) ^ (N * (q - 1) * (q - 1)) :=
      pow_le_pow_left₀ hm h2 _
    have h4 : (a * t) ^ (N * (q - 1) * (q - 1)) ≤ a ^ (N * (q - 1) * (q - 1)) * a ^ (N * (q - 1)) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha0.le _)
      calc t ^ (N * (q - 1) * (q - 1)) = (t ^ (q - 1)) ^ (N * (q - 1)) := by
            rw [← pow_mul]; ring_nf
        _ ≤ a ^ (N * (q - 1)) := pow_le_pow_left₀ (pow_nonneg ht _) hcon _
    have h5 : m ^ (N * (q - 1) * (q - 1)) = a ^ (q - 1) := by
      rw [pow_mul, hmN]
    have h6 : a ^ (N * (q - 1) * (q - 1)) * a ^ (N * (q - 1)) < a ^ (q - 1) := by
      rw [← pow_add]
      apply pow_lt_pow_right_of_lt_one₀ ha0 ha1
      have hq2 : 1 ≤ q - 1 := by omega
      nlinarith [Nat.mul_le_mul hN hq2, Nat.mul_le_mul (Nat.mul_le_mul hN hq2) hq2]
    linarith
  have htpos : 0 < t := by
    rcases ht.eq_or_lt with h | h
    · exfalso
      rw [← h, zero_pow (by omega)] at hlt
      linarith
    · exact h
  have hlt2 : a * t < t ^ q := by
    rw [htq, mul_comm a t]
    exact mul_lt_mul_of_pos_left hlt htpos
  apply le_antisymm
  · rcases le_max_iff.mp hge with h | h
    · exact h
    · linarith
  · exact le_trans hle (max_le hlt2.le le_rfl)

end Aux259551

open Aux259551 in
theorem OMA.solution : type_of% @OMA.S_mo_259551.main := by
  intro K _ abv hna pi hpi0 hpi1
  have part1 : ∀ q : ℕ, 2 ≤ q → ∀ (r : ℕ) (x : K),
      (ltSeries pi q)^[r + 1] x = 0 → (ltSeries pi q)^[r] x ≠ 0 →
      abv x ^ (q ^ r * (q - 1)) = abv pi := by
    intro q hq r
    have hq1 : q = (q - 1) + 1 := by omega
    induction r with
    | zero =>
      intro x h1 h0
      simp only [Function.iterate_zero, id_eq, zero_add, Function.iterate_one] at h1 h0
      have hx : x ^ (q - 1) = -pi := by
        have h2 : x * (pi + x ^ (q - 1)) = 0 := by
          have h3 : x * (pi + x ^ (q - 1)) = pi * x + x ^ ((q - 1) + 1) := by ring
          rw [h3, ← hq1]
          exact h1
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd h h0
        · exact eq_neg_of_add_eq_zero_right h
      rw [pow_zero, one_mul, ← map_pow, hx, abv.map_neg]
    | succ r ih =>
      intro x h1 h0
      rw [Function.iterate_succ_apply] at h1 h0
      have hm := ih (ltSeries pi q x) h1 h0
      have hpos : 1 ≤ q ^ r := Nat.one_le_pow _ _ (by omega)
      have hstep : abv x ^ q = abv (ltSeries pi q x) := by
        apply real_step (abv pi) (abv x) (abv (ltSeries pi q x)) q (q ^ r) hq hpos hpi0 hpi1
          (abv.nonneg x) (abv.nonneg _) hm
        · have := hna (pi * x) (x ^ q)
          rw [map_mul, map_pow] at this
          exact this
        · have h2 : x ^ q = ltSeries pi q x + -(pi * x) := by
            unfold ltSeries
            ring
          have := hna (ltSeries pi q x) (-(pi * x))
          rw [← h2, abv.map_neg, map_mul, map_pow] at this
          exact this
      rw [← hm, ← hstep, ← pow_mul]
      congr 1
      ring
  refine ⟨part1, ?_⟩
  intro p hp r S hcard hS
  have hq : 2 ≤ p ^ 2 := by nlinarith
  have hk : p ^ r * (p - 1) ≠ 0 := by
    have h1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ p - 1 := by omega
    exact (Nat.mul_pos h1 h2).ne'
  have hexp : (p + 1) * p ^ r * (p ^ r * (p - 1)) = (p ^ 2) ^ r * (p ^ 2 - 1) := by
    have h3 : (p + 1) * (p - 1) = p ^ 2 - 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (k + 1) ^ 2 = (k + 1 + 1) * k + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    rw [← h3, ← pow_mul, mul_comm 2 r, pow_mul, sq]
    ring
  have hprod : (abv (∏ x ∈ S, x) ^ ((p + 1) * p ^ r)) ^ (p ^ r * (p - 1))
      = (abv pi) ^ (p ^ r * (p - 1)) := by
    rw [← pow_mul, hexp, map_prod, ← Finset.prod_pow]
    rw [Finset.prod_congr rfl (fun x hx => part1 (p ^ 2) hq r x (hS x hx).1 (hS x hx).2)]
    rw [Finset.prod_const, hcard]
  exact (pow_left_inj₀ (pow_nonneg (abv.nonneg _) _) hpi0.le hk).mp hprod
