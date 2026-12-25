import OMAStatements.S_mo_331325

open OMA.S_mo_331325

namespace OMA.P331325

/-- The weight of an exponent vector. -/
def wt {m k : ℕ} (a : Fin k → Fin m) : ℕ := ∑ i, ((a i : ℕ) + 1)

theorem wt_cons {m k : ℕ} (c : Fin m) (b : Fin k → Fin m) :
    wt (Fin.cons c b : Fin (k + 1) → Fin m) = ((c : ℕ) + 1) + wt b := by
  unfold wt
  rw [Fin.sum_univ_succ]
  simp

theorem sum_cons {m k : ℕ} (f : (Fin (k + 1) → Fin m) → ℕ) :
    ∑ a, f a = ∑ b : Fin k → Fin m, ∑ c : Fin m, f (Fin.cons c b) :=
  calc ∑ a, f a
      = ∑ p : Fin m × (Fin k → Fin m), f ((Fin.consEquiv fun _ : Fin (k + 1) => Fin m) p) :=
        (Equiv.sum_comp _ f).symm
    _ = ∑ b : Fin k → Fin m, ∑ c : Fin m, f (Fin.cons c b) := Fintype.sum_prod_type_right _

theorem dvd_small (d x : ℕ) (h0 : 0 < x) (h2 : x < 2 * d) : d ∣ x ↔ x = d := by
  constructor
  · rintro ⟨t, rfl⟩
    have ht2 : t < 2 := by
      have h3 : d * t < d * 2 := by rw [mul_comm d 2]; exact h2
      exact Nat.lt_of_mul_lt_mul_left h3
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at h0
    have ht : t = 1 := by omega
    rw [ht, mul_one]
  · rintro rfl
    exact dvd_rfl

theorem inner (d : ℕ) (hd : 2 ≤ d) (s : ℕ) :
    (Finset.univ.filter fun c : Fin (d - 1) => d ∣ ((c : ℕ) + 1) + s).card =
      if d ∣ s then 0 else 1 := by
  have hlt : s % d < d := Nat.mod_lt _ (by omega)
  have red : ∀ c : Fin (d - 1), d ∣ ((c : ℕ) + 1) + s ↔ (c : ℕ) + 1 + s % d = d := by
    intro c
    have hc := c.isLt
    have hs : (c : ℕ) + 1 + s = d * (s / d) + ((c : ℕ) + 1 + s % d) := by
      have := Nat.div_add_mod s d
      omega
    rw [hs, Nat.dvd_add_right (dvd_mul_right d _)]
    exact dvd_small d _ (by omega) (by omega)
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    rw [red] at hc
    have h0 : s % d = 0 := Nat.mod_eq_zero_of_dvd h
    have := c.isLt
    omega
  · have hr : s % d ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
    rw [Finset.card_eq_one]
    refine ⟨⟨d - s % d - 1, by omega⟩, ?_⟩
    ext c
    have hc := c.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, red]
    omega

/-- Tuples of length k whose weight is divisible by d. -/
def A (d k : ℕ) : ℕ := (Finset.univ.filter fun a : Fin k → Fin (d - 1) => d ∣ wt a).card

theorem A_rec (d k : ℕ) (hd : 2 ≤ d) : A d (k + 1) + A d k = (d - 1) ^ k := by
  have h1 : A d (k + 1) = ∑ b : Fin k → Fin (d - 1), if d ∣ wt b then 0 else 1 := by
    unfold A
    rw [Finset.card_filter, sum_cons]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← inner d hd (wt b), Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [wt_cons]
  have h2 : A d k = ∑ b : Fin k → Fin (d - 1), if d ∣ wt b then 1 else 0 := by
    unfold A
    rw [Finset.card_filter]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have h3 : ∀ b : Fin k → Fin (d - 1),
      ((if d ∣ wt b then 0 else 1) + (if d ∣ wt b then 1 else 0) : ℕ) = 1 := by
    intro b
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun b _ => h3 b]
  simp

theorem A_zero (d : ℕ) : A d 0 = 1 := by
  simp [A, wt]

theorem A_formula (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    (d : ℤ) * A d k = ((d : ℤ) - 1) ^ k + (-1) ^ k * ((d : ℤ) - 1) := by
  induction k with
  | zero =>
    rw [A_zero, Nat.cast_one]
    ring
  | succ k ih =>
    have h := A_rec d k hd
    have hc : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have h' : (A d (k + 1) : ℤ) + A d k = ((d : ℤ) - 1) ^ k := by
      rw [← hc]
      exact_mod_cast h
    linear_combination (d : ℤ) * h' - ih

/-- The number of tuples of length k with entries below m and weight s, computed by recursion. -/
def cnt (m : ℕ) : ℕ → ℕ → ℕ
  | 0, s => if s = 0 then 1 else 0
  | k + 1, s => ∑ c ∈ Finset.range m, if c + 1 ≤ s then cnt m k (s - (c + 1)) else 0

theorem card_wt (m k : ℕ) : ∀ s : ℕ,
    (Finset.univ.filter fun a : Fin k → Fin m => wt a = s).card = cnt m k s := by
  induction k with
  | zero =>
    intro s
    have h0 : ∀ a : Fin 0 → Fin m, wt a = 0 := fun a => by simp [wt]
    simp only [h0]
    by_cases hs : s = 0
    · subst hs
      simp [cnt]
    · have hs' : ¬ (0 = s) := fun h => hs h.symm
      simp [cnt, hs, hs']
  | succ k ih =>
    intro s
    have e : cnt m (k + 1) s =
        ∑ c : Fin m, if (c : ℕ) + 1 ≤ s then cnt m k (s - ((c : ℕ) + 1)) else 0 := by
      rw [cnt]
      exact (Fin.sum_univ_eq_sum_range
        (fun c => if c + 1 ≤ s then cnt m k (s - (c + 1)) else 0) m).symm
    rw [e, Finset.card_filter, sum_cons, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [← ih, Finset.card_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [wt_cons]
      have hiff : ((c : ℕ) + 1 + wt b = s) ↔ (wt b = s - ((c : ℕ) + 1)) := by omega
      exact if_congr hiff rfl rfl
    · apply Finset.sum_eq_zero
      intro b _
      rw [wt_cons, if_neg]
      omega

theorem link (d : ℕ) (hd : 2 ≤ d) :
    invariantCount d = ∑ q ∈ Finset.range (d - 1), gradedCount d q := by
  have hle : ∀ a : Fin d → Fin (d - 1), d ≤ wt a ∧ wt a ≤ d * (d - 1) := by
    intro a
    constructor
    · calc d = ∑ _i : Fin d, 1 := by simp
        _ ≤ wt a := Finset.sum_le_sum fun i _ => by omega
    · calc wt a ≤ ∑ _i : Fin d, (d - 1) :=
            Finset.sum_le_sum fun i _ => by have := (a i).isLt; omega
        _ = d * (d - 1) := by simp
  have key : ∀ (q : ℕ) (a : Fin d → Fin (d - 1)),
      (d ∣ wt a ∧ wt a / d - 1 = q) ↔ wt a = d * (q + 1) := by
    intro q a
    obtain ⟨h1, h2⟩ := hle a
    constructor
    · rintro ⟨hdvd, hq⟩
      have h3 : d * (wt a / d) = wt a := Nat.mul_div_cancel' hdvd
      have h4 : 1 ≤ wt a / d := (Nat.one_le_div_iff (by omega)).2 h1
      have h5 : wt a / d = q + 1 := by omega
      rw [← h3, h5]
    · intro h
      refine ⟨⟨q + 1, h⟩, ?_⟩
      rw [h, Nat.mul_div_cancel_left _ (by omega)]
      omega
  show (Finset.univ.filter fun a : Fin d → Fin (d - 1) => d ∣ wt a).card =
    ∑ q ∈ Finset.range (d - 1), (Finset.univ.filter fun a : Fin d → Fin (d - 1) =>
      wt a = d * (q + 1)).card
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Fin d → Fin (d - 1) => wt a / d - 1)
    (t := Finset.range (d - 1))]
  · refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact key q a
  · intro a _
    rw [Finset.mem_coe, Finset.mem_range]
    have h5 : wt a / d ≤ d - 1 := Nat.div_le_of_le_mul (hle a).2
    show wt a / d - 1 < d - 1
    omega

theorem g30 : gradedCount 3 0 = 1 := (card_wt 2 3 3).trans (by decide)
theorem g31 : gradedCount 3 1 = 1 := (card_wt 2 3 6).trans (by decide)
theorem g40 : gradedCount 4 0 = 1 := (card_wt 3 4 4).trans (by decide)
theorem g41 : gradedCount 4 1 = 19 := (card_wt 3 4 8).trans (by decide)
theorem g42 : gradedCount 4 2 = 1 := (card_wt 3 4 12).trans (by decide)
theorem g50 : gradedCount 5 0 = 1 := (card_wt 4 5 5).trans (by decide)
theorem g51 : gradedCount 5 1 = 101 := (card_wt 4 5 10).trans (by decide)
theorem g52 : gradedCount 5 2 = 101 := (card_wt 4 5 15).trans (by decide)
theorem g53 : gradedCount 5 3 = 1 := (card_wt 4 5 20).trans (by decide)

end OMA.P331325

theorem OMA.solution : type_of% @OMA.S_mo_331325.main :=
  ⟨fun d hd => OMA.P331325.A_formula d hd d, OMA.P331325.link, ⟨OMA.P331325.g30, OMA.P331325.g31⟩,
    ⟨OMA.P331325.g40, OMA.P331325.g41, OMA.P331325.g42⟩,
    ⟨OMA.P331325.g50, OMA.P331325.g51, OMA.P331325.g52, OMA.P331325.g53⟩⟩
