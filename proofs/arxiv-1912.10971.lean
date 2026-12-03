import OMAStatements.S_arxiv_1912_10971
import Mathlib

open OMA.S_arxiv_1912_10971

private lemma advance_nonneg {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {v : Trace n} (hv : ∀ x, 0 ≤ v x) (x : Fin (n + 2) × Bool) :
    0 ≤ advance r v x := by
  rcases x with ⟨i, second⟩
  by_cases h0 : i.val = 0
  · cases second <;> simp [advance, h0]
    exact mul_nonneg (sub_nonneg.mpr hr1) (hv _)
  · by_cases h1 : i.val + 1 < n + 2
    · cases second <;> simp [advance, h0, h1]
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (hv _)) (mul_nonneg hr0 (hv _))
      · exact add_nonneg (mul_nonneg hr0 (hv _)) (mul_nonneg (sub_nonneg.mpr hr1) (hv _))
    · cases second <;> simp [advance, h0, h1]
      exact mul_nonneg (sub_nonneg.mpr hr1) (hv _)

private lemma power_ones_nonneg {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ k x, 0 ≤ power r (ones n) k x := by
  intro k
  induction k with
  | zero => intro x; simp [power, ones]
  | succ k ih => intro x; exact advance_nonneg hr0 hr1 ih x

private lemma advance_le_one {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {v : Trace n} (hv : ∀ x, v x ≤ 1) (x : Fin (n + 2) × Bool) :
    advance r v x ≤ 1 := by
  rcases x with ⟨i, second⟩
  by_cases h0 : i.val = 0
  · cases second <;> simp [advance, h0]
    nlinarith [hv (1, false)]
  · by_cases h1 : i.val + 1 < n + 2
    · cases second <;> simp [advance, h0, h1]
      · nlinarith [hv (previous i, true), hv (⟨i.val + 1, h1⟩, false)]
      · nlinarith [hv (previous i, true), hv (⟨i.val + 1, h1⟩, false)]
    · cases second <;> simp [advance, h0, h1]
      nlinarith [hv (previous i, true)]

private lemma power_ones_le_one {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ k x, power r (ones n) k x ≤ 1 := by
  intro k
  induction k with
  | zero => intro x; simp [power, ones]
  | succ k ih => intro x; exact advance_le_one hr0 hr1 ih x

private lemma abs_advance_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {v w : Trace n} (hvw : ∀ x, |v x| ≤ w x) (x : Fin (n + 2) × Bool) :
    |advance r v x| ≤ advance r w x := by
  rcases x with ⟨i, second⟩
  have hr' : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  by_cases h0 : i.val = 0
  · cases second <;> simp [advance, h0]
    simpa [abs_mul, abs_of_nonneg hr'] using mul_le_mul_of_nonneg_left (hvw _) hr'
  · by_cases h1 : i.val + 1 < n + 2
    · cases second <;> simp [advance, h0, h1]
      · calc |((1 - r) * v (previous i, true) + r * v (⟨i.val + 1, h1⟩, false))|
            ≤ |(1 - r) * v (previous i, true)| + |r * v (⟨i.val + 1, h1⟩, false)| := abs_add_le _ _
          _ = (1 - r) * |v (previous i, true)| + r * |v (⟨i.val + 1, h1⟩, false)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hr', abs_of_nonneg hr0]
          _ ≤ (1 - r) * w (previous i, true) + r * w (⟨i.val + 1, h1⟩, false) :=
              add_le_add (mul_le_mul_of_nonneg_left (hvw _) hr') (mul_le_mul_of_nonneg_left (hvw _) hr0)
      · calc |r * v (previous i, true) + (1 - r) * v (⟨i.val + 1, h1⟩, false)|
            ≤ |r * v (previous i, true)| + |(1 - r) * v (⟨i.val + 1, h1⟩, false)| := abs_add_le _ _
          _ = r * |v (previous i, true)| + (1 - r) * |v (⟨i.val + 1, h1⟩, false)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg hr']
          _ ≤ r * w (previous i, true) + (1 - r) * w (⟨i.val + 1, h1⟩, false) :=
              add_le_add (mul_le_mul_of_nonneg_left (hvw _) hr0) (mul_le_mul_of_nonneg_left (hvw _) hr')
    · cases second <;> simp [advance, h0, h1]
      simpa [abs_mul, abs_of_nonneg hr'] using mul_le_mul_of_nonneg_left (hvw _) hr'

private lemma abs_power_le_power_ones {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {v : Trace n} (hv : ‖v‖ ≤ 1) :
    ∀ k x, |power r v k x| ≤ power r (ones n) k x := by
  intro k
  induction k with
  | zero =>
    intro x
    simpa [power, ones, Real.norm_eq_abs] using (norm_le_pi_norm v x).trans hv
  | succ k ih =>
    intro x
    exact abs_advance_le hr0 hr1 ih x

private lemma convex_comb_eq_one_iff {r a b : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    r * a + (1 - r) * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩
    ring

private lemma power_ones_eq_one_iff {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ k (i : Fin (n + 2)) (second : Bool),
      power r (ones n) k (i, second) = 1 ↔ k ≤ i.val ∧ i.val + k ≤ n + 1 := by
  intro k
  induction k with
  | zero =>
    intro i second
    simp [power, ones]
    omega
  | succ k ih =>
    intro i second
    change advance r (power r (ones n) k) (i, second) = 1 ↔ _
    by_cases h0 : i.val = 0
    · cases second <;> simp [advance, h0]
      have hle := power_ones_le_one (n := n) hr0.le hr1.le k (1, false)
      intro h
      nlinarith
    · by_cases h1 : i.val + 1 < n + 2
      · have ha0 := power_ones_nonneg hr0.le hr1.le k (previous i, true)
        have ha1 := power_ones_le_one hr0.le hr1.le k (previous i, true)
        have hb0 := power_ones_nonneg hr0.le hr1.le k (⟨i.val + 1, h1⟩, false)
        have hb1 := power_ones_le_one hr0.le hr1.le k (⟨i.val + 1, h1⟩, false)
        have heq : advance r (power r (ones n) k) (i, second) = 1 ↔
            power r (ones n) k (previous i, true) = 1 ∧
            power r (ones n) k (⟨i.val + 1, h1⟩, false) = 1 := by
          cases second <;> simp [advance, h0, h1]
          · simpa [add_comm] using convex_comb_eq_one_iff (sub_pos.mpr hr1) (sub_lt_self 1 hr0)
              (ha0 := ha0) (ha1 := ha1) (hb0 := hb0) (hb1 := hb1)
          · exact convex_comb_eq_one_iff hr0 hr1 ha0 ha1 hb0 hb1
        rw [heq, ih (previous i) true, ih ⟨i.val + 1, h1⟩ false]
        simp only [previous]
        omega
      · cases second <;> simp [advance, h0, h1]
        · have hle := power_ones_le_one hr0.le hr1.le k (previous i, true)
          constructor
          · intro h; exfalso; nlinarith
          · intro h; omega
        · omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10971.main := by
  intro n r hr0 hr1 k
  dsimp only
  have h_ones_norm : ‖ones n‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    simp [ones]
  have h_le_s : ∀ v : Trace n, ‖v‖ ≤ 1 → ‖power r v k‖ ≤ ‖power r (ones n) k‖ := by
    intro v hv
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro x
    have h1 := abs_power_le_power_ones hr0.le hr1.le hv k x
    have h2 : power r (ones n) k x ≤ ‖power r (ones n) k‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (power_ones_nonneg hr0.le hr1.le k x)] using
        norm_le_pi_norm (power r (ones n) k) x
    simpa [Real.norm_eq_abs] using h1.trans h2
  have h_greatest : IsGreatest {a : ℝ | ∃ v : Trace n, ‖v‖ ≤ 1 ∧ a = ‖power r v k‖}
      ‖power r (ones n) k‖ := by
    refine ⟨⟨ones n, h_ones_norm, rfl⟩, ?_⟩
    rintro a ⟨v, hv, rfl⟩
    exact h_le_s v hv
  have h_s_le_one : ‖power r (ones n) k‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (power_ones_nonneg hr0.le hr1.le k x)]
    exact power_ones_le_one hr0.le hr1.le k x
  have h_lt_one_iff : ‖power r (ones n) k‖ < 1 ↔ (n + 3) / 2 ≤ k := by
    have h_norm_lt : ‖power r (ones n) k‖ < 1 ↔ ∀ x, power r (ones n) k x < 1 := by
      rw [Pi.norm_def]
      change ((Finset.univ.sup fun x => ‖power r (ones n) k x‖₊ : NNReal) : ℝ) < (1 : NNReal) ↔ _
      rw [NNReal.coe_lt_coe, Finset.sup_lt_iff zero_lt_one]
      refine forall_congr' fun x => ?_
      simp only [Finset.mem_univ, true_implies]
      rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs,
        abs_of_nonneg (power_ones_nonneg hr0.le hr1.le k x)]
      rfl
    rw [h_norm_lt]
    have h_lt_iff_ne : (∀ x, power r (ones n) k x < 1) ↔ ∀ x, power r (ones n) k x ≠ 1 := by
      refine forall_congr' fun x => ?_
      exact ⟨ne_of_lt, fun hne => lt_of_le_of_ne (power_ones_le_one hr0.le hr1.le k x) hne⟩
    rw [h_lt_iff_ne]
    simp only [Prod.forall, ne_eq, power_ones_eq_one_iff hr0 hr1, forall_const]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have hi : k < n + 2 := by omega
      exact h ⟨k, hi⟩ (by dsimp; omega)
    · intro hk i ⟨h1, h2⟩
      omega
  exact ⟨h_greatest, h_s_le_one, h_lt_one_iff⟩
