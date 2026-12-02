import OMAStatements.S_arxiv_2611_14502
import Mathlib

namespace H14502

open PowerSeries OMA.S_arxiv_2611_14502

lemma modp {p a b : ℕ} (hp : 0 < p) (ha : a < p) : (a + p * b) % p = a ∧ (a + p * b) / p = b := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, zero_add]

lemma ne0 {p : ℕ} [Fact p.Prime] {a : ℕ} (h0 : 0 < a) (ha : a < p) : ((a : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

lemma lucasZ {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    ((n.choose k : ℕ) : ZMod p) = ((n % p).choose (k % p) : ℕ) * ((n / p).choose (k / p) : ℕ) := by
  have := (ZMod.natCast_eq_natCast_iff (n.choose k) ((n % p).choose (k % p) * (n / p).choose (k / p)) p).2
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p))
  rw [this]; push_cast; ring

lemma uv {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    ∀ k, k < p → ((k.centralBinom : ℕ) : ZMod p) * (-(4 : ZMod p)⁻¹) ^ k =
      ((((p - 1) / 2).choose k : ℕ) : ZMod p) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two (by omega))
  have h4 : (4 : ZMod p) ≠ 0 := by exact_mod_cast ne0 (p := p) (a := 4) (by norm_num) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast ne0 (p := p) (a := 2) (by norm_num) (by omega)
  have hr : (2 : ZMod p) * (((p - 1) / 2 : ℕ) : ZMod p) = -1 := by
    have : 2 * ((p - 1) / 2) + 1 = p := by omega
    have h' : ((2 * ((p - 1) / 2) + 1 : ℕ) : ZMod p) = 0 := by rw [this]; exact ZMod.natCast_self p
    push_cast at h'
    linear_combination h'
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have hk1 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := ne0 (by omega) hk
    apply mul_left_cancel₀ (mul_ne_zero h2 hk1)
    have e1 := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    have e2 := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq ((p - 1) / 2) k)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at e1 e2
    have lhs : 2 * ((k + 1 : ℕ) : ZMod p) * (((k + 1).centralBinom : ℕ) * (-(4 : ZMod p)⁻¹) ^ (k + 1))
        = -(2 * k + 1) * ((k.centralBinom : ℕ) * (-(4 : ZMod p)⁻¹) ^ k) := by
      push_cast
      have h44 : (4 : ZMod p) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
      rw [pow_succ]
      linear_combination (2 * (-(4 : ZMod p)⁻¹) * (-(4 : ZMod p)⁻¹) ^ k) * e1
        + (-(2 * k + 1) * (k.centralBinom : ZMod p) * (-(4 : ZMod p)⁻¹) ^ k) * h44
    rw [lhs, ih]
    push_cast
    rcases le_or_gt k ((p - 1) / 2) with hkr | hkr
    · rw [Nat.cast_sub hkr] at e2
      linear_combination -(2 * e2 + (((p - 1) / 2).choose k : ZMod p) * hr)
    · rw [Nat.choose_eq_zero_of_lt hkr, Nat.choose_eq_zero_of_lt (by omega)]
      simp

lemma qsq {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (k : ℕ) :
    ((-(4 : ZMod p)⁻¹) ^ k) ^ 2 = ((16 : ZMod p) ^ k)⁻¹ := by
  rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]
  congr 1
  rw [neg_sq, inv_pow]
  norm_num

lemma a_small {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (k : ℕ) (hk : k < p) :
    coeffF p k = ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 := by
  rw [← uv h5 k hk, mul_pow, qsq h5]
  rfl

lemma c_zero {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (k : ℕ) (hk : k < p) (hk2 : p ≤ 2 * k) :
    ((k.centralBinom : ℕ) : ZMod p) = 0 := by
  have h := uv h5 k hk
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero] at h
  have h4 : (4 : ZMod p) ≠ 0 := by exact_mod_cast ne0 (p := p) (a := 4) (by norm_num) (by omega)
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff'.1 h).1 (by simpa using h4)

lemma c_mul {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (m k : ℕ) (hk : k < p) :
    (((p * m + k).centralBinom : ℕ) : ZMod p) = (k.centralBinom : ℕ) * (m.centralBinom : ℕ) := by
  have hp0 : 0 < p := by omega
  rw [Nat.centralBinom, lucasZ]
  have e1 := modp (b := m) hp0 hk
  rw [show p * m + k = k + p * m by ring, e1.1, e1.2]
  rcases lt_or_ge (2 * k) p with h2 | h2
  · have e2 := modp (b := 2 * m) hp0 h2
    rw [show 2 * (k + p * m) = 2 * k + p * (2 * m) by ring, e2.1, e2.2]
    rfl
  · have e2 := modp (b := 2 * m + 1) hp0 (a := 2 * k - p) (by omega)
    rw [show 2 * (k + p * m) = (2 * k - p) + p * (2 * m + 1) by
      zify [h2]; ring, e2.1, e2.2, Nat.choose_eq_zero_of_lt (by omega), c_zero h5 k hk h2]
    simp

lemma a_mul {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (m k : ℕ) (hk : k < p) :
    coeffF p (p * m + k) = coeffF p k * coeffF p m := by
  unfold coeffF
  rw [c_mul h5 m k hk, pow_add, pow_mul, ZMod.pow_card]
  ring

lemma Hcoeff {p : ℕ} (i : ℕ) : (H p).coeff i = ((((p - 1) / 2).choose i : ℕ) : ZMod p) ^ 2 := by
  simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem X : ∀ p : ℕ, p.Prime → 5 ≤ p → F p = (H p : PowerSeries (ZMod p)) * Fpow p := by
  intro p hp h5
  have := Fact.mk hp
  have hp0 : 0 < p := by omega
  ext n
  rw [PowerSeries.coeff_mul]
  simp only [F, Fpow, PowerSeries.coeff_mk, Polynomial.coeff_coe, Hcoeff]
  have hn : n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
  rw [Finset.sum_eq_single (n % p, p * (n / p))]
  · simp only [Nat.dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hp0]
    rw [← a_small h5 _ (Nat.mod_lt _ hp0), ← a_mul h5 _ _ (Nat.mod_lt _ hp0)]
    congr 1; omega
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only at hij ⊢
    split_ifs with hd
    · obtain ⟨t, rfl⟩ := hd
      rcases lt_or_ge i p with hi | hi
      · exfalso
        have e := modp (b := t) hp0 hi
        rw [hij] at e
        apply hne
        rw [e.1, e.2]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · simp
  · intro h
    exfalso; apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega

end H14502

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14502.main := H14502.X
