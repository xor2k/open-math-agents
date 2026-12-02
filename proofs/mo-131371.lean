import OMAStatements.S_mo_131371
import Mathlib

namespace OMA.P_mo_131371

open OMA.S_mo_131371 (a)

private noncomputable def orbit : ℕ → ℝ
  | 0 => 1
  | 1 => Real.sqrt 2
  | n + 2 => ((if Even (n + 1) then orbit (n + 1) ^ a else orbit (n + 1) ^ (1 : ℝ)) + 1) /
      orbit n

private lemma orbit_step (n : ℕ) :
    orbit (n + 2) =
      ((if Even (n + 1) then orbit (n + 1) ^ a else orbit (n + 1) ^ (1 : ℝ)) + 1) /
        orbit n := by
  rw [orbit]

private lemma orbit_pos (n : ℕ) : 0 < orbit n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    change (0 : ℝ) < 1
    norm_num
  | one =>
    change 0 < Real.sqrt 2
    positivity
  | more n hn hn' =>
    rw [orbit_step]
    split <;> positivity

private lemma orbit_rec (i : ℕ) (hi : 1 ≤ i) :
    orbit (i - 1) * orbit (i + 1) =
      (if Even i then orbit i ^ a else orbit i ^ (1 : ℝ)) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, orbit_step]
  rw [mul_comm, div_mul_cancel₀ _ (orbit_pos n).ne']

/-- A return to the initial pair implies reflection about the midpoint of the orbit. -/
private lemma midpoint_eq (h14 : orbit 14 = orbit 0) (h15 : orbit 15 = orbit 1) :
    orbit 8 = orbit 6 := by
  have h13 : orbit 13 = orbit 1 := by
    have h := orbit_rec 14 (by decide)
    change orbit 13 * orbit 15 =
      (if Even (14 : ℕ) then orbit 14 ^ a else orbit 14 ^ (1 : ℝ)) + 1 at h
    rw [if_pos (by decide), h14, h15, show orbit 0 = 1 by rfl, Real.one_rpow] at h
    apply mul_right_cancel₀ (orbit_pos 1).ne'
    rw [h]
    change 1 + 1 = Real.sqrt 2 * Real.sqrt 2
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num
  have reflect : ∀ n : ℕ, n ≤ 6 →
      orbit (14 - n) = orbit n ∧ orbit (13 - n) = orbit (n + 1) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨h14, h13⟩
    | succ n ih =>
      intro hn
      obtain ⟨hleft, hmiddle⟩ := ih (by omega)
      have hparity : Even (13 - n) ↔ Even (n + 1) := by
        simp only [Nat.even_iff]
        omega
      have hb := orbit_rec (13 - n) (by omega)
      simp only [show 13 - n - 1 = 12 - n by omega, show 13 - n + 1 = 14 - n by omega,
        hleft, hmiddle, hparity] at hb
      have hf := orbit_rec (n + 1) (by omega)
      rw [Nat.add_sub_cancel] at hf
      rw [← hf, mul_comm (orbit n)] at hb
      have hright := mul_right_cancel₀ (orbit_pos n).ne' hb
      rw [show 14 - (n + 1) = 13 - n by omega, show 13 - (n + 1) = 12 - n by omega]
      exact ⟨hmiddle, hright⟩
  exact (reflect 6 (by decide)).1

private lemma a_bounds : 233 / 89 ≤ a ∧ a ≤ 144 / 55 := by
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlo : (199 / 89 : ℝ) ≤ Real.sqrt 5 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have hhi : Real.sqrt 5 ≤ (123 / 55 : ℝ) := by
    apply (Real.sqrt_le_iff).2
    norm_num
  rw [a, Real.cos_pi_div_five]
  constructor <;> nlinarith only [hs, hlo, hhi]

private lemma rpow_div_pow {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) (hn : n ≠ 0) :
    (x ^ ((m : ℝ) / n)) ^ n = x ^ m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, div_mul_cancel₀ _ hn', Real.rpow_natCast]

/-- On bases at least one, rational bounds on the exponent reduce to integer power comparisons. -/
private lemma rpow_bounds {x l u lo hi : ℝ}
    (hl : 1 ≤ l) (hx : l ≤ x ∧ x ≤ u) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hp : lo ^ (89 : ℕ) ≤ l ^ (233 : ℕ)) (hq : u ^ (144 : ℕ) ≤ hi ^ (55 : ℕ)) :
    lo ≤ x ^ a ∧ x ^ a ≤ hi := by
  have hl' : 0 ≤ l := by linarith
  have hnonneg : 0 ≤ a := by linarith [a_bounds.1]
  have hu : 1 ≤ u := hl.trans (hx.1.trans hx.2)
  have hu' : 0 ≤ u := by linarith
  constructor
  · calc
      lo ≤ l ^ ((233 : ℝ) / 89) := by
        apply (pow_le_pow_iff_left₀ hlo (Real.rpow_nonneg hl' _) (by decide : 89 ≠ 0)).mp
        have hpow := rpow_div_pow hl' 233 89 (by decide)
        simp only [Nat.cast_ofNat] at hpow
        exact hp.trans hpow.ge
      _ ≤ l ^ a := Real.rpow_le_rpow_of_exponent_le hl a_bounds.1
      _ ≤ x ^ a := Real.rpow_le_rpow hl' hx.1 hnonneg
  · calc
      x ^ a ≤ u ^ a := Real.rpow_le_rpow (hl'.trans hx.1) hx.2 hnonneg
      _ ≤ u ^ ((144 : ℝ) / 55) := Real.rpow_le_rpow_of_exponent_le hu a_bounds.2
      _ ≤ hi := by
        apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hu' _) hhi (by decide : 55 ≠ 0)).mp
        have hpow := rpow_div_pow hu' 144 55 (by decide)
        simp only [Nat.cast_ofNat] at hpow
        exact hpow.le.trans hq

private lemma div_bounds {s t l u lo hi : ℝ}
    (hs : l ≤ s ∧ s ≤ u) (ht : lo ≤ t ∧ t ≤ hi) (hl : 0 ≤ l) (hlo : 0 < lo) :
    (l + 1) / hi ≤ (s + 1) / t ∧ (s + 1) / t ≤ (u + 1) / lo := by
  exact ⟨div_le_div₀ (by linarith [hs.1]) (add_le_add hs.1 le_rfl) (hlo.trans_le ht.1) ht.2,
    div_le_div₀ (by linarith [hs.1, hs.2]) (add_le_add hs.2 le_rfl) hlo ht.1⟩

private lemma widen {x l u l' u' : ℝ} (h : l ≤ x ∧ x ≤ u) (hl : l' ≤ l) (hu : u ≤ u') :
    l' ≤ x ∧ x ≤ u' :=
  ⟨hl.trans h.1, h.2.trans hu⟩

/-- Rational enclosures for the first seven steps give a strict inequality at the midpoint. -/
private lemma midpoint_ineq : orbit 7 + 1 < orbit 6 ^ (2 : ℕ) := by
  have h1 : 1.4142 ≤ orbit 1 ∧ orbit 1 ≤ 1.4143 := by
    change 1.4142 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.4143
    constructor
    · exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    · exact (Real.sqrt_le_iff).2 (by norm_num)
  have h2 : 2.4142 ≤ orbit 2 ∧ orbit 2 ≤ 2.4143 := by
    rw [orbit_step 0, if_neg (by decide), Real.rpow_one, show orbit 0 = 1 by rfl, div_one]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h3 : 7.8117 ≤ orbit 3 ∧ orbit 3 ≤ 7.8145 := by
    rw [orbit_step 1, if_pos (by decide)]
    have hp : 10.0482 ≤ orbit 2 ^ a ∧ orbit 2 ^ a ≤ 10.0512 :=
      rpow_bounds (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num1) (by norm_num1)
    exact widen (div_bounds hp h1 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h4 : 3.6497 ≤ orbit 4 ∧ orbit 4 ≤ 3.6512 := by
    rw [orbit_step 2, if_neg (by decide), Real.rpow_one]
    exact widen (div_bounds h3 h2 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h5 : 3.9217 ≤ orbit 5 ∧ orbit 5 ≤ 3.9283 := by
    rw [orbit_step 3, if_pos (by decide)]
    have hp : 29.6467 ≤ orbit 4 ^ a ∧ orbit 4 ^ a ≤ 29.6865 :=
      rpow_bounds (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num1) (by norm_num1)
    exact widen (div_bounds hp h3 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h6 : 1.3479 ≤ orbit 6 ∧ orbit 6 ≤ 1.3504 := by
    rw [orbit_step 4, if_neg (by decide), Real.rpow_one]
    exact widen (div_bounds h5 h4 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have h7 : 0.8107 ≤ orbit 7 ∧ orbit 7 ≤ 0.8150 := by
    rw [orbit_step 5, if_pos (by decide)]
    have hp : 2.1849 ≤ orbit 6 ^ a ∧ orbit 6 ^ a ≤ 2.1958 :=
      rpow_bounds (by norm_num) h6 (by norm_num) (by norm_num) (by norm_num1) (by norm_num1)
    exact widen (div_bounds hp h5 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  calc
    orbit 7 + 1 ≤ 0.8150 + 1 := add_le_add h7.2 le_rfl
    _ < (1.3479 : ℝ) ^ (2 : ℕ) := by norm_num
    _ ≤ orbit 6 ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) h6.1 2

end OMA.P_mo_131371

open OMA.P_mo_131371 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131371.main) := by
  intro h
  have hp := h orbit orbit_pos orbit_rec
  have he := midpoint_eq (hp 0) (hp 1)
  have hm := orbit_rec 7 (by decide)
  change orbit 6 * orbit 8 =
    (if Even (7 : ℕ) then orbit 7 ^ OMA.S_mo_131371.a else orbit 7 ^ (1 : ℝ)) + 1 at hm
  rw [if_neg (by decide), Real.rpow_one, he, ← sq] at hm
  exact (ne_of_lt midpoint_ineq) hm.symm
