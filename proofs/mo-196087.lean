import OMAStatements.S_mo_196087
import Mathlib

namespace OMA.H196087

lemma hasSum_F (y : ℝ) (hy : |y| < 1) : Summable (fun i : ℕ => y ^ (2 ^ i)) := by
  refine Summable.of_norm_bounded (g := fun i : ℕ => |y| ^ i)
    (summable_geometric_of_lt_one (abs_nonneg y) hy) ?_
  intro i
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg y) hy.le (Nat.lt_two_pow_self).le

def e (p : ℕ × ℕ) : ℕ := (2 * p.1 + 1) * 2 ^ p.2 - 1

lemma val_two (m i : ℕ) : padicValNat 2 ((2 * m + 1) * 2 ^ i) = i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by omega) (by positivity), padicValNat.prime_pow]
  have : padicValNat 2 (2 * m + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  omega

lemma e_bij : Function.Bijective e := by
  constructor
  · rintro ⟨m, i⟩ ⟨m', j⟩ h
    have h1 : 0 < (2 * m + 1) * 2 ^ i := by positivity
    have h2 : 0 < (2 * m' + 1) * 2 ^ j := by positivity
    have h3 : (2 * m + 1) * 2 ^ i = (2 * m' + 1) * 2 ^ j := by
      have h4 := h
      simp only [e] at h4
      omega
    have hij : i = j := by
      rw [← val_two m i, ← val_two m' j, h3]
    subst hij
    have : 2 * m + 1 = 2 * m' + 1 := Nat.eq_of_mul_eq_mul_right (by positivity) h3
    have hm : m = m' := by omega
    subst hm
    rfl
  · intro n
    obtain ⟨k, o, ho, hn⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
    obtain ⟨m, rfl⟩ := ho
    refine ⟨(m, k), ?_⟩
    unfold e
    simp only
    rw [mul_comm] at hn
    omega

end OMA.H196087

theorem OMA.solution : type_of% @OMA.S_mo_196087.main := by
  intro x hx
  have hsum := OMA.H196087.hasSum_F x hx
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  refine ⟨hsum, ?_, ?_⟩
  · have := (OMA.H196087.hasSum_F x hx).tsum_eq_zero_add
    rw [this]
    simp only [pow_zero, pow_one, add_sub_cancel_left]
    refine tsum_congr fun i => ?_
    rw [← pow_mul, pow_succ, mul_comm]
  · have hh : HasSum (fun n : ℕ => x ^ (n + 1)) (x / (1 - x)) := by
      have := (hasSum_geometric_of_abs_lt_one hx).mul_left x
      rw [← div_eq_mul_inv] at this
      have e1 : (fun n : ℕ => x ^ (n + 1)) = fun n => x * x ^ n :=
        funext fun n => by ring
      rw [e1]
      exact this
    have hg : HasSum (fun p : ℕ × ℕ => ((x ^ (2 * p.1 + 1)) ^ (2 ^ p.2))) (x / (1 - x)) := by
      have h2 := (Equiv.ofBijective _ OMA.H196087.e_bij).hasSum_iff.2 hh
      convert h2 using 1
      ext ⟨m, i⟩
      simp only [Function.comp, Equiv.ofBijective_apply, OMA.H196087.e]
      rw [← pow_mul, Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))]
    have hb : ∀ m : ℕ, HasSum (fun i : ℕ => (x ^ (2 * m + 1)) ^ (2 ^ i))
        (∑' i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i)) := fun m =>
      (OMA.H196087.hasSum_F _ (by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by omega))).hasSum
    have := hg.prod_fiberwise hb
    exact ⟨this.summable, this.tsum_eq⟩
