import OMAStatements.S_mo_196087
import Mathlib

namespace OMA.Sol196087

lemma inj_aux : ∀ (i i' m m' : ℕ), (2 * m + 1) * 2 ^ i = (2 * m' + 1) * 2 ^ i' → i = i' ∧ m = m' := by
  intro i
  induction i with
  | zero =>
    intro i' m m' h
    rcases i' with _ | k
    · simp at h; omega
    · exfalso
      rw [pow_succ, pow_zero, mul_one] at h
      have h2 : 2 ∣ (2 * m' + 1) * (2 ^ k * 2) := dvd_mul_of_dvd_right (dvd_mul_left 2 _) _
      rw [← h] at h2
      omega
  | succ n ih =>
    intro i' m m' h
    rcases i' with _ | k
    · exfalso
      rw [pow_succ, pow_zero, mul_one] at h
      have h2 : 2 ∣ (2 * m + 1) * (2 ^ n * 2) := dvd_mul_of_dvd_right (dvd_mul_left 2 _) _
      rw [h] at h2
      omega
    · rw [pow_succ, pow_succ] at h
      have := ih k m m' (by nlinarith)
      omega

noncomputable def e : ℕ × ℕ → ℕ := fun p => (2 * p.1 + 1) * 2 ^ p.2 - 1

lemma e_bij : Function.Bijective e := by
  constructor
  · rintro ⟨m, i⟩ ⟨m', i'⟩ h
    simp only [e] at h
    have h1 : 0 < (2 * m + 1) * 2 ^ i := by positivity
    have h2 : 0 < (2 * m' + 1) * 2 ^ i' := by positivity
    have := inj_aux i i' m m' (by omega)
    obtain ⟨a, b⟩ := this
    subst a; subst b; rfl
  · intro n
    obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
    obtain ⟨j, rfl⟩ := hm
    refine ⟨(j, k), ?_⟩
    simp only [e]
    rw [mul_comm, ← hn]; rfl

lemma main_aux : ∀ x : ℝ, |x| < 1 →
      Summable (fun i : ℕ => x ^ (2 ^ i)) ∧
      (∑' i : ℕ, (x ^ 2) ^ (2 ^ i)) = (∑' i : ℕ, x ^ (2 ^ i)) - x ∧
      Summable (fun m : ℕ => ∑' i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i)) ∧
      (∑' m : ℕ, ∑' i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i)) = x / (1 - x) := by
  intro x hx
  have hgeo : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_abs_lt_one hx
  have hs : Summable (fun i : ℕ => x ^ (2 ^ i)) := by
    refine Summable.of_norm_bounded (g := fun i : ℕ => |x| ^ i) (summable_geometric_of_lt_one (abs_nonneg x) hx) ?_
    intro i
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg x) hx.le (Nat.lt_two_pow_self).le
  refine ⟨hs, ?_, ?_⟩
  · have := hs.tsum_eq_zero_add
    simp only [pow_zero, pow_one] at this
    rw [this]
    have : ∀ i : ℕ, (x ^ 2) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) := by
      intro i; rw [← pow_mul, pow_succ, mul_comm]
    simp only [this]
    ring
  · have hg : Summable (fun p : ℕ × ℕ => x ^ ((2 * p.1 + 1) * 2 ^ p.2)) := by
      have h1 : Summable (fun n : ℕ => x ^ (n + 1)) := by
        simpa [pow_succ] using hgeo.mul_right x
      have := h1.comp_injective e_bij.1
      refine this.congr ?_
      intro p
      simp only [Function.comp, e]
      have h2 : 0 < (2 * p.1 + 1) * 2 ^ p.2 := by positivity
      congr 1; omega
    have hterm : ∀ m i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i) = x ^ ((2 * m + 1) * 2 ^ i) := by
      intro m i; rw [← pow_mul]
    simp only [hterm]
    refine ⟨hg.prod, ?_⟩
    have hprod : ∀ m : ℕ, Summable (fun i : ℕ => x ^ ((2 * m + 1) * 2 ^ i)) := fun m => hg.prod_factor m
    rw [← hg.tsum_prod' hprod]
    have h3 := Equiv.tsum_eq (Equiv.ofBijective e e_bij) (fun n : ℕ => x ^ (n + 1))
    have h4 : ∑' p : ℕ × ℕ, x ^ ((2 * p.1 + 1) * 2 ^ p.2) = ∑' n : ℕ, x ^ (n + 1) := by
      rw [← h3]
      congr 1; ext p
      simp only [Equiv.ofBijective_apply, e]
      have h2 : 0 < (2 * p.1 + 1) * 2 ^ p.2 := by positivity
      congr 1; omega
    rw [h4]
    have h5 : ∑' n : ℕ, x ^ (n + 1) = x * ∑' n : ℕ, x ^ n := by
      rw [← tsum_mul_left]; congr 1; ext n; ring
    rw [h5, tsum_geometric_of_abs_lt_one hx]
    have : 1 - x ≠ 0 := by
      have := (abs_lt.mp hx).2; linarith
    field_simp

end OMA.Sol196087

theorem OMA.solution : type_of% @OMA.S_mo_196087.main := OMA.Sol196087.main_aux
