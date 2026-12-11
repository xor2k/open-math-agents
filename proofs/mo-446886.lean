import OMAStatements.S_mo_446886

namespace OMA.S_mo_446886.Helper
open PowerSeries OMA.S_mo_446886

lemma K_lt {r : ℝ} {m k : ℕ} (h : m < k) : K r m k = 0 := by
  unfold K; rw [Nat.choose_eq_zero_of_lt h]; simp

lemma K_self (r : ℝ) (k : ℕ) : K r k k = 1 := by
  unfold K
  have : (Nat.centralBinom k : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  simp [this]

lemma K_succ (r : ℝ) {m k : ℕ} (h : k ≤ m) :
    K r (m+1) k * ((m:ℝ)+1-k) = K r m k * (4*r*((m:ℝ)+1/2)) := by
  unfold K
  have h1 : ((m:ℝ)+1) * (Nat.centralBinom (m+1) : ℝ) = 2*(2*m+1) * Nat.centralBinom m := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have h2 : ((m.choose k : ℕ) : ℝ) * ((m:ℝ)+1) = ((m+1).choose k : ℝ) * ((m:ℝ)+1-k) := by
    have := Nat.choose_mul_succ_eq m k
    have h3 : ((m + 1 - k : ℕ) : ℝ) = (m:ℝ)+1-k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h3]; exact_mod_cast this
  have h4 : m + 1 - k = (m - k) + 1 := by omega
  have hc : (Nat.centralBinom k : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  have hm : (m:ℝ) + 1 ≠ 0 := by positivity
  have h5 : (Nat.centralBinom (m+1) : ℝ) = 2*(2*m+1) * Nat.centralBinom m / ((m:ℝ)+1) := by
    rw [eq_div_iff hm, ← h1]; ring
  rw [h4, pow_succ, h5]
  calc _ = 2*(2*(m:ℝ)+1) * Nat.centralBinom m / ((m:ℝ)+1) * (r^(m-k)*r) * (((m+1).choose k : ℝ) * ((m:ℝ)+1-k)) / Nat.centralBinom k := by ring
    _ = _ := by rw [← h2]; field_simp; ring

lemma K_closed (r : ℝ) {m k : ℕ} (h : k ≤ m) :
    K r m k = negPowCoeff ((k:ℝ) + 1/2) (4*r) (m-k) := by
  induction m, h using Nat.le_induction with
  | base => rw [K_self, Nat.sub_self]; rfl
  | succ m hkm ih =>
    have h4 : m + 1 - k = (m - k) + 1 := by omega
    rw [h4, negPowCoeff, ← ih]
    have hk : (k:ℝ) ≤ m := by exact_mod_cast hkm
    have hne : (m:ℝ)-k+1 ≠ 0 := by linarith
    have := K_succ r hkm
    rw [Nat.cast_sub hkm, div_mul_eq_mul_div, eq_div_iff hne]
    linear_combination this

lemma K_rec (r : ℝ) (m k : ℕ) :
    ((m:ℝ)+1-k) * K r (m+1) k = 4*r*((m:ℝ)+1/2) * K r m k := by
  rcases Nat.lt_or_ge m k with h | h
  · rw [K_lt h]
    rcases Nat.lt_or_ge (m+1) k with h' | h'
    · rw [K_lt h']; ring
    · have : k = m+1 := by omega
      subst this; push_cast; ring
  · linear_combination K_succ r h

lemma coeff_X_deriv (F : PowerSeries ℝ) (m : ℕ) :
    coeff m (X * derivative ℝ F) = m * coeff m F := by
  rcases m with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

end OMA.S_mo_446886.Helper

open PowerSeries OMA.S_mo_446886 OMA.S_mo_446886.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_446886.main := by
  intro p hp r A B s
  dsimp only
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  set a := A / p with ha
  have hA : A = a * p := by rw [ha]; field_simp
  set F := T p r s with hF
  have e : (1 - C (4*r) * X) * (C a * X * derivative ℝ F + C B * F) - C (2*r*(a-2*B)) * X * F
      = (C a * (X * derivative ℝ F) + C B * F) - C (4*r) * (X * (C a * (X * derivative ℝ F) + C B * F))
        - C (2*r*(a-2*B)) * (X * F) := by ring
  rw [e]
  ext m
  rcases m with _ | m
  · simp [F, T, K_self, negPowCoeff, coeff_mk]
  · simp only [map_sub, map_add, coeff_C_mul]
    simp only [coeff_X_deriv, coeff_succ_X_mul, coeff_derivative, map_add, coeff_C_mul]
    have hS0 : coeff m F = ∑ n ∈ Finset.range (m+1+1), K r m (p*n) * s n := by
      rw [hF, T, coeff_mk, Finset.sum_range_succ _ (m+1), K_lt (by nlinarith)]; simp
    rw [hS0, hF, T, coeff_mk, coeff_mk]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have hr := K_rec r m (p*n)
    push_cast at hr
    split_ifs with h
    · rw [← K_closed r h, hA]
      linear_combination (a * s n) * hr
    · rw [K_lt (by omega), K_lt (by omega)]; ring
