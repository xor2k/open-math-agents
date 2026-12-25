import OMAStatements.S_mo_238511
import Mathlib

open OMA.S_mo_238511

theorem OMA.solution : type_of% @OMA.S_mo_238511.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Covering genus formula 2 g̃ - 2 = n^{2g} (2g - 2)
    intro g n hg hn
    unfold coverGenus
    have hpow_ge1 : 1 ≤ n ^ (2 * g) := Nat.one_le_pow _ _ (by omega)
    have h1 : 2 * (1 + n ^ (2 * g) * (g - 1)) - 2 = n ^ (2 * g) * (2 * g - 2) := by
      have h2g : 2 * (g - 1) = 2 * g - 2 := by omega
      calc 2 * (1 + n ^ (2 * g) * (g - 1)) - 2 = 2 * (n ^ (2 * g) * (g - 1)) := by omega
        _ = n ^ (2 * g) * (2 * (g - 1)) := by ring
        _ = n ^ (2 * g) * (2 * g - 2) := by rw [h2g]
    have h2 : g ≤ 1 + n ^ (2 * g) * (g - 1) := by
      have : 1 * (g - 1) ≤ n ^ (2 * g) * (g - 1) := Nat.mul_le_mul_right _ hpow_ge1
      omega
    have h3 : 2 ≤ n → g < 1 + n ^ (2 * g) * (g - 1) := fun hn2 => by
      have hgt1 : 1 < n ^ (2 * g) := Nat.one_lt_pow (by omega) (by omega)
      have : 2 * (g - 1) ≤ n ^ (2 * g) * (g - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    exact ⟨h1, h2, h3⟩
  · -- (2) Kodaira fibration Euler characteristic lower bound
    intro b g hb hg
    have h1 : 2 ≤ 2 * b - 2 := by omega
    have h2 : 4 ≤ 2 * g - 2 := by omega
    exact le_trans (by norm_num : 8 ≤ 2 * 4) (Nat.mul_le_mul h1 h2)
  · -- (3) Poincaré upper half-plane Gaussian curvature K = -1
    intro y hy
    have hd1 : ∀ s : ℝ, 0 < s →
        deriv (fun t : ℝ => Real.log (t ^ (-2 : ℤ))) s = -2 / s := fun s hs => by
      have hfn : (fun t : ℝ => Real.log (t ^ (-2 : ℤ))) =ᶠ[nhds s]
          fun t : ℝ => -2 * Real.log t := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
        rw [Real.log_zpow]; norm_num
      rw [hfn.deriv_eq]
      have h := (Real.hasDerivAt_log hs.ne').const_mul (-2 : ℝ)
      rw [h.deriv]; ring
    have hfd1 : deriv (fun t : ℝ => Real.log (t ^ (-2 : ℤ))) =ᶠ[nhds y]
        fun s : ℝ => -2 / s := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with s hs
      exact hd1 s hs
    have hd2 : deriv (deriv (fun t : ℝ => Real.log (t ^ (-2 : ℤ)))) y = 2 / y ^ 2 := by
      rw [hfd1.deriv_eq]
      have h := (hasDerivAt_const y (-2 : ℝ)).fun_div (hasDerivAt_id' y) hy.ne'
      rw [h.deriv]; ring
    rw [hd2]; field_simp [hy.ne']
  · -- (4) Positive linear combination of negative bisectional curvatures
    intro m w H hw hH hm
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (hw i) (hH i)) hne
  · -- (5) Gauss-equation submanifold decrease
    intro Hamb r II hH
    have hnn : 0 ≤ ∑ i : Fin r, (II i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  · -- (6) Product holomorphic sectional curvature bound
    intro K1 K2 a b hK1 hK2 ha hb hab
    have hden : 0 < (a + b) ^ 2 := sq_pos_of_pos hab
    have hnum_neg : a ^ 2 * K1 + b ^ 2 * K2 < 0 := by
      by_cases ha0 : a = 0
      · have hb0 : 0 < b := by linarith
        nlinarith [sq_pos_of_pos hb0]
      · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [sq_pos_of_pos ha', sq_nonneg b]
    have hle : (a ^ 2 * K1 + b ^ 2 * K2) / (a + b) ^ 2 ≤ (1 / 2 : ℝ) * max K1 K2 := by
      rw [div_le_iff₀ hden]
      have hm1 : K1 ≤ max K1 K2 := le_max_left _ _
      have hm2 : K2 ≤ max K1 K2 := le_max_right _ _
      have hmax_neg : max K1 K2 < 0 := max_lt hK1 hK2
      have h1 : a ^ 2 * K1 + b ^ 2 * K2 ≤ (a ^ 2 + b ^ 2) * max K1 K2 := by
        nlinarith [sq_nonneg a, sq_nonneg b]
      have h2 : (a ^ 2 + b ^ 2) * max K1 K2 ≤ (1 / 2 : ℝ) * max K1 K2 * (a + b) ^ 2 := by
        have hcs : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
        nlinarith
      exact h1.trans h2
    exact ⟨div_neg_of_neg_of_pos hnum_neg hden, hle⟩
