import OMAStatements.S_mo_348835
import Mathlib.Analysis.ODE.Gronwall

open OMA.S_mo_348835

namespace OMA.Helper348835

theorem sq_deriv {M : ℕ} (c : Fin M → ℝ) (w w' : Fin M → ℝ → ℝ) (t : ℝ)
    (hd : ∀ k, HasDerivAt (w k) (w' k t) t) :
    HasDerivAt (fun τ => ∑ k : Fin M, c k * (w k τ) ^ 2)
      (∑ k : Fin M, c k * (2 * w k t * w' k t)) t := by
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      HasDerivAt (fun τ => c k * (w k τ) ^ 2) (c k * (2 * w k t * w' k t)) t := by
    intro k _
    have h := ((hd k).mul (hd k)).const_mul (c k)
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => by simp [sq])
  exact HasDerivAt.fun_sum hk

theorem sq_deriv1 {M : ℕ} (w w' : Fin M → ℝ → ℝ) (t : ℝ)
    (hd : ∀ k, HasDerivAt (w k) (w' k t) t) :
    HasDerivAt (fun τ => l2NormSq (fun k => w k τ))
      (∑ k : Fin M, 2 * w k t * w' k t) t := by
  have := sq_deriv (fun _ => 1) w w' t hd
  simp only [one_mul] at this
  exact this

end OMA.Helper348835

open OMA.Helper348835

theorem OMA.solution : type_of% @OMA.S_mo_348835.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F F' L hL hd hb
    have lip : ∀ x y : ℝ, |F x - F y| ≤ L * |x - y| := by
      intro x y
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F') (C := L)
        (s := Set.univ) (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => by
          simpa [Real.norm_eq_abs] using hb z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
      simpa [Real.norm_eq_abs] using this
    refine ⟨lip, fun x => ?_⟩
    have h1 := lip x 0
    simp only [sub_zero] at h1
    have h2 : |F x| ≤ |F 0| + L * |x| := by
      have := abs_sub_abs_le_abs_sub (F x) (F 0); linarith
    have h3 : (F x)^2 ≤ (|F 0| + L * |x|)^2 := by
      rw [← sq_abs (F x)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg (|F 0| - L * |x|), sq_abs (F 0), sq_abs x, abs_nonneg x, abs_nonneg (F 0)]
  · intro M lam u u' F C₀ C₁ hlam hC₀ hC₁ hd hE hF
    have hder : ∀ t, HasDerivAt (fun τ => l2NormSq (fun k => u k τ))
          (∑ k : Fin M, 2 * u k t * u' k t) t := fun t => sq_deriv1 u u' t (fun k => hd k t)
    have hineq : ∀ t, 0 ≤ t → (∑ k : Fin M, 2 * u k t * u' k t) + 2 * h1NormSq lam (fun k => u k t) ≤
          C₀ + (1 + C₁) * l2NormSq (fun k => u k t) := by
      intro t ht
      have key : ∑ k, (2 * u k t * u' k t + 2 * (lam k * u k t ^ 2)) ≤ ∑ k, (u k t ^ 2 + F k t ^ 2) :=
        Finset.sum_le_sum fun k _ => by
          rw [← hE k t]; nlinarith [sq_nonneg (u k t - (u' k t + lam k * u k t))]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at key
      have := hF t ht
      unfold l2NormSq at this ⊢; unfold h1NormSq
      nlinarith
    refine ⟨fun t ht => ⟨hder t, hineq t ht⟩, fun t ht => ?_⟩
    have hK : (1 + C₁) ≠ 0 := by positivity
    have := le_gronwallBound_of_liminf_deriv_right_le (f := fun τ => l2NormSq (fun k => u k τ))
      (f' := fun t => ∑ k : Fin M, 2 * u k t * u' k t) (δ := l2NormSq (fun k => u k 0))
      (K := 1 + C₁) (ε := C₀) (a := 0) (b := t + 1)
      (fun x _ => (hder x).continuousAt.continuousWithinAt)
      (fun x _ r hr => (hder x).hasDerivWithinAt.liminf_right_slope_le hr) le_rfl
      (fun x hx => by
        have h1 := hineq x hx.1
        have h2 : 0 ≤ h1NormSq lam (fun k => u k x) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (hlam k).le (sq_nonneg _)
        linarith) t ⟨ht, by linarith⟩
    rw [gronwallBound_of_K_ne_0 hK] at this
    simp only [sub_zero] at this
    linarith
  · intro M lam u u' F hlam hd hu' hFc hE t ht
    have huc : ∀ k, Continuous (u k) := fun k =>
      continuous_iff_continuousAt.2 fun t => (hd k t).continuousAt
    have hAc : Continuous (fun τ => l2NormSq (fun k => u' k τ)) := by
      unfold l2NormSq; fun_prop
    have hBc : Continuous (fun τ => l2NormSq (fun k => F k τ)) := by
      unfold l2NormSq; fun_prop
    have hHc : Continuous (fun τ => h2NormSq lam (fun k => u k τ)) := by
      unfold h2NormSq; fun_prop
    have hHd : ∀ τ, HasDerivAt (fun τ => h1NormSq lam (fun k => u k τ))
        (∑ k : Fin M, lam k * (2 * u k τ * u' k τ)) τ := fun τ =>
      sq_deriv lam u u' τ (fun k => hd k τ)
    have hDc : Continuous (fun τ => ∑ k : Fin M, lam k * (2 * u k τ * u' k τ)) := by fun_prop
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun x _ => hHd x) (hDc.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    have hAi := hAc.intervalIntegrable (μ := MeasureTheory.volume) 0 t
    have hBi := hBc.intervalIntegrable (μ := MeasureTheory.volume) 0 t
    have hDi := hDc.intervalIntegrable (μ := MeasureTheory.volume) 0 t
    have hHi := hHc.intervalIntegrable (μ := MeasureTheory.volume) 0 t
    constructor
    · have hmono : ∫ τ in (0:ℝ)..t, (l2NormSq (fun k => u' k τ) +
          ∑ k : Fin M, lam k * (2 * u k τ * u' k τ)) ≤
          ∫ τ in (0:ℝ)..t, l2NormSq (fun k => F k τ) :=
        intervalIntegral.integral_mono_on ht (hAi.add hDi) hBi (fun τ _ => by
          unfold l2NormSq
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro k _
          beta_reduce
          rw [← hE k τ]
          nlinarith [sq_nonneg (lam k * u k τ)])
      rw [intervalIntegral.integral_add hAi hDi] at hmono
      linarith
    · have hmono : ∫ τ in (0:ℝ)..t, h2NormSq lam (fun k => u k τ) ≤
          ∫ τ in (0:ℝ)..t, (2 * l2NormSq (fun k => F k τ) + 2 * l2NormSq (fun k => u' k τ)) :=
        intervalIntegral.integral_mono_on ht hHi ((hBi.const_mul 2).add (hAi.const_mul 2))
        (fun τ _ => by
          unfold l2NormSq h2NormSq
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro k _
          beta_reduce
          rw [← hE k τ]
          nlinarith [sq_nonneg (2 * u' k τ + lam k * u k τ)])
      rw [intervalIntegral.integral_add (hBi.const_mul 2) (hAi.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      exact hmono
  · intro M lam u u' Fu v v' Fv L hlam hL hdu hdv hEu hEv hF
    have hder : ∀ t, HasDerivAt (fun τ => l2NormSq (fun k => u k τ - v k τ))
          (∑ k : Fin M, 2 * (u k t - v k t) * (u' k t - v' k t)) t := fun t =>
      sq_deriv1 (fun k τ => u k τ - v k τ) (fun k τ => u' k τ - v' k τ) t
        (fun k => (hdu k t).sub (hdv k t))
    have hineq : ∀ t, 0 ≤ t → (∑ k : Fin M, 2 * (u k t - v k t) * (u' k t - v' k t)) ≤
        2 * L * l2NormSq (fun k => u k t - v k t) + 0 := by
      intro t ht
      have h1 : (∑ k : Fin M, 2 * (u k t - v k t) * (u' k t - v' k t)) ≤
          ∑ k : Fin M, 2 * (u k t - v k t) * (Fu k t - Fv k t) :=
        Finset.sum_le_sum fun k _ => by
          have := hEu k t; have := hEv k t
          have : u' k t - v' k t = (Fu k t - Fv k t) - lam k * (u k t - v k t) := by linarith
          rw [this]
          nlinarith [hlam k, mul_nonneg (hlam k).le (sq_nonneg (u k t - v k t))]
      have hFt := hF t ht
      rcases hL.lt_or_eq with hLp | hL0
      · have key : ∑ k : Fin M, L * (2 * (u k t - v k t) * (Fu k t - Fv k t)) ≤
            ∑ k : Fin M, (L ^ 2 * (u k t - v k t) ^ 2 + (Fu k t - Fv k t) ^ 2) :=
          Finset.sum_le_sum fun k _ => by
            nlinarith [sq_nonneg (L * (u k t - v k t) - (Fu k t - Fv k t))]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at key
        unfold l2NormSq at hFt ⊢
        have : L * (∑ k : Fin M, 2 * (u k t - v k t) * (Fu k t - Fv k t)) ≤
            L * (2 * L * ∑ k : Fin M, (u k t - v k t) ^ 2) := by nlinarith
        have := le_of_mul_le_mul_left this hLp
        linarith
      · subst hL0
        have hz : ∀ k, Fu k t - Fv k t = 0 := by
          intro k
          have : (Fu k t - Fv k t) ^ 2 ≤ 0 := by
            have := Finset.single_le_sum (f := fun k => (Fu k t - Fv k t) ^ 2)
              (fun k _ => sq_nonneg _) (Finset.mem_univ k)
            unfold l2NormSq at hFt
            nlinarith
          nlinarith [sq_nonneg (Fu k t - Fv k t)]
        simp only [hz, mul_zero, Finset.sum_const_zero] at h1
        simp; linarith
    have hbound : ∀ t : ℝ, 0 ≤ t →
        l2NormSq (fun k => u k t - v k t) ≤
          Real.exp (2 * L * t) * l2NormSq (fun k => u k 0 - v k 0) := by
      intro t ht
      have := le_gronwallBound_of_liminf_deriv_right_le
        (f := fun τ => l2NormSq (fun k => u k τ - v k τ))
        (f' := fun t => ∑ k : Fin M, 2 * (u k t - v k t) * (u' k t - v' k t))
        (δ := l2NormSq (fun k => u k 0 - v k 0))
        (K := 2 * L) (ε := 0) (a := 0) (b := t + 1)
        (fun x _ => (hder x).continuousAt.continuousWithinAt)
        (fun x _ r hr => (hder x).hasDerivWithinAt.liminf_right_slope_le hr) le_rfl
        (fun x hx => hineq x hx.1) t ⟨ht, by linarith⟩
      rw [gronwallBound_ε0] at this
      simp only [sub_zero] at this
      linarith
    refine ⟨hbound, fun h0 k t ht => ?_⟩
    have hb := hbound t ht
    have : l2NormSq (fun k => u k 0 - v k 0) = 0 := by
      unfold l2NormSq; simp [h0]
    rw [this, mul_zero] at hb
    have := Finset.single_le_sum (f := fun k => (u k t - v k t) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k)
    unfold l2NormSq at hb
    nlinarith [sq_nonneg (u k t - v k t)]
