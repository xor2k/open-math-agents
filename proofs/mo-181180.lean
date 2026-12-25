import OMAStatements.S_mo_181180

/-!
Source: https://mathoverflow.net/questions/181180
Credit: @Kay0k1

Exact product-rule and local-time-support generalization of the Ito-Tanaka
formula for u(s, l) = a(l) * max(s, 0) evaluated at (B_t, L_t), where L_t is
a local-time process supported on {B_t = 0} and B_t^+ satisfies the Tanaka
decomposition max(B_t, 0) = max(B_0, 0) + M_t + (1/2) * L_t:
1. Pointwise support cancellation: a'(L_s) * L'(s) * max(B_s, 0) = 0.
2. Exact chain/product derivative:
     d/ds [a(L_s) * max(B_s, 0)] = a(L_s) * M'(s) + (1/2) * a(L_s) * L'(s).
3. Exact integral identity for every t : R:
     a(L_t) * max(B_t, 0) - a(L_0) * max(B_0, 0)
       = int_0^t a(L_s) * M'(s) ds + (1/2) * int_0^t a(L_s) * L'(s) ds.
4. Generalization: for any f : R -> R with f(0) = 0, the dL_t term
   a'(L_s) * L'(s) * f(B_s) cancels identically on the support of dL_t.
Formalizes the exact differentiable/mollified semimartingale calculus identity
using intervalIntegral (not the stochastic integral construction of Brownian
motion itself).
-/

open OMA.S_mo_181180

theorem OMA.solution : type_of% @OMA.S_mo_181180.main := by
  intro a a' B L L' M M' t ha hL hM hTanaka hSupp hca hcL hcM' hcL'
  have hcancel : ∀ s, a' (L s) * L' s * max (B s) 0 = 0 := by
    intro s
    rcases hSupp s with hL0 | hB0
    · simp [hL0]
    · simp [hB0]
  have hderiv : ∀ s, HasDerivAt (fun r => a (L r) * max (B r) 0)
      (a (L s) * M' s + (1 / 2 : ℝ) * a (L s) * L' s) s := by
    intro s
    have haL : HasDerivAt (fun r => a (L r)) (a' (L s) * L' s) s :=
      (ha (L s)).comp s (hL s)
    have hpos : HasDerivAt (fun r => max (B r) 0) (M' s + (1 / 2 : ℝ) * L' s) s := by
      have heq : (fun r => max (B r) 0) = fun r => max (B 0) 0 + M r + (1 / 2 : ℝ) * L r :=
        funext hTanaka
      rw [heq]
      have h1 : HasDerivAt (fun r => max (B 0) 0 + M r) (M' s) s :=
        (hM s).const_add (max (B 0) 0)
      exact h1.add ((hL s).const_mul (1 / 2 : ℝ))
    have hmul : HasDerivAt (fun r => a (L r) * max (B r) 0)
        (a' (L s) * L' s * max (B s) 0 + a (L s) * (M' s + (1 / 2 : ℝ) * L' s)) s :=
      haL.mul hpos
    convert hmul using 1
    have hc := hcancel s
    linarith
  have hint : a (L t) * max (B t) 0 - a (L 0) * max (B 0) 0 =
      (∫ s in (0 : ℝ)..t, a (L s) * M' s) +
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, a (L s) * L' s) := by
    have hcontM : Continuous (fun s => a (L s) * M' s) := (hca.comp hcL).mul hcM'
    have hcontL : Continuous (fun s => a (L s) * L' s) := (hca.comp hcL).mul hcL'
    have hcontD : Continuous (fun s => a (L s) * M' s + (1 / 2 : ℝ) * a (L s) * L' s) :=
      hcontM.add (by simpa [mul_assoc] using (hcontL.const_mul (1 / 2 : ℝ)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv s) (hcontD.intervalIntegrable (0 : ℝ) t)
    rw [← hftc]
    have hsplit : (fun s => a (L s) * M' s + (1 / 2 : ℝ) * a (L s) * L' s) =
        fun s => a (L s) * M' s + (1 / 2 : ℝ) * (a (L s) * L' s) := by
      funext s; ring
    rw [hsplit, intervalIntegral.integral_add (hcontM.intervalIntegrable 0 t)
      ((hcontL.intervalIntegrable 0 t).const_mul (1 / 2 : ℝ)),
      intervalIntegral.integral_const_mul]
  have hgen : ∀ f : ℝ → ℝ, f 0 = 0 → ∀ s, a' (L s) * L' s * f (B s) = 0 := by
    intro f hf s
    rcases hSupp s with hL0 | hB0
    · simp [hL0]
    · simp [hB0, hf]
  exact ⟨hcancel, hderiv, hint, hgen⟩
