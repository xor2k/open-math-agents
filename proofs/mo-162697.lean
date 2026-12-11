import OMAStatements.S_mo_162697
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace OMA.S_mo_162697.Proof

private lemma form_zero {V : Type} [AddCommGroup V] [Module ℝ V]
    {B : V → V → ℝ} (hB : IsSymmBilinear B) (y : V) : B 0 y = 0 := by
  simpa only [zero_smul, zero_mul] using hB.2.1 0 (0 : V) y

private lemma prod_pos {V W : Type} [AddCommGroup V] [AddCommGroup W]
    {g : V → V → ℝ} {k : W → W → ℝ}
    (hg : IsPosDef g) (hk : IsPosDef k) (hg0 : g 0 0 = 0) (hk0 : k 0 0 = 0) :
    IsPosDef (prodBilinear g k) := by
  rintro ⟨x, y⟩ hxy
  change 0 < g x x + k y y
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · subst x
    subst y
    exact (hxy rfl).elim
  · simpa only [hx, hg0, zero_add] using hk y hy
  · simpa only [hy, hk0, add_zero] using hg x hx
  · exact add_pos (hg x hx) (hk y hy)

private lemma eucl_pos (k : ℕ) : IsPosDef (euclDot k) := by
  intro x hx
  have hne : ∃ i : Fin k, x i ≠ 0 := by
    by_contra h
    apply hx
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hne
  unfold euclDot
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

end OMA.S_mo_162697.Proof

open OMA.S_mo_162697 OMA.S_mo_162697.Proof

theorem OMA.solution : type_of% @OMA.S_mo_162697.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam R₀ f₀ gNormSq R_val f_val gradSq hderiv hR0 hf0 hg0 t
    obtain ⟨dR, df, dg, hR, hf, hg, hsum⟩ := hderiv 0
    have hR1 : R_val t - R₀ = dR * t := by
      simpa only [zero_add, hR0] using hR t
    have hf1 : f_val t - f₀ = df * t := by
      simpa only [zero_add, hf0] using hf t
    have hg1 : gradSq t - gNormSq = dg * t := by
      simpa only [zero_add, hg0] using hg t
    linear_combination hR1 + hg1 - (2 * lam) * hf1 + t * hsum
  · intro V₁ V₂ _ _ _ _ lam g₁ Ric₁ H₁ g₂ Ric₂ H₂
      hg₁ _ _ hg₂ hRic₂ _ hp₁ hp₂ hn₁ hn₂ hs₁ hs₂
    refine ⟨⟨?_, ?_, ?_⟩, prod_pos hp₁ hp₂ (form_zero hg₁ 0) (form_zero hg₂ 0),
      ?_, ⟨hs₁.1, ?_⟩, ?_⟩
    · intro x z y
      change g₁ (x.1 + z.1) y.1 + g₂ (x.2 + z.2) y.2 = _
      rw [hg₁.1, hg₂.1]
      unfold prodBilinear
      ring
    · intro c x y
      change g₁ (c • x.1) y.1 + g₂ (c • x.2) y.2 = _
      rw [hg₁.2.1, hg₂.2.1]
      unfold prodBilinear
      ring
    · intro x y
      simp only [prodBilinear, hg₁.2.2 x.1 y.1, hg₂.2.2 x.2 y.2]
    · intro x
      exact add_nonneg (hn₁ x.1) (hn₂ x.2)
    · intro x y
      unfold prodBilinear
      linear_combination hs₁.2 x.1 y.1 + hs₂.2 x.2 y.2
    · rintro ⟨u, hu0, huL⟩ hEP
      rcases hEP (u, 0) with h | h
      · exact hu0 (by simpa only [prodBilinear, form_zero hRic₂ 0, add_zero] using h)
      · exact huL (by
          simpa only [prodBilinear, form_zero hRic₂ 0, form_zero hg₂ 0, add_zero] using h)
  · intro k lam hlam
    have hdot : IsSymmBilinear (euclDot k) := by
      refine ⟨?_, ?_, ?_⟩
      · intro x z y
        simp only [euclDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      · intro c x y
        simp only [euclDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
      · intro x y
        exact Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)
    refine ⟨hdot, eucl_pos k, fun _ => le_rfl, ⟨hlam, fun _ _ => zero_add _⟩, ?_⟩
    intro x
    rw [hdot.2.1, hdot.2.2 x (lam • x), hdot.2.1]
    unfold gaussianPotential
    ring
  · intro lam hlam
    dsimp only
    have hstd : IsPosDef stdR2Dot := by
      exact prod_pos (g := fun a b : ℝ => a * b) (k := fun a b : ℝ => a * b)
        (fun _ hx => mul_self_pos.mpr hx) (fun _ hx => mul_self_pos.mpr hx)
        (zero_mul 0) (zero_mul 0)
    have hpos := prod_pos hstd (eucl_pos 1)
      (by simp [stdR2Dot]) (by simp [euclDot])
    let v : (ℝ × ℝ) × (Fin 1 → ℝ) := ((1, 0), fun _ => 0)
    have hvRic : prodBilinear (nonEinsteinRic lam) (fun _ _ => 0) v v = lam / 2 := by
      simp [v, prodBilinear, nonEinsteinRic]
    have hvG : prodBilinear stdR2Dot (euclDot 1) v v = 1 := by
      simp [v, prodBilinear, stdR2Dot, euclDot]
    have hvPos : 0 < prodBilinear (nonEinsteinRic lam) (fun _ _ => 0) v v := by
      rw [hvRic]
      positivity
    have hvLt : prodBilinear (nonEinsteinRic lam) (fun _ _ => 0) v v <
        lam * prodBilinear stdR2Dot (euclDot 1) v v := by
      rw [hvRic, hvG, mul_one]
      linarith
    refine ⟨hpos, ?_, ⟨hlam, ?_⟩, ?_, ⟨v, hvPos, hvLt⟩, ?_⟩
    · intro u
      simp only [prodBilinear, nonEinsteinRic, add_zero]
      exact add_nonneg
        (mul_nonneg (by positivity) (mul_self_nonneg _))
        (mul_nonneg (by positivity) (mul_self_nonneg _))
    · intro x y
      unfold prodBilinear nonEinsteinRic nonEinsteinHess stdR2Dot
      ring
    · refine ⟨((0, 0), fun _ => 1), ?_, ?_⟩
      · intro h
        have h1 := congrFun (congrArg Prod.snd h) (0 : Fin 1)
        simp at h1
      · simp [prodBilinear, nonEinsteinRic]
    · intro h
      rcases h v with hz | he
      · exact (ne_of_gt hvPos) hz
      · exact (ne_of_lt hvLt) he
