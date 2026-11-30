import OMAStatements.S_mo_409717
import Mathlib

namespace OMA.P_mo_409717

open Filter
open scoped Topology
open OMA.S_mo_409717

/-- the point (z, w) -/
def pt (z w : ℂ) : Fin 2 → ℂ := fun i => if i = 0 then z else w

/-- restriction of a polynomial to the line z = 0 -/
noncomputable def restr (b : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (0 : Polynomial ℂ) else Polynomial.X) b

lemma restr_eval (b : MvPolynomial (Fin 2) ℂ) (w : ℂ) :
    (restr b).eval w = MvPolynomial.eval (pt 0 w) b := by
  induction b using MvPolynomial.induction_on with
  | C a => simp [restr]
  | add p q hp hq => simp only [restr, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [restr, map_mul, Polynomial.eval_mul] at *
    rw [hp]
    fin_cases i <;> simp [pt]

lemma pt_eq (x : Fin 2 → ℂ) (hx : x 0 = 0) : x = pt 0 (x 1) := by
  funext i; fin_cases i <;> simp [pt, hx]

/-- an injective sequence avoids the roots of a nonzero polynomial somewhere -/
lemma exists_avoid (p : Polynomial ℂ) (hp : p ≠ 0) (u : ℕ → ℂ) (hu : Function.Injective u) :
    ∃ m, p.eval (u m) ≠ 0 := by
  by_contra hc
  push Not at hc
  have hsub : Set.range u ⊆ (p.roots.toFinset : Set ℂ) := by
    rintro _ ⟨m, rfl⟩
    simp [Polynomial.mem_roots hp, hc m]
  exact Set.infinite_range_of_injective hu ((p.roots.toFinset.finite_toSet).subset hsub)

noncomputable def ff : (Fin 2 → ℂ) → ℂ := fun y => Complex.exp (1 / y 0) * Complex.sin (y 1)

lemma generic_point (b : MvPolynomial (Fin 2) ℂ)
    (hb : ∃ x : Fin 2 → ℂ, MvPolynomial.eval x (MvPolynomial.X 0) = 0 ∧ x ∈ offZero b)
    (u : ℕ → ℂ) (hu : Function.Injective u) :
    ∃ m, MvPolynomial.eval (pt 0 (u m)) b ≠ 0 := by
  obtain ⟨x, hx0, hxb⟩ := hb
  simp only [MvPolynomial.eval_X] at hx0
  have hne : restr b ≠ 0 := by
    intro h0
    apply hxb
    rw [pt_eq x hx0, ← restr_eval, h0, Polynomial.eval_zero]
  obtain ⟨m, hm⟩ := exists_avoid _ hne u hu
  exact ⟨m, by rwa [restr_eval] at hm⟩

lemma big (k : ℕ) (M : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ M < t ^ k * Real.exp (1 / t) := by
  set F : ℝ := ((k + 1).factorial : ℝ) with hF
  have hF0 : 0 < F := by positivity
  have hA : 0 < F * (|M| + 1) := by positivity
  set t : ℝ := min (δ / 2) (1 / (F * (|M| + 1))) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by positivity)
  have ht1 : t ≤ 1 / (F * (|M| + 1)) := min_le_right _ _
  refine ⟨t, ht0, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  have he := Real.pow_div_factorial_le_exp (1 / t) (le_of_lt (one_div_pos.mpr ht0)) (k + 1)
  have hkey : t ^ k * ((1 / t) ^ (k + 1) / F) = 1 / (t * F) := by
    rw [one_div_pow, pow_succ]
    field_simp
  have h2 : |M| + 1 ≤ 1 / (t * F) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hA] at ht1
    nlinarith
  calc M < |M| + 1 := by linarith [le_abs_self M]
    _ ≤ 1 / (t * F) := h2
    _ = t ^ k * ((1 / t) ^ (k + 1) / F) := hkey.symm
    _ ≤ t ^ k * Real.exp (1 / t) := by
      apply mul_le_mul_of_nonneg_left he (by positivity)

end OMA.P_mo_409717

open Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409717.main) := by
  open OMA.P_mo_409717 OMA.S_mo_409717 in
  intro H
  have hoff : ∀ y : Fin 2 → ℂ, y ∈ offZero (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ↔ y 0 ≠ 0 := by
    intro y; simp [offZero]
  have han : AnalyticOnNhd ℂ ff (offZero (MvPolynomial.X 0)) := by
    intro y hy
    rw [hoff] at hy
    have h1 : AnalyticAt ℂ (fun y : Fin 2 → ℂ => y 0) y :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt y
    have h2 : AnalyticAt ℂ (fun y : Fin 2 → ℂ => y 1) y :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt y
    unfold ff
    have h3 : AnalyticAt ℂ (fun y : Fin 2 → ℂ => 1 / y 0) y := analyticAt_const.div h1 hy
    exact h3.cexp'.mul (Complex.analyticAt_sin.comp h2)
  have hnot : ¬ ∃ k : ℕ, generalOn (MvPolynomial.X 0) (extendsNear (MvPolynomial.X 0)
      (MvPolynomial.X 0) ff k) := by
    rintro ⟨k, b, hb, hP⟩
    obtain ⟨m, hm⟩ := generic_point b hb
      (fun m : ℕ => (Real.pi / 2 : ℂ) + (m : ℂ) * (2 * Real.pi))
      (by intro a c hac; simpa [Real.pi_ne_zero] using hac)
    set w : ℂ := (Real.pi / 2 : ℂ) + (m : ℂ) * (2 * Real.pi) with hw
    have hsin : Complex.sin w = 1 := by
      rw [hw, Complex.sin_add_nat_mul_two_pi]
      exact_mod_cast Complex.sin_pi_div_two
    obtain ⟨F, hFa, hFe⟩ := hP (pt 0 w) (by simp [pt]) hm
    have hc : ∀ᶠ y in 𝓝[offZero (MvPolynomial.X 0)] (pt 0 w), ‖F y‖ < ‖F (pt 0 w)‖ + 1 :=
      nhdsWithin_le_nhds (hFa.continuousAt.norm.eventually (gt_mem_nhds (by linarith)))
    have hall := hFe.and hc
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
    obtain ⟨ε, hε, hall⟩ := hall
    obtain ⟨t, ht0, htε, htM⟩ := big k (‖F (pt 0 w)‖ + 1) ε hε
    have hd : dist (pt (t : ℂ) w) (pt 0 w) < ε := by
      rw [dist_pi_lt_iff hε]
      intro i; fin_cases i
      · simp [pt, abs_of_pos ht0, htε]
      · simp [pt, hε]
    have hy : pt (t : ℂ) w ∈ offZero (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) := by
      rw [hoff]; simp [pt, ht0.ne']
    obtain ⟨heq, hlt⟩ := hall hd hy
    simp only at heq
    rw [← heq] at hlt
    have hn : ‖MvPolynomial.eval (pt (t : ℂ) w) (MvPolynomial.X 0) ^ k * ff (pt (t : ℂ) w)‖
        = t ^ k * Real.exp (1 / t) := by
      have e1 : (1 / (t : ℂ)) = ((1 / t : ℝ) : ℂ) := by push_cast; rfl
      simp only [MvPolynomial.eval_X, ff, pt, if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        if_false]
      rw [hsin, mul_one, norm_mul, norm_pow, e1, Complex.norm_exp_ofReal, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht0]
    linarith
  obtain ⟨b, hb, hP⟩ := H 2 (by norm_num) (MvPolynomial.X 0) (MvPolynomial.X 0)
    (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_prime).irreducible dvd_rfl ff han hnot
  obtain ⟨m, hm⟩ := generic_point b hb (fun m : ℕ => (m : ℂ) * Real.pi)
    (by intro a c hac; simpa [Real.pi_ne_zero] using hac)
  refine hP (pt 0 ((m : ℂ) * Real.pi)) (by simp [pt]) hm (pt 1 0) ?_ ⟨1, ?_⟩ ?_
  · intro h; have := congrFun h 0; simp [pt] at this
  · rw [hoff]; simp [pt]
  · have : (fun t : ℂ => ff (pt 0 ((m : ℂ) * Real.pi) + t • pt 1 0)) = fun _ => 0 := by
      funext t
      simp only [ff, pt, Pi.add_apply, Pi.smul_apply]
      simp [Complex.sin_nat_mul_pi]
    rw [this]
    exact analyticAt_const.meromorphicAt
