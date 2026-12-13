import OMAStatements.S_mo_177134

open Filter Topology OMA.S_mo_177134
noncomputable section
namespace Orbit

open intervalIntegral

lemma dp (t : ℝ) : HasDerivAt p (p t * (1 - p t)) t := by
  have h := (((hasDerivAt_id' t).neg.exp).const_add 1).inv (by dsimp; positivity)
  convert! h using 1
  unfold p
  dsimp
  field_simp
  ring

lemma bounds (t : ℝ) : 0 < p t ∧ p t < 1 := by
  unfold p
  constructor
  · positivity
  · exact inv_lt_one_of_one_lt₀ (by simp [Real.exp_pos])

def K (s x : ℝ) := x ^ 2 / (|x| + |1 - x| * Real.exp s)

lemma kc : Continuous (Function.uncurry K) := by
  unfold Function.uncurry K
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  rintro ⟨s,x⟩
  dsimp
  by_cases h : x = 0
  · simp [h, Real.exp_ne_zero]
  · have := abs_pos.mpr h
    positivity

def J (s : ℝ) := ∫ x in (0:ℝ)..1, K s x

lemma jzero : J 0 = 1 / 3 := by
  unfold J
  calc
    _ = ∫ x in (0:ℝ)..1, x ^ 2 := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp [K, abs_of_nonneg hx.1, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    _ = (1:ℝ)^3 / 3 - 0^3 / 3 := by
      apply integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x^3 / 3)
      · intro x _
        convert! ((hasDerivAt_id' x).pow 3).div_const 3 using 1
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    _ = _ := by norm_num

def M (s : ℝ) := (Real.exp s - 1) * J s

lemma dm : HasDerivAt M (1 / 3) 0 := by
  have hj : Continuous J := continuous_parametric_intervalIntegral_of_continuous' kc 0 1
  have h := (Real.hasDerivAt_exp 0).tendsto_slope.mul
    (hj.continuousAt.continuousWithinAt (x := 0) (s := {0}ᶜ))
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
  rw [slope_fun_def_field] at h
  simpa [M, jzero, div_mul_eq_mul_div] using h

lemma factor (s t : ℝ) :
    shifted s t = (Real.exp s - 1) * K s (p (t+s)) * (p (t+s) * (1 - p (t+s))) := by
  have b := bounds (t+s)
  unfold shifted bracket K
  rw [abs_of_pos b.1, abs_of_pos (sub_pos.mpr b.2)]
  have he : Real.exp (-t) = Real.exp (-(t+s)) * Real.exp s := by
    rw [← Real.exp_add]
    ring_nf
  unfold p
  rw [he]
  generalize hx : Real.exp (-(t+s)) = x
  have hp : 0 < x := hx ▸ Real.exp_pos _
  have hn : 0 < 1 - (1+x)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  field_simp
  ring_nf
  field_simp
  ring

lemma lim (s : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in (-R-s)..(R-s), shifted s t) atTop (𝓝 (M s)) := by
  have hc : Continuous (K s) := kc.comp (continuous_const.prodMk continuous_id)
  have hd (t : ℝ) : HasDerivAt (fun u => p (u+s)) (p (t+s)*(1-p (t+s))) t := by
    simpa [Function.comp_def] using! (dp (t+s)).comp t ((hasDerivAt_id' t).add_const s)
  have cp : Continuous (fun t => p (t+s)) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have eq (R : ℝ) : (∫ t in (-R-s)..(R-s), shifted s t) =
      (Real.exp s - 1) * ((∫ x in (0:ℝ)..p R, K s x) - ∫ x in (0:ℝ)..p (-R), K s x) := by
    rw [show shifted s = fun t => (Real.exp s - 1) * (K s (p (t+s)) *
      (p (t+s)*(1-p (t+s)))) from funext fun t => (factor s t).trans (mul_assoc _ _ _),
      integral_const_mul]
    congr 1
    have hu := integral_comp_mul_deriv (a := -R-s) (b := R-s)
      (fun t _ => hd t) (cp.mul (continuous_const.sub cp)).continuousOn hc
    simp only [Function.comp_apply, sub_add_cancel] at hu
    rw [hu, eq_sub_iff_add_eq, add_comm]
    exact integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have h1 : Tendsto p atTop (𝓝 1) := by
    simpa [p] using! ((tendsto_const_nhds (x := (1:ℝ))).add
      Real.tendsto_exp_neg_atTop_nhds_zero).inv₀ (by norm_num)
  have h0 : Tendsto (fun R => p (-R)) atTop (𝓝 0) := by
    simpa [p, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ (1:ℝ) Real.tendsto_exp_atTop)
  have hF := continuous_primitive (μ := MeasureTheory.volume) (fun a b => hc.intervalIntegrable a b) 0
  simp_rw [eq]
  simpa [M, J] using (((hF.tendsto _).comp h1).sub
    ((hF.tendsto _).comp h0)).const_mul (Real.exp s - 1)

lemma mono (e : ℝ) (z : ℝ → ℝ)
    (h : ∀ t, 0 < z t ∧ z t < 1+e ∧ HasDerivAt z (z t*(1+e-z t)) t) :
    StrictMono z := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(h t).2.2.deriv]
  exact mul_pos (h t).1 (sub_pos.mpr (h t).2.1)

end Orbit
open Orbit

theorem OMA.solution : type_of% @OMA.S_mo_177134.main := by
  refine ⟨?_, dp, ?_, mono, ?_, ?_, M, ?_, dm, lim⟩
  · apply mono 0
    intro t
    rw [add_zero]
    exact ⟨(bounds t).1, (bounds t).2, dp t⟩
  · intro e q z
    simp only [ham, mul_eq_zero, sub_eq_zero, or_assoc]
    rw [eq_comm (a := 1+e)]
  · intro e q z
    constructor
    · convert! ((((hasDerivAt_id' q).const_sub z).mul_const z).mul_const (1+e-z)) using 1
      ring
    · convert! ((((hasDerivAt_id' z).sub_const q).mul (hasDerivAt_id' z)).mul
        ((hasDerivAt_id' z).const_sub (1+e))) using 1
      simp only [Pi.mul_apply]
      ring
  · intro t
    rw [factor, Real.exp_zero]
    ring
  · simp [M]
