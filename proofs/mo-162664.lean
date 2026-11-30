import OMAStatements.S_mo_162664
import Mathlib

/-! Proof: h along the ray l ↦ l • μ has nonnegative derivative for l ≥ 0. The derivative is a sum
over ordered pairs (i, j); pairing (i, j) with (j, i) and reflecting t ↦ -t turns each pair into
∫ w (P t - P (-t - d)) with a weight w symmetric about -d/2 and a monotone P, which is nonnegative. -/

namespace OMA.P_mo_162664

open MeasureTheory ProbabilityTheory Finset
open OMA.S_mo_162664

lemma phi_nonneg (t : ℝ) : 0 ≤ phi t := gaussianPDFReal_nonneg 0 1 t
lemma phi_le_one (t : ℝ) : phi t ≤ 1 := by
  unfold phi
  rw [gaussianPDFReal]
  have h1 : Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := sq_nonneg (t - 0)
    simp only [NNReal.coe_one, mul_one]
    linarith
  have h2 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]
    have := Real.pi_gt_three
    simp only [NNReal.coe_one, mul_one]
    linarith
  exact mul_le_one₀ h2 (Real.exp_pos _).le h1
lemma phi_neg (t : ℝ) : phi (-t) = phi t := by
  unfold phi
  simp only [gaussianPDFReal, sub_zero, neg_sq]
lemma phi_cont : Continuous phi := by
  unfold phi
  rw [gaussianPDFReal_def]
  fun_prop
lemma phi_integrable : Integrable phi := integrable_gaussianPDFReal 0 1
lemma Phi_pos (t : ℝ) : 0 < Phi t := by
  unfold Phi
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall phi_nonneg)
    phi_integrable.integrableOn]
  have hs : Function.support phi = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  rw [hs, Set.univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top
lemma Phi_le_one (t : ℝ) : Phi t ≤ 1 := by
  unfold Phi
  have h1 : ∫ s, phi s = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  rw [← h1]
  exact setIntegral_le_integral phi_integrable (Filter.Eventually.of_forall phi_nonneg)
lemma Phi_eq (x : ℝ) : Phi x = Phi 0 + ∫ s in (0 : ℝ)..x, phi s := by
  unfold Phi
  rw [← intervalIntegral.integral_Iic_sub_Iic phi_integrable.integrableOn
    phi_integrable.integrableOn]
  ring
lemma Phi_deriv (t : ℝ) : HasDerivAt Phi (phi t) t := by
  have e : Phi = fun x => Phi 0 + ∫ s in (0 : ℝ)..x, phi s := funext Phi_eq
  rw [e]
  exact ((phi_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
lemma Phi_mono : Monotone Phi := by
  apply monotone_of_deriv_nonneg
  · exact fun x => (Phi_deriv x).differentiableAt
  · intro x
    rw [(Phi_deriv x).deriv]
    exact phi_nonneg x

lemma Phi_cont : Continuous Phi :=
  continuous_iff_continuousAt.2 fun t => (Phi_deriv t).continuousAt

/-- The integrand of h along the ray, after cancelling the factor Φ(t) of the diagonal term. -/
noncomputable def F {n : ℕ} (μ : Fin n → ℝ) (l t : ℝ) : ℝ :=
  phi t * ∑ i, ∏ j ∈ univ.erase i, Phi (t + l * (μ i - μ j))

/-- Its derivative in l. -/
noncomputable def F' {n : ℕ} (μ : Fin n → ℝ) (l t : ℝ) : ℝ :=
  phi t * ∑ i, ∑ j ∈ univ.erase i, (μ i - μ j) * phi (t + l * (μ i - μ j)) *
    ∏ k ∈ (univ.erase i).erase j, Phi (t + l * (μ i - μ k))

lemma h_eq (n : ℕ) (c : ℝ) (μ : Fin n → ℝ) (l : ℝ) :
    h n c (fun i => l * μ i) = ∫ t in (-c)..c, F μ l t := by
  unfold h F
  congr 1
  funext t
  have e : ∀ i j : Fin n, t + l * μ i - l * μ j = t + l * (μ i - μ j) := fun i j => by ring
  simp_rw [e, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ (fun j => Phi (t + l * (μ i - μ j))) (mem_univ i)]
  simp only [sub_self, mul_zero, add_zero]
  field_simp [(Phi_pos t).ne']

lemma F_hasDeriv {n : ℕ} (μ : Fin n → ℝ) (l t : ℝ) :
    HasDerivAt (fun l => F μ l t) (F' μ l t) l := by
  have hf : ∀ i j : Fin n, HasDerivAt (fun l => Phi (t + l * (μ i - μ j)))
      (phi (t + l * (μ i - μ j)) * (μ i - μ j)) l := fun i j =>
    (Phi_deriv _).comp l ((hasDerivAt_mul_const (μ i - μ j)).const_add t)
  have hs := (HasDerivAt.fun_sum (u := univ) fun i _ =>
    HasDerivAt.fun_finsetProd (u := univ.erase i) fun j _ => hf i j).const_mul (phi t)
  unfold F F'
  refine hs.congr_deriv ?_
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul]
  ring

lemma H_hasDeriv {n : ℕ} (μ : Fin n → ℝ) (c l : ℝ) :
    HasDerivAt (fun l => ∫ t in (-c)..c, F μ l t) (∫ t in (-c)..c, F' μ l t) l := by
  have hp := phi_cont
  have hP := Phi_cont
  have hFc : ∀ x, Continuous (F μ x) := fun x => by unfold F; fun_prop
  have hF'c : ∀ x, Continuous (F' μ x) := fun x => by unfold F'; fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (bound := fun _ => ∑ i : Fin n, ∑ j ∈ univ.erase i, |μ i - μ j|) Filter.univ_mem
    (Filter.Eventually.of_forall fun x => (hFc x).aestronglyMeasurable)
    ((hFc l).intervalIntegrable _ _) (hF'c l).aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · refine Filter.Eventually.of_forall fun t _ x _ => ?_
    unfold F'
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |phi t| ≤ 1 := by rw [abs_of_nonneg (phi_nonneg t)]; exact phi_le_one t
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) h1) ?_
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    have h2 : |phi (t + x * (μ i - μ j))| ≤ 1 := by
      rw [abs_of_nonneg (phi_nonneg _)]; exact phi_le_one _
    have h3 : |∏ k ∈ (univ.erase i).erase j, Phi (t + x * (μ i - μ k))| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one (fun k _ => abs_nonneg _) fun k _ => by
        rw [abs_of_pos (Phi_pos _)]; exact Phi_le_one _
    calc |μ i - μ j| * |phi (t + x * (μ i - μ j))| *
          |∏ k ∈ (univ.erase i).erase j, Phi (t + x * (μ i - μ k))|
        ≤ |μ i - μ j| * 1 * 1 := by gcongr
      _ = |μ i - μ j| := by ring
  · exact Filter.Eventually.of_forall fun t _ x _ => F_hasDeriv μ x t

/-- Reflection lemma. -/
lemma refl_ineq (w P : ℝ → ℝ) (hw : Continuous w) (hP : Continuous P) (hmono : Monotone P)
    (hw0 : ∀ t, 0 ≤ w t) (d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) (hsym : ∀ t, w (-t - d) = w t) :
    ∫ t in (-c)..c, w t * P (-t - d) ≤ ∫ t in (-c)..c, w t * P t := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => w t * (P t - P (-t - d)) := ⟨_, rfl⟩
  have gc : Continuous g := by
    rw [hg]; exact hw.mul (hP.sub (hP.comp (continuous_neg.sub continuous_const)))
  have gi : ∀ a b, IntervalIntegrable g volume a b := fun a b => gc.intervalIntegrable a b
  have ganti : ∀ t, g (-d - t) = - g t := by
    intro t
    simp only [hg]
    have h1 : -(-d - t) - d = t := by ring
    have h2 : -d - t = -t - d := by ring
    rw [h1, h2, hsym]
    ring
  have gpos : ∀ t, -d / 2 ≤ t → 0 ≤ g t := by
    intro t ht
    simp only [hg]
    exact mul_nonneg (hw0 t) (sub_nonneg.2 (hmono (by linarith)))
  have key : 0 ≤ ∫ t in (-c)..c, g t := by
    rcases le_or_gt c (d / 2) with h | h
    · apply intervalIntegral.integral_nonneg (by linarith)
      intro t ht
      exact gpos t (by linarith [ht.1])
    · have hz : ∫ t in (-c)..(c - d), g t = 0 := by
        have e := intervalIntegral.integral_comp_sub_left (a := -c) (b := c - d) g (-d)
        have e2 : (∫ x in (-c)..(c - d), g (-d - x)) = - ∫ x in (-c)..(c - d), g x := by
          simp_rw [ganti]
          exact intervalIntegral.integral_neg
        rw [e2] at e
        have e3 : -d - (c - d) = -c := by ring
        have e4 : -d - -c = c - d := by ring
        rw [e3, e4] at e
        linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (gi (-c) (c - d)) (gi (c - d) c), hz,
        zero_add]
      apply intervalIntegral.integral_nonneg (by linarith)
      intro t ht
      exact gpos t (by linarith [ht.1])
  have hsplit : ∫ t in (-c)..c, g t =
      (∫ t in (-c)..c, w t * P t) - ∫ t in (-c)..c, w t * P (-t - d) := by
    rw [← intervalIntegral.integral_sub]
    · congr 1
      ext t
      simp only [hg]
      ring
    · exact (hw.mul hP).intervalIntegrable _ _
    · exact (hw.mul (hP.comp (continuous_neg.sub continuous_const))).intervalIntegrable _ _
  linarith

noncomputable def Gf {n : ℕ} (μ : Fin n → ℝ) (l : ℝ) (i j : Fin n) (t : ℝ) : ℝ :=
  phi t * phi (t + l * (μ i - μ j)) * ∏ k ∈ (univ.erase i).erase j, Phi (t + l * (μ i - μ k))

lemma Gf_cont {n : ℕ} (μ : Fin n → ℝ) (l : ℝ) (i j : Fin n) : Continuous (Gf μ l i j) := by
  unfold Gf
  exact (phi_cont.mul (phi_cont.comp (continuous_id.add continuous_const))).mul
    (continuous_finsetProd _ fun k _ => Phi_cont.comp (continuous_id.add continuous_const))

lemma F'_eq {n : ℕ} (μ : Fin n → ℝ) (l t : ℝ) :
    F' μ l t = ∑ i, ∑ j ∈ univ.erase i, (μ i - μ j) * Gf μ l i j t := by
  unfold F' Gf
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

lemma int_F'_eq {n : ℕ} (μ : Fin n → ℝ) (c l : ℝ) :
    ∫ t in (-c)..c, F' μ l t =
      ∑ i, ∑ j ∈ univ.erase i, (μ i - μ j) * ∫ t in (-c)..c, Gf μ l i j t := by
  simp_rw [F'_eq]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun j _ => ?_
      exact intervalIntegral.integral_const_mul _ _
    · intro j _
      exact (continuous_const.mul (Gf_cont μ l i j)).intervalIntegrable _ _
  · intro i _
    exact (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (Gf_cont μ l i j)).intervalIntegrable _ _

lemma Pmono {n : ℕ} (s : Finset (Fin n)) (b : Fin n → ℝ) :
    Monotone fun x => ∏ k ∈ s, Phi (x + b k) := by
  intro x y hxy
  exact prod_le_prod (fun k _ => (Phi_pos _).le) (fun k _ => Phi_mono (by linarith))

lemma swap_eq {n : ℕ} (μ : Fin n → ℝ) (c l : ℝ) (i j : Fin n) :
    ∫ t in (-c)..c, Gf μ l j i t = ∫ t in (-c)..c, (phi t * phi (t + l * (μ i - μ j))) *
      (∏ k ∈ (univ.erase i).erase j, Phi ((-t - l * (μ i - μ j)) + l * (μ i - μ k))) := by
  have e := intervalIntegral.integral_comp_neg (a := -c) (b := c) (Gf μ l j i)
  rw [neg_neg] at e
  rw [← e]
  congr 1
  funext t
  simp only [Gf]
  have h1 : -t + l * (μ j - μ i) = -(t + l * (μ i - μ j)) := by ring
  rw [phi_neg, h1, phi_neg, erase_right_comm]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  congr 1
  ring

lemma pair_nonneg {n : ℕ} (μ : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) (l : ℝ) (hl : 0 ≤ l)
    (i j : Fin n) (h : 0 ≤ μ i - μ j) :
    0 ≤ (μ i - μ j) * (∫ t in (-c)..c, Gf μ l i j t) +
      (μ j - μ i) * ∫ t in (-c)..c, Gf μ l j i t := by
  have hd : 0 ≤ l * (μ i - μ j) := mul_nonneg hl h
  have hr := refl_ineq (fun t => phi t * phi (t + l * (μ i - μ j)))
    (fun s => ∏ k ∈ (univ.erase i).erase j, Phi (s + l * (μ i - μ k)))
    (phi_cont.mul (phi_cont.comp (continuous_id.add continuous_const)))
    (continuous_finsetProd _ fun k _ => Phi_cont.comp (continuous_id.add continuous_const))
    (Pmono _ _) (fun t => mul_nonneg (phi_nonneg _) (phi_nonneg _)) (l * (μ i - μ j)) c hd hc
    (by
      intro t
      show phi (-t - l * (μ i - μ j)) * phi (-t - l * (μ i - μ j) + l * (μ i - μ j)) =
        phi t * phi (t + l * (μ i - μ j))
      rw [show -t - l * (μ i - μ j) + l * (μ i - μ j) = -t by ring,
        show -t - l * (μ i - μ j) = -(t + l * (μ i - μ j)) by ring, phi_neg, phi_neg, mul_comm])
  rw [swap_eq μ c l i j]
  have e : (∫ t in (-c)..c, Gf μ l i j t) = ∫ t in (-c)..c, (phi t * phi (t + l * (μ i - μ j))) *
      (∏ k ∈ (univ.erase i).erase j, Phi (t + l * (μ i - μ k))) := rfl
  rw [e]
  have hneg : μ j - μ i = -(μ i - μ j) := by ring
  rw [hneg]
  nlinarith [mul_nonneg h (sub_nonneg.2 hr)]

lemma sum_pairs_nonneg {n : ℕ} (x : Fin n → Fin n → ℝ) (hx : ∀ i j, 0 ≤ x i j + x j i) :
    0 ≤ ∑ i, ∑ j ∈ univ.erase i, x i j := by
  have hS : ∑ i, ∑ j ∈ univ.erase i, x j i = ∑ i, ∑ j ∈ univ.erase i, x i j := by
    simp_rw [sum_erase_eq_sub (mem_univ _)]
    rw [sum_sub_distrib, sum_sub_distrib, sum_comm]
  have h2 : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, (x i j + x j i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hx i j
  simp_rw [sum_add_distrib] at h2
  rw [hS] at h2
  linarith

lemma F'_int_nonneg {n : ℕ} (μ : Fin n → ℝ) (c : ℝ) (hc : 0 < c) (l : ℝ) (hl : 0 ≤ l) :
    0 ≤ ∫ t in (-c)..c, F' μ l t := by
  rw [int_F'_eq]
  apply sum_pairs_nonneg (fun i j => (μ i - μ j) * ∫ t in (-c)..c, Gf μ l i j t)
  intro i j
  rcases le_total 0 (μ i - μ j) with h | h
  · exact pair_nonneg μ c hc.le l hl i j h
  · rw [add_comm]
    exact pair_nonneg μ c hc.le l hl j i (by linarith)

end OMA.P_mo_162664

open OMA.P_mo_162664 in
theorem OMA.solution : type_of% @OMA.S_mo_162664.main := by
  intro n _ c hc μ
  have h0 := h_eq n c μ 0
  have h1 := h_eq n c μ 1
  simp only [zero_mul, one_mul] at h0 h1
  have e1 : (fun i => μ i) = μ := rfl
  rw [e1] at h1
  rw [h0, h1]
  have hmono : MonotoneOn (fun l => ∫ t in (-c)..c, F μ l t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun l _ => (H_hasDeriv μ c l).continuousAt.continuousWithinAt
    · exact fun l _ => (H_hasDeriv μ c l).differentiableAt.differentiableWithinAt
    · intro l hl
      rw [interior_Ici] at hl
      rw [(H_hasDeriv μ c l).deriv]
      exact F'_int_nonneg μ c hc l (le_of_lt hl)
  exact hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
