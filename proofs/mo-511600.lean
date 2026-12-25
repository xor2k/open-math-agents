import OMAStatements.S_mo_511600
import Mathlib

open OMA.S_mo_511600

theorem OMA.solution : type_of% @OMA.S_mo_511600.main := by
  have hderiv_meron : ∀ (x0 r : ℝ), 0 < r →
      HasDerivAt (fun s : ℝ => meronProf s r) (-(r ^ 2 / (Real.sqrt (x0 ^ 2 + r ^ 2)) ^ 3)) x0 := by
    intro x0 r hr
    have hpos : 0 < x0 ^ 2 + r ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (x0 ^ 2 + r ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (x0 ^ 2 + r ^ 2) ^ 2 = x0 ^ 2 + r ^ 2 := Real.sq_sqrt hpos.le
    have harg : HasDerivAt (fun s : ℝ => s ^ 2 + r ^ 2) (2 * x0) x0 :=
      ((hasDerivAt_pow 2 x0).add_const (r ^ 2)).congr_deriv (by ring)
    have hrt : HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + r ^ 2))
        (2 * x0 / (2 * Real.sqrt (x0 ^ 2 + r ^ 2))) x0 :=
      harg.sqrt hpos.ne'
    have hq := (hasDerivAt_id' x0).fun_div hrt hsq_pos.ne'
    unfold meronProf
    refine ((hasDerivAt_const x0 (1 : ℝ)).fun_sub hq).congr_deriv ?_
    field_simp [hsq_pos.ne']
    nlinarith [hsq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Meron profile bounds, midpoint, and reflection symmetry
    intro x0 r hr
    have hpos : 0 < x0 ^ 2 + r ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (x0 ^ 2 + r ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (x0 ^ 2 + r ^ 2) ^ 2 = x0 ^ 2 + r ^ 2 := Real.sq_sqrt hpos.le
    have hlt1 : |x0| < Real.sqrt (x0 ^ 2 + r ^ 2) := by
      have : |x0| ^ 2 < Real.sqrt (x0 ^ 2 + r ^ 2) ^ 2 := by rw [sq_abs, hsq]; nlinarith
      nlinarith [abs_nonneg x0, hsq_pos]
    have hdiv_lt : x0 / Real.sqrt (x0 ^ 2 + r ^ 2) < 1 :=
      (div_lt_one hsq_pos).mpr (lt_of_le_of_lt (le_abs_self x0) hlt1)
    have hdiv_gt : -1 < x0 / Real.sqrt (x0 ^ 2 + r ^ 2) :=
      (lt_div_iff₀ hsq_pos).mpr (by linarith [neg_abs_le x0])
    unfold meronProf
    refine ⟨by linarith, by linarith, by simp, ?_⟩
    have : (-x0) ^ 2 = x0 ^ 2 := by ring
    rw [this, neg_div]; ring
  · -- (2) Strict decrease and asymptotic limits +-infty
    intro r hr
    have hanti : StrictAnti (fun x0 : ℝ => meronProf x0 r) :=
      strictAnti_of_deriv_neg fun x0 => by
        rw [(hderiv_meron x0 r hr).deriv]
        have hsq_pos : 0 < Real.sqrt (x0 ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hpos : 0 < r ^ 2 / (Real.sqrt (x0 ^ 2 + r ^ 2)) ^ 3 := by positivity
        linarith
    have htop : Filter.Tendsto (fun x0 : ℝ => meronProf x0 r) Filter.atTop (nhds 0) := by
      have hrat : Filter.Tendsto (fun x0 : ℝ => (1 + (r / x0) ^ 2)⁻¹) Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun x0 : ℝ => r / x0) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop Filter.tendsto_id
        have h1 : Filter.Tendsto (fun x0 : ℝ => 1 + (r / x0) ^ 2) Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.add (h0.pow 2)
        simpa using h1.inv₀ one_ne_zero
      have hsqt : Filter.Tendsto (fun x0 : ℝ => Real.sqrt ((1 + (r / x0) ^ 2)⁻¹))
          Filter.atTop (nhds 1) := by
        simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hrat
      have hev : (fun x0 : ℝ => meronProf x0 r) =ᶠ[Filter.atTop]
          (fun x0 : ℝ => 1 - Real.sqrt ((1 + (r / x0) ^ 2)⁻¹)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x0 hx0
        unfold meronProf
        congr 1
        have heq : x0 ^ 2 + r ^ 2 = x0 ^ 2 * (1 + (r / x0) ^ 2) := by
          field_simp [hx0.ne']
        rw [heq, Real.sqrt_mul (sq_nonneg x0), Real.sqrt_sq hx0.le, Real.sqrt_inv]
        field_simp [hx0.ne']
      exact (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsqt :
        Filter.Tendsto (fun x0 : ℝ => 1 - Real.sqrt ((1 + (r / x0) ^ 2)⁻¹))
          Filter.atTop (nhds 0)).congr' hev.symm
    have hbot : Filter.Tendsto (fun x0 : ℝ => meronProf x0 r) Filter.atBot (nhds 2) := by
      have hcomp := (htop.comp Filter.tendsto_neg_atBot_atTop)
      have hsub : Filter.Tendsto (fun x0 : ℝ => 2 - meronProf (-x0) r) Filter.atBot (nhds 2) := by
        simpa using tendsto_const_nhds.sub hcomp
      refine hsub.congr fun x0 => ?_
      unfold meronProf
      have : (-x0) ^ 2 = x0 ^ 2 := by ring
      rw [this, neg_div]; ring
    exact ⟨hanti, htop, hbot⟩
  · -- (3) Moyal skew-symmetry, alternating, and 2-cocycle identity
    intro n θ k1 k2 k3 hskew
    have hanti : ∀ a b : Fin n → ℝ, moyalPhi n θ b a = -moyalPhi n θ a b := fun a b => by
      unfold moyalPhi
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : θ j i = -θ i j := by
        have := congr_fun (congr_fun hskew i) j
        simpa [Matrix.transpose_apply] using this
      rw [hij]; ring
    refine ⟨hanti k1 k2, ?_, ?_⟩
    · have := hanti k1 k1; linarith
    · unfold moyalPhi
      have haddL : ∀ a b c : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n, (a + b) i * θ i j * c j) =
          (∑ i : Fin n, ∑ j : Fin n, a i * θ i j * c j) +
          (∑ i : Fin n, ∑ j : Fin n, b i * θ i j * c j) := fun a b c => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have haddR : ∀ a b c : Fin n → ℝ,
          (∑ i : Fin n, ∑ j : Fin n, a i * θ i j * (b + c) j) =
          (∑ i : Fin n, ∑ j : Fin n, a i * θ i j * b j) +
          (∑ i : Fin n, ∑ j : Fin n, a i * θ i j * c j) := fun a b c => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [haddL, haddR]; ring
  · -- (4) Moyal plane-wave commutator identity
    intro α
    have h := Complex.exp_mul_I (α : ℂ)
    have h' := Complex.exp_mul_I (-(α : ℂ))
    rw [h, h', Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
