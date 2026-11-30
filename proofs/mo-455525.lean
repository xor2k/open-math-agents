import OMAStatements.S_mo_455525
import Mathlib

/-! Hartogs extension on the ℓ² annulus via circle averages in fresh coordinates. -/

namespace OMA.P_mo_455525

open OMA.S_mo_455525 Filter Topology Metric

/-- projection onto the first n coordinates -/
noncomputable def P (n : ℕ) (z : H) : H :=
  ∑ k ∈ Finset.range n, lp.single 2 k (z k)

/-- finitely supported vectors -/
def Fin0 (z : H) : Prop := ∃ n, z ∈ firstCoords n

lemma P_mem (n : ℕ) (z : H) : P n z ∈ firstCoords n := by
  intro k hk
  simp only [P]
  rw [lp.coeFn_sum]
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have : i ≠ k := by
    have := Finset.mem_range.mp hi
    omega
  simp [lp.single_apply, Ne.symm this]

lemma P_tendsto (z : H) : Tendsto (fun n => P n z) atTop (𝓝 z) := by
  have h := lp.hasSum_single (p := 2) (by norm_num) z
  exact h.tendsto_sum_nat

lemma P_eventually_eq (z : H) (n : ℕ) (hz : z ∈ firstCoords n) :
    ∀ᶠ m in atTop, P m z = z := by
  filter_upwards [eventually_ge_atTop n] with m hm
  ext k
  simp only [P]
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [lp.single_apply, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero]
    · exact (hz k (by omega)).symm
    · intro i hi
      have : i ≠ k := by
        have := Finset.mem_range.mp hi
        omega
      simp [lp.single_apply, Ne.symm this]

lemma norm_add_single_sq (z : H) (N : ℕ) (hz : z N = 0) (c : ℂ) :
    ‖z + lp.single 2 N c‖ ^ 2 = ‖z‖ ^ 2 + ‖c‖ ^ 2 := by
  have h0 : inner ℂ z (lp.single 2 N c) = 0 := by
    rw [lp.inner_single_right]; simp [hz]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z (lp.single 2 N c) h0
  rw [sq, sq, sq, this, lp.norm_single (by norm_num)]

lemma single_mem (N : ℕ) (c : ℂ) : lp.single 2 N c ∈ firstCoords (N + 1) := by
  intro k hk
  rw [lp.single_apply_ne _ _ _ (by omega)]

lemma mono_coords {n m : ℕ} (h : n ≤ m) {z : H} (hz : z ∈ firstCoords n) : z ∈ firstCoords m :=
  fun k hk => hz k (le_trans h hk)

/-- the complex line through z in the fresh direction e_N is holomorphic where it meets the annulus -/
lemma line_diff (r R : ℝ) (f : H → ℂ) (hf : HolOn f {z | r < ‖z‖ ∧ ‖z‖ < R}) (n N : ℕ)
    (hnN : n ≤ N) (z : H) (hz : z ∈ firstCoords n) (w : ℂ)
    (hw : r < ‖z + lp.single 2 N w‖ ∧ ‖z + lp.single 2 N w‖ < R) :
    DifferentiableAt ℂ (fun w : ℂ => f (z + lp.single 2 N w)) w := by
  let zN : firstCoords (N + 1) := ⟨z, mono_coords (by omega) hz⟩
  let eN : firstCoords (N + 1) := ⟨lp.single 2 N 1, single_mem N 1⟩
  let φ : ℂ → firstCoords (N + 1) := fun w => zN + w • eN
  have hφ : ∀ w, ((φ w : firstCoords (N + 1)) : H) = z + lp.single 2 N w := by
    intro w
    simp [φ, zN, eN, ← lp.single_smul]
  have hφd : Differentiable ℂ φ := (differentiable_id.smul_const _).const_add _
  let D : Set (firstCoords (N + 1)) := {x | r < ‖(x : H)‖ ∧ ‖(x : H)‖ < R}
  have hD : IsOpen D := by
    have hc : Continuous fun x : firstCoords (N + 1) => ‖(x : H)‖ := continuous_subtype_val.norm
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hfd : DifferentiableAt ℂ (fun x : firstCoords (N + 1) => f (x : H)) (φ w) := by
    apply (hf.2 (N + 1)).differentiableAt
    have hmem : φ w ∈ D := by
      simp only [D, Set.mem_ofPred_eq, hφ]; exact hw
    exact hD.mem_nhds hmem
  have := hfd.comp w (hφd w)
  have e : (fun w : ℂ => f (z + lp.single 2 N w)) = (fun x : firstCoords (N + 1) => f (x : H)) ∘ φ := by
    funext v
    simp only [Function.comp, hφ]
  rw [e]
  exact this

noncomputable def avg (f : H → ℂ) (z : H) (ρ : ℝ) (N : ℕ) : ℂ :=
  Real.circleAverage (fun w : ℂ => f (z + lp.single 2 N w)) 0 ρ

lemma avg_eq_f (r R : ℝ) (hr : 0 < r) (hR : r < R) (f : H → ℂ)
    (hf : HolOn f {z | r < ‖z‖ ∧ ‖z‖ < R}) (n N : ℕ) (hnN : n ≤ N) (z : H)
    (hz : z ∈ firstCoords n) (hzr : r < ‖z‖) (ρ : ℝ) (hρ : 0 < ρ)
    (hu : ‖z‖ ^ 2 + ρ ^ 2 < R ^ 2) : avg f z ρ N = f z := by
  have hzN : z N = 0 := hz N hnN
  have key : ∀ w ∈ closedBall (0 : ℂ) |ρ|,
      DifferentiableAt ℂ (fun w : ℂ => f (z + lp.single 2 N w)) w := by
    intro w hw
    rw [mem_closedBall, dist_zero_right, abs_of_pos hρ] at hw
    apply line_diff r R f hf n N hnN z hz w
    have h2 := norm_add_single_sq z N hzN w
    have hw2 : ‖w‖ ^ 2 ≤ ρ ^ 2 := by
      have := norm_nonneg w
      nlinarith
    constructor
    · have : r ^ 2 < ‖z + lp.single 2 N w‖ ^ 2 := by
        have := norm_nonneg w
        nlinarith
      nlinarith [norm_nonneg (z + lp.single 2 N w)]
    · have : ‖z + lp.single 2 N w‖ ^ 2 < R ^ 2 := by nlinarith
      nlinarith [norm_nonneg (z + lp.single 2 N w)]
  unfold avg
  rw [circleAverage_of_differentiable_on_off_countable (s := ∅) Set.countable_empty
    (fun w hw => (key w hw).continuousAt.continuousWithinAt)
    (fun w hw => key w (ball_subset_closedBall hw.1))]
  simp

lemma avg_indep_rho_le (r R : ℝ) (hr : 0 < r) (hR : r < R) (f : H → ℂ)
    (hf : HolOn f {z | r < ‖z‖ ∧ ‖z‖ < R}) (n N : ℕ) (hnN : n ≤ N) (z : H)
    (hz : z ∈ firstCoords n) (ρ₁ ρ₂ : ℝ) (h1 : 0 < ρ₁) (h12 : ρ₁ ≤ ρ₂)
    (h1l : r ^ 2 < ‖z‖ ^ 2 + ρ₁ ^ 2) (h2u : ‖z‖ ^ 2 + ρ₂ ^ 2 < R ^ 2) :
    avg f z ρ₁ N = avg f z ρ₂ N := by
  have hzN : z N = 0 := hz N hnN
  have key : ∀ w : ℂ, ρ₁ ≤ ‖w‖ → ‖w‖ ≤ ρ₂ →
      DifferentiableAt ℂ (fun w : ℂ => (w - 0)⁻¹ • f (z + lp.single 2 N w)) w := by
    intro w hw1 hw2
    have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw1; linarith
    have hinv : DifferentiableAt ℂ (fun w : ℂ => (w - 0)⁻¹) w :=
      (differentiableAt_id.sub_const _).inv (by simpa using hw0)
    refine hinv.fun_smul ?_
    apply line_diff r R f hf n N hnN z hz w
    have h2 := norm_add_single_sq z N hzN w
    have hwa : ρ₁ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith
    have hwb : ‖w‖ ^ 2 ≤ ρ₂ ^ 2 := by nlinarith [norm_nonneg w]
    constructor
    · nlinarith [norm_nonneg (z + lp.single 2 N w)]
    · nlinarith [norm_nonneg (z + lp.single 2 N w)]
  unfold avg
  rw [Real.circleAverage_eq_circleIntegral h1.ne', Real.circleAverage_eq_circleIntegral (by linarith)]
  congr 1
  symm
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable h1 h12 Set.countable_empty
  · intro w hw
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hw
    exact (key w hw.2 hw.1).continuousAt.continuousWithinAt
  · intro w hw
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_le] at hw
    exact key w hw.1.2.le hw.1.1.le

lemma avg_indep_rho (r R : ℝ) (hr : 0 < r) (hR : r < R) (f : H → ℂ)
    (hf : HolOn f {z | r < ‖z‖ ∧ ‖z‖ < R}) (n N : ℕ) (hnN : n ≤ N) (z : H)
    (hz : z ∈ firstCoords n) (ρ₁ ρ₂ : ℝ) (h1 : 0 < ρ₁) (h2 : 0 < ρ₂)
    (h1l : r ^ 2 < ‖z‖ ^ 2 + ρ₁ ^ 2) (h1u : ‖z‖ ^ 2 + ρ₁ ^ 2 < R ^ 2)
    (h2l : r ^ 2 < ‖z‖ ^ 2 + ρ₂ ^ 2) (h2u : ‖z‖ ^ 2 + ρ₂ ^ 2 < R ^ 2) :
    avg f z ρ₁ N = avg f z ρ₂ N := by
  rcases le_total ρ₁ ρ₂ with h | h
  · exact avg_indep_rho_le r R hr hR f hf n N hnN z hz ρ₁ ρ₂ h1 h h1l h2u
  · exact (avg_indep_rho_le r R hr hR f hf n N hnN z hz ρ₂ ρ₁ h2 h h2l h1u).symm


/-- continuity of the circle average in z where the circle stays in the annulus (used for lemma C) -/
lemma avg_continuousOn (r R : ℝ) (f : H → ℂ) (hf : HolOn f {z | r < ‖z‖ ∧ ‖z‖ < R})
    (U : Set H) (M : ℕ) (ρ : ℝ)
    (hU : ∀ z ∈ U, ∀ θ : ℝ, r < ‖z + lp.single 2 M (circleMap 0 ρ θ)‖ ∧
      ‖z + lp.single 2 M (circleMap 0 ρ θ)‖ < R) :
    ContinuousOn (fun z => avg f z ρ M) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun p : U × ℝ => f ((p.1 : H) + lp.single 2 M (circleMap 0 ρ p.2))) := by
    have hg : Continuous (fun p : U × ℝ => (p.1 : H) + lp.single 2 M (circleMap 0 ρ p.2)) := by
      have h1 : Continuous (fun p : U × ℝ => (p.1 : H)) := continuous_subtype_val.comp continuous_fst
      have h2 : Continuous (fun p : U × ℝ => (lp.single 2 M (circleMap 0 ρ p.2) : H)) := by
        have hs : Continuous (fun c : ℂ => (lp.single 2 M c : H)) := by
          have : (fun c : ℂ => (lp.single 2 M c : H)) = fun c => c • (lp.single 2 M (1 : ℂ) : H) := by
            funext c; rw [← lp.single_smul]; simp
          rw [this]; exact continuous_id.smul continuous_const
        exact hs.comp ((continuous_circleMap 0 ρ).comp continuous_snd)
      exact h1.add h2
    refine hf.1.comp_continuous hg ?_
    intro p
    exact hU p.1 p.1.2 p.2
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (u : U) (θ : ℝ) => f ((u : H) + (lp.single 2 M (circleMap 0 ρ θ) : H)))
    (μ := MeasureTheory.volume) hc 0 (2 * Real.pi)
  have h2 := this.const_smul ((2 * Real.pi)⁻¹ : ℝ)
  convert h2 using 1
  funext x
  rfl

/-- mean value property of the extension G on a disc in a coordinate direction inside a slice -/
lemma G_mean (r R : ℝ) (G : H → ℂ) (f : H → ℂ)
    (hG : ∀ n : ℕ, DifferentiableOn ℂ (fun z : firstCoords n => G (z : H))
        {z : firstCoords n | ‖(z : H)‖ < R})
    (hGf : ∀ z : H, Fin0 z → r < ‖z‖ → ‖z‖ < R → G z = f z)
    (n M : ℕ) (hMn : M < n) (z : H) (hz : z ∈ firstCoords n) (ρ : ℝ)
    (hdisc : ∀ w : ℂ, ‖w‖ ≤ |ρ| → ‖z + lp.single 2 M w‖ < R)
    (hcirc : ∀ w : ℂ, ‖w‖ = |ρ| → r < ‖z + lp.single 2 M w‖) :
    G z = avg f z ρ M := by
  let zN : firstCoords n := ⟨z, hz⟩
  let eN : firstCoords n := ⟨lp.single 2 M 1, mono_coords (by omega) (single_mem M 1)⟩
  let φ : ℂ → firstCoords n := fun w => zN + w • eN
  have hφ : ∀ w, ((φ w : firstCoords n) : H) = z + lp.single 2 M w := by
    intro w
    simp [φ, zN, eN, ← lp.single_smul]
  have hφd : Differentiable ℂ φ := (differentiable_id.smul_const _).const_add _
  let D : Set (firstCoords n) := {x | ‖(x : H)‖ < R}
  have hD : IsOpen D := isOpen_lt (continuous_subtype_val.norm) continuous_const
  have key : ∀ w : ℂ, ‖w‖ ≤ |ρ| → DifferentiableAt ℂ (fun w : ℂ => G (z + lp.single 2 M w)) w := by
    intro w hw
    have hmem : φ w ∈ D := by
      simp only [D, Set.mem_ofPred_eq, hφ]; exact hdisc w hw
    have hfd : DifferentiableAt ℂ (fun x : firstCoords n => G (x : H)) (φ w) :=
      (hG n).differentiableAt (hD.mem_nhds hmem)
    have e : (fun w : ℂ => G (z + lp.single 2 M w)) = (fun x : firstCoords n => G (x : H)) ∘ φ := by
      funext v
      simp only [Function.comp, hφ]
    rw [e]
    exact hfd.comp w (hφd w)
  have hmv : Real.circleAverage (fun w : ℂ => G (z + lp.single 2 M w)) 0 ρ = G (z + lp.single 2 M 0) :=
    circleAverage_of_differentiable_on_off_countable (s := ∅) Set.countable_empty
      (fun w hw => (key w (by simpa using hw)).continuousAt.continuousWithinAt)
      (fun w hw => key w (by have := hw.1; simp at this; exact this.le))
  rw [lp.single_zero, add_zero] at hmv
  rw [← hmv]
  unfold avg
  apply Real.circleAverage_congr_sphere
  intro w hw
  have hw' : ‖w‖ = |ρ| := by simpa using hw
  have hfs : Fin0 (z + lp.single 2 M w) :=
    ⟨n, (firstCoords n).add_mem hz (mono_coords (by omega) (single_mem M w))⟩
  exact hGf _ hfs (hcirc w hw') (hdisc w hw'.le)

/-- Cauchy's formula along parallel complex lines makes the directional derivative continuous. -/
lemma continuousOn_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {g : E → ℂ} (hD : IsOpen D) (hg : DifferentiableOn ℂ g D) (v : E) :
    ContinuousOn (fun x => fderiv ℂ g x v) D := by
  intro x hx
  obtain ⟨δ, hδ, hδD⟩ := Metric.nhds_basis_ball.mem_iff.mp (hD.mem_nhds hx)
  let U := ball x (δ / 2)
  have hxU : x ∈ U := mem_ball_self (by linarith)
  let ε := δ / (2 * (‖v‖ + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεv : ε * ‖v‖ ≤ δ / 2 := by
    have hh : ε * (‖v‖ + 1) = δ / 2 := by
      dsimp [ε]
      field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
    linarith [mul_add ε ‖v‖ 1]
  have hmem : ∀ y ∈ U, ∀ w : ℂ, ‖w‖ ≤ ε → y + w • v ∈ D := by
    intro y hy w hw
    apply hδD
    have hy' : ‖y - x‖ < δ / 2 := by simpa only [mem_ball, dist_eq_norm] using (show y ∈ ball x (δ / 2) from hy)
    rw [mem_ball, dist_eq_norm, show y + w • v - x = (y - x) + w • v by abel]
    exact (norm_add_le _ _).trans_lt (by
      rw [norm_smul]
      linarith [mul_le_mul_of_nonneg_right hw (norm_nonneg v)])
  let γ : ℝ → ℂ := circleMap 0 ε
  have hγ : Continuous γ := continuous_circleMap _ _
  have hγn : ∀ θ, ‖γ θ‖ = ε := fun θ => (norm_circleMap_zero _ _).trans (abs_of_pos hε)
  have hγ0 : ∀ θ, γ θ ≠ 0 := fun θ h => hε.ne' ((hγn θ).symm.trans (by rw [h, norm_zero]))
  have hγd : Continuous (deriv γ) := by
    have he : deriv γ = fun t => γ t * Complex.I := by
      funext t
      exact deriv_circleMap 0 ε t
    rw [he]
    exact hγ.mul continuous_const
  let I : U → ℝ → ℂ := fun y t => deriv γ t • ((1 / (γ t - 0) ^ 2) • g ((y : E) + γ t • v))
  have hI : Continuous (fun p : U × ℝ => I p.1 p.2) := by
    have hshift : Continuous (fun p : U × ℝ => (p.1 : E) + γ p.2 • v) :=
      (continuous_subtype_val.comp continuous_fst).add ((hγ.comp continuous_snd).smul continuous_const)
    have hgc := hg.continuousOn.comp_continuous hshift
      (fun p => hmem p.1 p.1.2 _ (hγn p.2).le)
    have hw : Continuous (fun p : U × ℝ => 1 / (γ p.2 - 0) ^ 2) :=
      continuous_const.div (((hγ.comp continuous_snd).sub continuous_const).pow 2)
        (fun p => pow_ne_zero _ (by simpa using hγ0 p.2))
    exact (hγd.comp continuous_snd).smul (hw.smul hgc)
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hInt := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := I) (μ := MeasureTheory.volume) hI 0 (2 * Real.pi)).const_smul c⁻¹
  have heq : ∀ y : U, c⁻¹ • (∫ t in 0..2 * Real.pi, I y t) = fderiv ℂ g y v := by
    intro y
    let φ : ℂ → E := fun w => (y : E) + w • v
    have hφ : ∀ w, HasDerivAt φ v w := fun w => by
      simpa [φ] using ((hasDerivAt_id w).smul_const v).const_add (y : E)
    have hline : DifferentiableOn ℂ (g ∘ φ) (closedBall 0 ε) := by
      intro w hw
      have hw' : ‖w‖ ≤ ε := by simpa only [mem_closedBall, dist_zero_right] using hw
      exact ((hg.differentiableAt (hD.mem_nhds (hmem y y.2 w hw'))).comp w
        (hφ w).differentiableAt).differentiableWithinAt
    have hyD : (y : E) ∈ D := by simpa using hmem y y.2 0 (by simpa using hε.le)
    have hder : deriv (g ∘ φ) 0 = fderiv ℂ g y v := by
      have h := (hg.differentiableAt (hD.mem_nhds hyD)).hasFDerivAt
      have hz : φ 0 = y := by simp [φ]
      rw [← hz] at h
      simpa only [hz] using (h.comp_hasDerivAt 0 (hφ 0)).deriv
    have hf := hline.deriv_eq_smul_circleIntegral hε
    change (∫ t in 0..2 * Real.pi, I y t) = c • deriv (g ∘ φ) 0 at hf
    rw [hf, hder, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hU : ContinuousOn (fun y => fderiv ℂ g y v) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hInt.congr heq
  exact (hU.continuousAt (isOpen_ball.mem_nhds hxU)).continuousWithinAt

/-- On a finite-dimensional complex slice the derivative is determined by finitely many directions. -/
lemma slice_finiteDimensional (n : ℕ) : FiniteDimensional ℂ (firstCoords n) := by
  let J : firstCoords n →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x k => x.1 k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective J
  intro x y h
  apply Subtype.ext
  ext k
  by_cases hk : k < n
  · exact congrFun h ⟨k, hk⟩
  · rw [x.2 k (by omega), y.2 k (by omega)]

lemma continuousOn_slice_fderiv {n : ℕ} {D : Set (firstCoords n)} {g : firstCoords n → ℂ}
    (hD : IsOpen D) (hg : DifferentiableOn ℂ g D) :
    ContinuousOn (fderiv ℂ g) D := by
  classical
  let _ := slice_finiteDimensional n
  let b := Module.finBasis ℂ (firstCoords n)
  let coeff := b.equivFun.toContinuousLinearEquiv
  let c : Fin (Module.finrank ℂ (firstCoords n)) → firstCoords n →L[ℂ] ℂ :=
    fun i => (ContinuousLinearMap.proj i).comp coeff.toContinuousLinearMap
  have he : ∀ x, fderiv ℂ g x = ∑ i, fderiv ℂ g x (b i) • c i := by
    intro x
    ext y
    simp only [sum_apply, smul_apply, c,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    change _ = fderiv ℂ g x (b i) * (b.repr y i)
    exact mul_comm _ _
  rw [show fderiv ℂ g = (fun x => ∑ i, fderiv ℂ g x (b i) • c i) from funext he]
  exact continuousOn_finsetSum _ fun i _ => (continuousOn_fderiv_apply hD hg (b i)).smul continuousOn_const

set_option maxHeartbeats 900000 in
/-- Differentiation under the circle integral on a slice. -/
lemma avg_diff (r R : ℝ) (hr : 0 < r) (hR : r < R) (f : H → ℂ)
    (hf : HolOn f {z | r < ‖z‖ ∧ ‖z‖ < R}) (n N : ℕ) (hnN : n ≤ N) (ρ : ℝ) (hρ : 0 < ρ) :
    DifferentiableOn ℂ (fun z : firstCoords n => avg f (z : H) ρ N)
      {z : firstCoords n | r ^ 2 < ‖(z : H)‖ ^ 2 + ρ ^ 2 ∧ ‖(z : H)‖ ^ 2 + ρ ^ 2 < R ^ 2} := by
  let U : Set (firstCoords n) :=
    {z | r ^ 2 < ‖(z : H)‖ ^ 2 + ρ ^ 2 ∧ ‖(z : H)‖ ^ 2 + ρ ^ 2 < R ^ 2}
  have hcU : Continuous (fun z : firstCoords n => ‖(z : H)‖ ^ 2 + ρ ^ 2) :=
    continuous_subtype_val.norm.pow 2 |>.add continuous_const
  have hU : IsOpen U := (isOpen_lt continuous_const hcU).inter (isOpen_lt hcU continuous_const)
  let D : Set (firstCoords (N + 1)) := {x | r < ‖(x : H)‖ ∧ ‖(x : H)‖ < R}
  have hcD : Continuous (fun x : firstCoords (N + 1) => ‖(x : H)‖) :=
    continuous_subtype_val.norm
  have hD : IsOpen D := (isOpen_lt continuous_const hcD).inter (isOpen_lt hcD continuous_const)
  let g : firstCoords (N + 1) → ℂ := fun x => f (x : H)
  have hg : DifferentiableOn ℂ g D := hf.2 (N + 1)
  let L₀ : firstCoords n →ₗ[ℂ] firstCoords (N + 1) :=
    Submodule.inclusion (fun _ hz => mono_coords (by omega) hz)
  let L : firstCoords n →L[ℂ] firstCoords (N + 1) :=
    L₀.mkContinuous 1 (fun x => by change ‖(x : H)‖ ≤ 1 * ‖(x : H)‖; simp)
  let e : firstCoords (N + 1) := ⟨lp.single 2 N 1, single_mem N 1⟩
  let φ : firstCoords n × ℝ → firstCoords (N + 1) :=
    fun p => L p.1 + circleMap 0 ρ p.2 • e
  have hφ : ∀ x θ, (φ (x, θ) : H) = (x : H) + lp.single 2 N (circleMap 0 ρ θ) := by
    intro x θ
    change (x : H) + circleMap 0 ρ θ • lp.single 2 N 1 = _
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have hcφ : Continuous φ :=
    (L.continuous.comp continuous_fst).add
      (((continuous_circleMap 0 ρ).comp continuous_snd).smul continuous_const)
  have hmφ : ∀ x ∈ U, ∀ θ, φ (x, θ) ∈ D := by
    intro x hx θ
    have hsq := norm_add_single_sq (x : H) N (x.2 N hnN) (circleMap 0 ρ θ)
    rw [norm_circleMap_zero, abs_of_pos hρ] at hsq
    change r < ‖(φ (x, θ) : H)‖ ∧ ‖(φ (x, θ) : H)‖ < R
    rw [hφ]
    exact ⟨by nlinarith [hx.1, norm_nonneg ((x : H) + lp.single 2 N (circleMap 0 ρ θ))],
      by nlinarith [hx.2, norm_nonneg ((x : H) + lp.single 2 N (circleMap 0 ρ θ))]⟩
  let F : firstCoords n → ℝ → ℂ := fun x θ => g (φ (x, θ))
  let F' : firstCoords n → ℝ → firstCoords n →L[ℂ] ℂ :=
    fun x θ => (fderiv ℂ g (φ (x, θ))).comp L
  have hF : ∀ x ∈ U, Continuous (F x) := by
    intro x hx
    exact hg.continuousOn.comp_continuous (hcφ.comp (continuous_const.prodMk continuous_id))
      (fun θ => hmφ x hx θ)
  have hF' : ContinuousOn (fun p : firstCoords n × ℝ => F' p.1 p.2) (U ×ˢ Set.univ) := by
    have hmaps : Set.MapsTo φ (U ×ˢ (Set.univ : Set ℝ)) D :=
      fun p hp => hmφ p.1 hp.1 p.2
    have h := (continuousOn_slice_fderiv hD hg).comp hcφ.continuousOn hmaps
    have hpre : Continuous (fun T : firstCoords (N + 1) →L[ℂ] ℂ => T.comp L) :=
      (continuous_id : Continuous (id : (firstCoords (N + 1) →L[ℂ] ℂ) → _)).clm_comp_const L
    exact hpre.comp_continuousOn h
  let _ := slice_finiteDimensional n
  let _ : ProperSpace (firstCoords n) := FiniteDimensional.proper ℂ _
  intro x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let K := closedBall x ε ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)
  have hK : IsCompact K := (isCompact_closedBall x ε).prod isCompact_uIcc
  have hKsub : K ⊆ U ×ˢ Set.univ := fun _ hp => ⟨hεU hp.1, Set.mem_univ _⟩
  have hKn : K.Nonempty := ⟨(x, 0), mem_closedBall_self hε.le, Set.left_mem_uIcc⟩
  have hnF' : ContinuousOn (fun p : firstCoords n × ℝ => ‖F' p.1 p.2‖)
      (U ×ˢ (Set.univ : Set ℝ)) :=
    (@continuous_norm (firstCoords n →L[ℂ] ℂ) _).comp_continuousOn hF'
  obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hKn (hnF'.mono hKsub)
  have hFx' : Continuous (F' x) := by
    have h := hF'.comp_continuous
      (show Continuous (fun t : ℝ => (x, t)) from continuous_const.prodMk continuous_id)
      (fun t => ⟨hx, Set.mem_univ t⟩)
    exact h
  let B : ℝ := ‖F' p.1 p.2‖
  have hderiv : HasFDerivAt (fun y => ∫ t in 0..2 * Real.pi, F y t)
      (∫ t in 0..2 * Real.pi, F' x t) x := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := closedBall x ε) (bound := fun _ => B) (closedBall_mem_nhds x hε)
      ?_ ((hF x hx).continuousOn.intervalIntegrable) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hU.mem_nhds hx] with y hy
      exact (hF y hy).aestronglyMeasurable
    · exact hFx'.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro t ht y hy
      exact isMaxOn_iff.mp hpmax (y, t) (show (y, t) ∈ K from ⟨hy, Set.uIoc_subset_uIcc ht⟩)
    · apply Filter.Eventually.of_forall
      intro t _ y hy
      have hd := hg.differentiableAt (hD.mem_nhds (hmφ y (hεU hy) t))
      have hline : HasFDerivAt (fun y' => L y' + circleMap 0 ρ t • e) L y :=
        L.hasFDerivAt.add_const _
      exact hd.hasFDerivAt.comp y hline
  have heq : (fun y : firstCoords n => avg f (y : H) ρ N) =
      fun y => ((2 * Real.pi)⁻¹ : ℝ) • ∫ t in 0..2 * Real.pi, F y t := by
    funext y
    simp only [avg, Real.circleAverage_def, F, g, hφ]
  rw [heq]
  exact (hderiv.differentiableAt.const_smul ((2 * Real.pi)⁻¹ : ℝ)).differentiableWithinAt

/-- With a fixed fresh direction, the averages define an extension on a slice ball. -/
lemma slice_ext (r R : ℝ) (hr : 0 < r) (hR : r < R) (f : H → ℂ)
    (hf : HolOn f {z | r < ‖z‖ ∧ ‖z‖ < R}) (n N : ℕ) (hnN : n ≤ N) :
    ∃ G : firstCoords n → ℂ,
      DifferentiableOn ℂ G (ball 0 R) ∧
      (∀ x : firstCoords n, r < ‖(x : H)‖ → ‖(x : H)‖ < R → G x = f x) ∧
      (∀ (x : firstCoords n) (ρ : ℝ), 0 < ρ →
        r ^ 2 < ‖(x : H)‖ ^ 2 + ρ ^ 2 → ‖(x : H)‖ ^ 2 + ρ ^ 2 < R ^ 2 →
        G x = avg f x ρ N) := by
  let m : ℝ := (r ^ 2 + R ^ 2) / 2
  have hmid : r ^ 2 < m ∧ m < R ^ 2 := by
    have : r ^ 2 < R ^ 2 := by nlinarith
    dsimp [m]
    constructor <;> linarith
  have hrad : ∀ x : firstCoords n, ‖(x : H)‖ ^ 2 < m →
      0 < Real.sqrt (m - ‖(x : H)‖ ^ 2) ∧
      Real.sqrt (m - ‖(x : H)‖ ^ 2) ^ 2 = m - ‖(x : H)‖ ^ 2 := by
    intro x hx
    exact ⟨Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  let G : firstCoords n → ℂ := fun x =>
    if m ≤ ‖(x : H)‖ ^ 2 then f x else avg f x (Real.sqrt (m - ‖(x : H)‖ ^ 2)) N
  have houter : ∀ x : firstCoords n, r < ‖(x : H)‖ → ‖(x : H)‖ < R → G x = f x := by
    intro x hx hxu
    by_cases hm : m ≤ ‖(x : H)‖ ^ 2
    · simp [G, hm]
    · obtain ⟨hp, hs⟩ := hrad x (lt_of_not_ge hm)
      simp only [G, if_neg hm]
      exact avg_eq_f r R hr hR f hf n N hnN x x.2 hx _ hp (by rw [hs]; linarith [hmid.2])
  have havg : ∀ (x : firstCoords n) (ρ : ℝ), 0 < ρ →
      r ^ 2 < ‖(x : H)‖ ^ 2 + ρ ^ 2 → ‖(x : H)‖ ^ 2 + ρ ^ 2 < R ^ 2 →
      G x = avg f x ρ N := by
    intro x ρ hp hl hu
    by_cases hm : m ≤ ‖(x : H)‖ ^ 2
    · have hx : r < ‖(x : H)‖ := by nlinarith [hmid.1, norm_nonneg (x : H)]
      simp only [G, if_pos hm]
      exact (avg_eq_f r R hr hR f hf n N hnN x x.2 hx ρ hp hu).symm
    · obtain ⟨hp', hs⟩ := hrad x (lt_of_not_ge hm)
      simp only [G, if_neg hm]
      exact avg_indep_rho r R hr hR f hf n N hnN x x.2 _ ρ hp' hp
        (by rw [hs]; linarith [hmid.1]) (by rw [hs]; linarith [hmid.2]) hl hu
  refine ⟨G, ?_, houter, havg⟩
  have hc : Continuous (fun x : firstCoords n => ‖(x : H)‖) := continuous_subtype_val.norm
  apply differentiableOn_of_locally_differentiableOn
  intro x hx
  by_cases hx' : r < ‖(x : H)‖
  · refine ⟨{y : firstCoords n | r < ‖(y : H)‖}, isOpen_lt continuous_const hc, hx', ?_⟩
    refine ((hf.2 n).mono ?_).congr ?_
    · intro y hy
      exact ⟨hy.2, by exact (mem_ball_zero_iff.mp hy.1)⟩
    · intro y hy
      exact houter y hy.2 (by exact (mem_ball_zero_iff.mp hy.1))
  · have hxm : ‖(x : H)‖ ^ 2 < m := by
      nlinarith [le_of_not_gt hx', hmid.1, norm_nonneg (x : H)]
    let ρ := Real.sqrt (m - ‖(x : H)‖ ^ 2)
    obtain ⟨hp, hs⟩ := hrad x hxm
    let U : Set (firstCoords n) :=
      {y | r ^ 2 < ‖(y : H)‖ ^ 2 + ρ ^ 2 ∧ ‖(y : H)‖ ^ 2 + ρ ^ 2 < R ^ 2}
    have hcont : Continuous (fun y : firstCoords n => ‖(y : H)‖ ^ 2 + ρ ^ 2) :=
      (hc.pow 2).add continuous_const
    have hU : IsOpen U := (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
    have hxU : x ∈ U := ⟨by dsimp [ρ]; rw [hs]; linarith [hmid.1],
      by dsimp [ρ]; rw [hs]; linarith [hmid.2]⟩
    exact ⟨U, hU, hxU, ((avg_diff r R hr hR f hf n N hnN ρ hp).mono Set.inter_subset_right).congr
      (fun y hy => havg y ρ hp hy.2.1 hy.2.2)⟩

/-- Identity along the affine complex line from a common exterior point. -/
lemma slice_identity {n : ℕ} {R : ℝ} {G₁ G₂ : firstCoords n → ℂ}
    (h₁ : DifferentiableOn ℂ G₁ (ball 0 R)) (h₂ : DifferentiableOn ℂ G₂ (ball 0 R))
    {a x : firstCoords n} (ha : a ∈ ball 0 R) (hx : x ∈ ball 0 R)
    (he : G₁ =ᶠ[𝓝 a] G₂) : G₁ x = G₂ x := by
  let φ : ℂ → firstCoords n := fun w => a + w • (x - a)
  have hφ : Differentiable ℂ φ := (differentiable_id.smul_const _).const_add _
  have h0 : φ 0 = a := by simp [φ]
  have h1 : φ 1 = x := by simp [φ]
  let U := φ ⁻¹' ball 0 R
  have hU : IsOpen U := isOpen_ball.preimage hφ.continuous
  have hc : Convex ℝ U := by
    intro u hu v hv c d hc hd hcd
    change φ (c • u + d • v) ∈ ball 0 R
    have eq : φ (c • u + d • v) = c • φ u + d • φ v := by
      simp only [φ, add_smul, smul_add, ← smul_assoc]
      have ea : c • a + d • a = a := by rw [← add_smul, hcd, one_smul]
      calc
        _ = (c • a + d • a) + ((c • u) • (x - a) + (d • v) • (x - a)) := by rw [ea]
        _ = _ := by abel
    rw [eq]
    exact convex_ball (0 : firstCoords n) R hu hv hc hd hcd
  have haU : (0 : ℂ) ∈ U := by change φ 0 ∈ ball 0 R; rwa [h0]
  have hxU : (1 : ℂ) ∈ U := by change φ 1 ∈ ball 0 R; rwa [h1]
  have hE : G₁ ∘ φ =ᶠ[𝓝 (0 : ℂ)] G₂ ∘ φ :=
    (show Tendsto φ (𝓝 0) (𝓝 a) from h0 ▸ hφ.continuous.continuousAt).eventually he
  have h₁A := (h₁.comp hφ.differentiableOn (fun _ h => h)).analyticOnNhd hU
  have h₂A := (h₂.comp hφ.differentiableOn (fun _ h => h)).analyticOnNhd hU
  have hh := h₁A.eqOn_of_preconnected_of_eventuallyEq h₂A hc.isPreconnected haU hE hxU
  simpa only [Function.comp_apply, h1] using hh

lemma avg_indep_N (r R : ℝ) (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R) (f : H → ℂ)
    (hf : HolOn f {z | r < ‖z‖ ∧ ‖z‖ < R}) (n N N' : ℕ) (hn : 0 < n)
    (hnN : n ≤ N) (hnN' : n ≤ N') (z : H)
    (hz : z ∈ firstCoords n) (ρ : ℝ) (hρ : 0 < ρ)
    (hl : r ^ 2 < ‖z‖ ^ 2 + ρ ^ 2) (hu : ‖z‖ ^ 2 + ρ ^ 2 < R ^ 2) :
    avg f z ρ N = avg f z ρ N' := by
  have hrR : r < R := by linarith
  obtain ⟨G₁, h₁, ho₁, ha₁⟩ := slice_ext r R hr hrR f hf n N hnN
  obtain ⟨G₂, h₂, ho₂, ha₂⟩ := slice_ext r R hr hrR f hf n N' hnN'
  let a : firstCoords n := ⟨lp.single 2 0 1, mono_coords hn (single_mem 0 1)⟩
  have ha : ‖(a : H)‖ = 1 := by
    change ‖(lp.single 2 0 (1 : ℂ) : H)‖ = 1
    rw [lp.norm_single (by norm_num), norm_one]
  let x : firstCoords n := ⟨z, hz⟩
  have hx : x ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right]
    change ‖z‖ < R
    nlinarith [norm_nonneg z]
  have haR : a ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right]
    change ‖(a : H)‖ < R
    rwa [ha]
  have hc : Continuous (fun y : firstCoords n => ‖(y : H)‖) := continuous_subtype_val.norm
  have he : G₁ =ᶠ[𝓝 a] G₂ := by
    have hh := ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).mem_nhds
      (show a ∈ {y : firstCoords n | r < ‖(y : H)‖} ∩ {y | ‖(y : H)‖ < R} by
        constructor
        · change r < ‖(a : H)‖
          rwa [ha]
        · change ‖(a : H)‖ < R
          rwa [ha])
    filter_upwards [hh] with y hy
    exact (ho₁ y hy.1 hy.2).trans (ho₂ y hy.1 hy.2).symm
  exact (ha₁ x ρ hρ hl hu).symm.trans ((slice_identity h₁ h₂ haR hx he).trans (ha₂ x ρ hρ hl hu))

/-- Extension on finitely supported vectors. -/
lemma fin_ext (r R : ℝ) (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R) (f : H → ℂ)
    (hf : HolOn f {z | r < ‖z‖ ∧ ‖z‖ < R}) :
    ∃ G : H → ℂ, (∀ n : ℕ, DifferentiableOn ℂ (fun z : firstCoords n => G (z : H))
        {z : firstCoords n | ‖(z : H)‖ < R}) ∧
      (∀ z : H, Fin0 z → r < ‖z‖ → ‖z‖ < R → G z = f z) := by
  classical
  have hrR : r < R := by linarith
  have hr2 : r ^ 2 < R ^ 2 := by nlinarith
  set m2 : ℝ := (r ^ 2 + R ^ 2) / 2 with hm2
  have hm2l : r ^ 2 < m2 := by rw [hm2]; linarith
  have hm2u : m2 < R ^ 2 := by rw [hm2]; linarith
  let G : H → ℂ := fun z => if h : Fin0 z then
    (if m2 ≤ ‖z‖ ^ 2 then f z else avg f z (Real.sqrt (m2 - ‖z‖ ^ 2)) (max 1 (Nat.find h))) else 0
  have hsq : ∀ z : H, ‖z‖ ^ 2 < m2 → Real.sqrt (m2 - ‖z‖ ^ 2) ^ 2 = m2 - ‖z‖ ^ 2 := by
    intro z hz
    rw [Real.sq_sqrt (by linarith)]
  have hpos : ∀ z : H, ‖z‖ ^ 2 < m2 → 0 < Real.sqrt (m2 - ‖z‖ ^ 2) := by
    intro z hz
    exact Real.sqrt_pos.mpr (by linarith)
  -- (K) the value below the middle sphere is the circle average with any admissible radius
  have hK : ∀ (n : ℕ) (z : H), z ∈ firstCoords n → ‖z‖ ^ 2 < m2 → ∀ ρ : ℝ, 0 < ρ →
      r ^ 2 < ‖z‖ ^ 2 + ρ ^ 2 → ‖z‖ ^ 2 + ρ ^ 2 < R ^ 2 → G z = avg f z ρ (max 1 n) := by
    intro n z hz hzm ρ hρ hl hu
    have h : Fin0 z := ⟨n, hz⟩
    have hN0 : z ∈ firstCoords (max 1 (Nat.find h)) :=
      mono_coords (le_max_right _ _) (Nat.find_spec h)
    have hN0n : max 1 (Nat.find h) ≤ max 1 n := max_le_max_left _ (Nat.find_min' h hz)
    have hG : G z = avg f z (Real.sqrt (m2 - ‖z‖ ^ 2)) (max 1 (Nat.find h)) := by
      simp only [G, dif_pos h, if_neg (not_le.mpr hzm)]
    rw [hG, avg_indep_N r R hr hr1 hR f hf (max 1 (Nat.find h)) (max 1 (Nat.find h)) (max 1 n) (by omega) le_rfl hN0n z hN0 _ (hpos z hzm)
      (by rw [hsq z hzm]; linarith) (by rw [hsq z hzm]; linarith)]
    exact avg_indep_rho r R hr hrR f hf n (max 1 n) (le_max_right _ _) z hz _ ρ (hpos z hzm) hρ
      (by rw [hsq z hzm]; linarith) (by rw [hsq z hzm]; linarith) hl hu
  -- (A) agreement on the annulus
  have hA : ∀ z : H, Fin0 z → r < ‖z‖ → ‖z‖ < R → G z = f z := by
    intro z h hzr hzR
    by_cases hm : m2 ≤ ‖z‖ ^ 2
    · simp only [G, dif_pos h, if_pos hm]
    · replace hm : ‖z‖ ^ 2 < m2 := lt_of_not_ge hm
      simp only [G, dif_pos h, if_neg (not_le.mpr hm)]
      exact avg_eq_f r R hr hrR f hf (Nat.find h) (max 1 (Nat.find h)) (le_max_right _ _) z (Nat.find_spec h) hzr _
        (hpos z hm) (by rw [hsq z hm]; linarith)
  refine ⟨G, fun n => ?_, hA⟩
  have hcn : Continuous fun z : firstCoords n => ‖(z : H)‖ := continuous_subtype_val.norm
  apply differentiableOn_of_locally_differentiableOn
  intro z0 hz0
  by_cases h0 : r < ‖(z0 : H)‖
  · refine ⟨{z : firstCoords n | r < ‖(z : H)‖}, isOpen_lt continuous_const hcn, h0, ?_⟩
    have hfd := hf.2 n
    refine (hfd.mono ?_).congr ?_
    · intro z hz
      exact ⟨hz.2, hz.1⟩
    · intro z hz
      exact hA z ⟨n, z.2⟩ hz.2 hz.1
  · replace h0 : ‖(z0 : H)‖ ≤ r := le_of_not_gt h0
    have hz0m : ‖(z0 : H)‖ ^ 2 < m2 := by
      have : ‖(z0 : H)‖ ^ 2 ≤ r ^ 2 := by
        have := norm_nonneg (z0 : H)
        nlinarith
      linarith
    set ρ0 := Real.sqrt (m2 - ‖(z0 : H)‖ ^ 2)
    have hρ0 := hpos _ hz0m
    have hρ0sq := hsq _ hz0m
    let u : Set (firstCoords n) := {z | ‖(z : H)‖ ^ 2 < m2 ∧ r ^ 2 < ‖(z : H)‖ ^ 2 + ρ0 ^ 2 ∧
      ‖(z : H)‖ ^ 2 + ρ0 ^ 2 < R ^ 2}
    have hu : IsOpen u := by
      have c1 : Continuous fun z : firstCoords n => ‖(z : H)‖ ^ 2 := hcn.pow 2
      have c2 : Continuous fun z : firstCoords n => ‖(z : H)‖ ^ 2 + ρ0 ^ 2 := c1.add continuous_const
      exact (isOpen_lt c1 continuous_const).inter
        ((isOpen_lt continuous_const c2).inter (isOpen_lt c2 continuous_const))
    refine ⟨u, hu, ⟨hz0m, by rw [hρ0sq]; linarith, by rw [hρ0sq]; linarith⟩, ?_⟩
    refine ((avg_diff r R hr hrR f hf n (max 1 n) (le_max_right _ _) ρ0 hρ0).mono ?_).congr ?_
    · intro z hz
      exact ⟨hz.2.2.1, hz.2.2.2⟩
    · intro z hz
      exact hK n z z.2 hz.2.1 ρ0 hρ0 hz.2.2.1 hz.2.2.2

/-- some coordinate of z0 is small (z0 is square summable) -/
lemma small_coord (z0 : H) (κ : ℝ) (hκ : 0 < κ) : ∃ M : ℕ, ‖z0 M‖ < κ := by
  have hs := (lp.memℓp z0).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  have ht := hs.tendsto_atTop_zero
  have hk : (0 : ℝ) < κ ^ (2 : ENNReal).toReal := by positivity
  obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds hk)).exists
  refine ⟨M, ?_⟩
  have h2 : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
  rw [h2, Real.rpow_natCast, Real.rpow_natCast] at hM
  exact lt_of_pow_lt_pow_left₀ 2 hκ.le hM

/-- a fresh coordinate circle near z0 stays in the annulus, its disc in the R-ball -/
lemma geom (r R : ℝ) (hr : 0 < r) (hR : r < R) (z0 : H) (hz0 : ‖z0‖ < R) :
    ∃ M : ℕ, ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ z ∈ ball z0 δ, ∀ w : ℂ,
      (‖w‖ = ρ → r < ‖z + lp.single 2 M w‖) ∧ (‖w‖ ≤ ρ → ‖z + lp.single 2 M w‖ < R) := by
  set a := ‖z0‖ with ha
  set s := (max a r + R) / 2 with hs
  have ha0 : 0 ≤ a := norm_nonneg _
  have hsa : a < s := by have := le_max_left a r; have := max_lt hz0 hR; rw [hs]; linarith
  have hsr : r < s := by have := le_max_right a r; have := max_lt hz0 hR; rw [hs]; linarith
  have hsR : s < R := by have := max_lt hz0 hR; rw [hs]; linarith
  set κ := min (s - r) (R - s) / 4 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; have := lt_min (sub_pos.mpr hsr) (sub_pos.mpr hsR); linarith
  have hκ1 : 4 * κ ≤ s - r := by rw [hκ]; linarith [min_le_left (s - r) (R - s)]
  have hκ2 : 4 * κ ≤ R - s := by rw [hκ]; linarith [min_le_right (s - r) (R - s)]
  obtain ⟨M, hM⟩ := small_coord z0 κ hκ0
  set c := ‖z0 M‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  set ρ := Real.sqrt (s ^ 2 - a ^ 2) with hρ
  have hρ2 : ρ ^ 2 = s ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith)
  set z0' : H := z0 - lp.single 2 M (z0 M) with hz0'
  have hz0'M : z0' M = 0 := by simp [hz0']
  have hsplit : z0 = z0' + lp.single 2 M (z0 M) := by rw [hz0']; abel
  have ha' : ‖z0'‖ ^ 2 = a ^ 2 - c ^ 2 := by
    have := norm_add_single_sq z0' M hz0'M (z0 M)
    rw [← hsplit] at this
    rw [ha, hc]; linarith
  refine ⟨M, ρ, κ, hρ0, hκ0, fun z hz w => ?_⟩
  have hzd : ‖z - z0‖ < κ := by rwa [mem_ball, dist_eq_norm] at hz
  have hdiff : ‖(z + lp.single 2 M w) - (z0' + lp.single 2 M w)‖ ≤ ‖z - z0‖ + c := by
    have : (z + lp.single 2 M w) - (z0' + lp.single 2 M w) = (z - z0) + lp.single 2 M (z0 M) := by
      rw [hz0']; abel
    rw [this, hc]
    refine (norm_add_le _ _).trans ?_
    rw [lp.norm_single (by norm_num)]
  have hlow := norm_sub_norm_le (z + lp.single 2 M w) (z0' + lp.single 2 M w)
  have hup := norm_sub_norm_le (z0' + lp.single 2 M w) (z + lp.single 2 M w)
  rw [norm_sub_rev] at hup
  have hq := norm_add_single_sq z0' M hz0'M w
  have hn0 := norm_nonneg (z0' + lp.single 2 M w)
  constructor
  · intro hw
    -- norm (z0' + e_M w) ^ 2 = s^2 - c^2 >= (s - c)^2
    have h1 : (s - c) ^ 2 ≤ ‖z0' + lp.single 2 M w‖ ^ 2 := by
      rw [hq, ha', hw, hρ2]; nlinarith
    have h2 : s - c ≤ ‖z0' + lp.single 2 M w‖ := by
      by_contra h; push Not at h; nlinarith
    linarith
  · intro hw
    have h1 : ‖z0' + lp.single 2 M w‖ ^ 2 ≤ s ^ 2 := by
      rw [hq, ha']
      have : ‖w‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg w]
      nlinarith
    have h2 : ‖z0' + lp.single 2 M w‖ ≤ s := by nlinarith
    linarith

/-- Lemma (local continuous representative), proved from geom, avg_continuousOn and G_mean. -/
lemma fin_cont (r R : ℝ) (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R) (f : H → ℂ)
    (hf : HolOn f {z | r < ‖z‖ ∧ ‖z‖ < R}) (G : H → ℂ)
    (hG : ∀ n : ℕ, DifferentiableOn ℂ (fun z : firstCoords n => G (z : H))
        {z : firstCoords n | ‖(z : H)‖ < R})
    (hGf : ∀ z : H, Fin0 z → r < ‖z‖ → ‖z‖ < R → G z = f z) :
    ∀ z0 : H, ‖z0‖ < R → ∃ U ∈ 𝓝 z0, ∃ Φ : H → ℂ, ContinuousOn Φ U ∧
      ∀ z ∈ U, Fin0 z → Φ z = G z := by
  intro z0 hz0
  obtain ⟨M, ρ, δ, hρ, hδ, hg⟩ := geom r R hr (by linarith) z0 hz0
  refine ⟨ball z0 δ, ball_mem_nhds z0 hδ, fun z => avg f z ρ M, ?_, ?_⟩
  · apply avg_continuousOn r R f hf (ball z0 δ) M ρ
    intro z hz θ
    have hn : ‖circleMap 0 ρ θ‖ = ρ := by rw [norm_circleMap_zero, abs_of_pos hρ]
    exact ⟨(hg z hz _).1 hn, (hg z hz _).2 hn.le⟩
  · intro z hz ⟨n0, hn0⟩
    have hzn : z ∈ firstCoords (max n0 (M + 1)) := mono_coords (le_max_left _ _) hn0
    refine (G_mean r R G f hG hGf (max n0 (M + 1)) M (by omega) z hzn ρ ?_ ?_).symm
    · intro w hw
      rw [abs_of_pos hρ] at hw
      exact (hg z hz w).2 hw
    · intro w hw
      rw [abs_of_pos hρ] at hw
      exact (hg z hz w).1 hw

end OMA.P_mo_455525

open OMA.S_mo_455525 OMA.P_mo_455525 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_455525.main := by
  intro r R hr hr1 hR f hf
  obtain ⟨G, hG, hGf⟩ := fin_ext r R hr hr1 hR f hf
  have hloc := fin_cont r R hr hr1 hR f hf G hG hGf
  -- the extension: limit of G along the projections
  let F : H → ℂ := fun z => limUnder atTop (fun n => G (P n z))
  -- near every point of the ball, F agrees with the local continuous representative
  have hrep : ∀ z0 : H, ‖z0‖ < R → ∃ U ∈ 𝓝 z0, ∃ Φ : H → ℂ, ContinuousOn Φ U ∧
      ∀ z ∈ interior U, F z = Φ z ∧ Tendsto (fun n => G (P n z)) atTop (𝓝 (Φ z)) := by
    intro z0 hz0
    obtain ⟨U, hU, Φ, hΦ, hΦG⟩ := hloc z0 hz0
    refine ⟨U, hU, Φ, hΦ, fun z hz => ?_⟩
    have hzU : U ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz
    have hT : Tendsto (fun n => P n z) atTop (𝓝 z) := P_tendsto z
    have hev : ∀ᶠ n in atTop, P n z ∈ U := hT hzU
    have h1 : Tendsto (fun n => Φ (P n z)) atTop (𝓝 (Φ z)) :=
      ((hΦ z (interior_subset hz)).tendsto).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hT, hev⟩)
    have h2 : Tendsto (fun n => G (P n z)) atTop (𝓝 (Φ z)) := by
      refine h1.congr' ?_
      filter_upwards [hev] with n hn
      exact hΦG _ hn ⟨n, P_mem n z⟩
    exact ⟨h2.limUnder_eq, h2⟩
  -- F agrees with G on finitely supported points of the ball
  have hFG : ∀ z : H, Fin0 z → ‖z‖ < R → F z = G z := by
    intro z ⟨n, hn⟩ _
    have : Tendsto (fun m => G (P m z)) atTop (𝓝 (G z)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [P_eventually_eq z n hn] with m hm
      rw [hm]
    exact this.limUnder_eq
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · -- continuity on the ball
    intro z0 hz0
    obtain ⟨U, hU, Φ, hΦ, hFΦ⟩ := hrep z0 hz0
    have hint : interior U ∈ 𝓝 z0 := interior_mem_nhds.mpr hU
    have hc : ContinuousAt Φ z0 := hΦ.continuousAt hU
    have : ContinuousAt F z0 := by
      refine hc.congr ?_
      filter_upwards [hint] with z hz
      exact (hFΦ z hz).1.symm
    exact this.continuousWithinAt
  · -- holomorphy on the slices
    intro n
    refine (hG n).congr ?_
    intro z hz
    exact hFG z ⟨n, z.2⟩ hz
  · -- agreement with f on the annulus
    intro z hz
    obtain ⟨U, hU, Φ, hΦ, hFΦ⟩ := hrep z hz.2
    have hzi : z ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
    obtain ⟨hFz, hlim⟩ := hFΦ z hzi
    have hopen : IsOpen {w : H | r < ‖w‖ ∧ ‖w‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hA : {w : H | r < ‖w‖ ∧ ‖w‖ < R} ∈ 𝓝 z := hopen.mem_nhds hz
    have hT := P_tendsto z
    have hfc : Tendsto (fun n => f (P n z)) atTop (𝓝 (f z)) :=
      ((hf.1 z hz).tendsto).comp (tendsto_nhdsWithin_iff.mpr ⟨hT, hT hA⟩)
    have h3 : Tendsto (fun n => G (P n z)) atTop (𝓝 (f z)) := by
      refine hfc.congr' ?_
      filter_upwards [hT hA] with n hn
      exact (hGf _ ⟨n, P_mem n z⟩ hn.1 hn.2).symm
    rw [hFz]
    exact tendsto_nhds_unique hlim h3
