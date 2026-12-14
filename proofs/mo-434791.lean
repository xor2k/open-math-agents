import OMAStatements.S_mo_434791

open scoped ContDiff MatrixGroups FourierTransform SchwartzMap
open CongruenceSubgroup UpperHalfPlane MeasureTheory OMA.S_mo_434791

namespace Twist

lemma unit (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, Complex.norm_exp, Complex.mul_re]

lemma invert (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∫ t : ℝ, e ↑(t * x) * (𝓕 g : 𝓢(ℝ, ℂ)) t) = g x := by
  let G : 𝓢(ℝ, ℂ) := 𝓕 g
  have inv : (𝓕⁻ G : 𝓢(ℝ, ℂ)) = g := by
    unfold G
    exact FourierTransform.fourierInv_fourier_eq g
  have h := congrArg (fun u : 𝓢(ℝ, ℂ) => u x) inv
  change (⇑(𝓕⁻ G : 𝓢(ℝ, ℂ))) x = g x at h
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with t
  change e ↑(t * x) * G t = (Real.fourierChar (inner ℝ t x) : ℂ) * G t
  rw [Real.fourierChar_apply, Real.inner_apply, e]
  push_cast
  ring_nf

lemma estimate (g : 𝓢(ℝ, ℂ)) (d : ℕ → ℂ) (x : ℕ → ℝ)
    (hd : Summable d) (K : ℝ)
    (hk : ∀ t : ℝ, ‖∑' n, d n * e ↑(t * x n)‖ ≤ K) :
    ‖∑' n, d n * g (x n)‖ ≤ K * ∫ t : ℝ, ‖(𝓕 g : 𝓢(ℝ, ℂ)) t‖ := by
  let G : 𝓢(ℝ, ℂ) := 𝓕 g
  let F (n : ℕ) (t : ℝ) := d n * (e ↑(t * x n) * G t)
  have hi : Integrable G := G.integrable
  have hn (n : ℕ) (t : ℝ) : ‖F n t‖ = ‖d n‖ * ‖G t‖ := by
    simp only [F, norm_mul, unit, one_mul]
  have hF (n : ℕ) : Integrable (F n) := by
    have hc : Continuous (F n) := by
      unfold F e
      fun_prop
    refine (hi.norm.const_mul ‖d n‖).mono' hc.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => (hn n t).le
  have hs : Summable (fun n => ∫ t, ‖F n t‖) := by
    simp_rw [hn, integral_const_mul]
    exact hd.norm.mul_right _
  have he (n : ℕ) : d n * g (x n) = ∫ t, F n t := by
    rw [← invert g (x n), ← integral_const_mul]
  simp_rw [he]
  rw [integral_tsum_of_summable_integral_norm hF hs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul K) ?_
  filter_upwards with t
  simp only [F, ← mul_assoc, tsum_mul_right, norm_mul]
  exact mul_le_mul_of_nonneg_right (hk t) (norm_nonneg _)

lemma height {N : ℕ} [NeZero N]
    (f : CuspForm (↑(Gamma1 N) : Subgroup (GL (Fin 2) ℝ)) 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : ℝ, 0 < B → ∀ z : ℍ, z.im = 1 / B →
      ‖f z‖ ≤ A * Real.sqrt B := by
  obtain ⟨A, hA⟩ := CuspFormClass.exists_bound f
  refine ⟨|A|, abs_nonneg _, ?_⟩
  intro B hB z hz
  have h := hA z
  rw [hz, Int.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
    Real.sqrt_one, one_div, div_inv_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))

lemma combine (u v : ℂ) : e u * e v = e (u + v) := by
  simp only [e, ← Complex.exp_add, mul_add]

lemma smooth (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ x : ℝ, g x = e (-Complex.I * x) * w x := by
  have hs : HasCompactSupport (fun x : ℝ => e (-Complex.I * x) * w x) :=
    hc.mul_left
  have ht : ContDiff ℝ ∞ (fun x : ℝ => e (-Complex.I * x) * w x) := by
    unfold e
    have hr : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  exact ⟨hs.toSchwartzMap ht, fun x => rfl⟩

end Twist

open Twist

theorem OMA.solution : type_of% @OMA.S_mo_434791.main := by
  intro N hN χ f _ c hf w hw hc
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨A, hA, hbound⟩ := height f
  obtain ⟨g, hg⟩ := smooth w hw hc
  let L := ∫ t : ℝ, ‖(𝓕 g : 𝓢(ℝ, ℂ)) t‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  refine ⟨A * L, mul_nonneg hA hL, ?_⟩
  intro B hB a q _
  have hb : 0 < B := by linarith
  let z (t : ℝ) : ℍ :=
    ⟨-(a : ℂ) / (q : ℂ) + ↑(t / B) + Complex.I * ↑(1 / B : ℝ), by
      simp [Complex.div_im]
      positivity⟩
  have hz (t : ℝ) : (z t).im = 1 / B := by
    change Complex.im _ = _
    simp [z, Complex.div_im]
  let d (n : ℕ) := c (n + 1) * e (((n : ℂ) + 1) * (z 0 : ℂ))
  let x (n : ℕ) := ((n : ℝ) + 1) / B
  have hd : Summable d := (hf (z 0)).summable
  have hk (t : ℝ) : ‖∑' n, d n * e ↑(t * x n)‖ ≤ A * Real.sqrt B := by
    refine le_trans (le_of_eq ?_) (hbound B hb (z t) (hz t))
    rw [← (hf (z t)).tsum_eq]
    apply congrArg norm
    apply tsum_congr
    intro n
    unfold d x
    rw [mul_assoc, combine]
    congr 2
    simp only [z, UpperHalfPlane.coe_mk]
    push_cast
    ring
  have he (n : ℕ) :
      c (n + 1) * e (-(a : ℂ) / (q : ℂ) * ((n : ℂ) + 1)) * w (x n) =
        d n * g (x n) := by
    rw [hg]
    unfold d
    rw [← mul_assoc, mul_assoc (c _) (e _) (e _), combine]
    congr 3
    simp only [z, x, UpperHalfPlane.coe_mk]
    push_cast
    ring
  simp_rw [show ∀ n : ℕ, ((n : ℝ) + 1) / B = x n from fun _ => rfl, he]
  exact (estimate g d x hd _ hk).trans_eq (mul_right_comm A _ L)
