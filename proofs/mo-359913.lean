import OMAStatements.S_mo_359913

open OMA.S_mo_359913
open Complex

namespace OMA.P_mo_359913

lemma along {f : ℂ → ℂ} {d a b : ℂ} {t : ℝ}
    (h : HasDerivAt f d (a + (t : ℂ) * b)) :
    HasDerivAt (fun s : ℝ => f (a + (s : ℂ) * b)) (b * d) t := by
  have hline : HasDerivAt (fun s : ℝ => a + (s : ℂ) * b) b t := by
    simpa using (((hasDerivAt_id t).ofReal_comp).mul_const b).const_add a
  simpa [Function.comp_def, mul_comm] using! h.complexToReal_fderiv.comp_hasDerivAt t hline

lemma reDeriv {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun s => (f s).re) d.re t :=
  reCLM.hasFDerivAt.comp_hasDerivAt t h

lemma imDeriv {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun s => (f s).im) d.im t :=
  imCLM.hasFDerivAt.comp_hasDerivAt t h

lemma normFirst {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (d * (starRingEnd ℂ) (f t)).re) t := by
  simp only [Complex.sq_norm, normSq_apply, mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add]
  have hh := ((reDeriv h).mul (reDeriv h)).add ((imDeriv h).mul (imDeriv h))
  change HasDerivAt (fun s => (f s).re * (f s).re + (f s).im * (f s).im) _ t at hh
  convert hh using 1 <;> ring

lemma normSecond {ι : Type*} [Fintype ι] (f g : ι → ℝ → ℂ) (d : ι → ℂ) (c : ℝ)
    (h : ∀ k t, HasDerivAt (f k) (g k t) t)
    (h' : ∀ k, HasDerivAt (g k) (d k) 0) :
    deriv (deriv (fun t => c * ∑ k, ‖f k t‖ ^ 2)) 0 =
      c * ∑ k, 2 * (‖g k 0‖ ^ 2 + (d k * (starRingEnd ℂ) (f k 0)).re) := by
  have h₁ (t : ℝ) := ((HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => normFirst (h k t))).const_mul c).deriv
  rw [funext h₁]
  apply HasDerivAt.deriv
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k _
  have hr := (reDeriv (h' k)).mul (reDeriv (h k 0))
  have hi := (imDeriv (h' k)).mul (imDeriv (h k 0))
  have hh := (hr.add hi).const_mul 2
  change HasDerivAt (fun s => 2 * ((g k s).re * (f k s).re + (g k s).im * (f k s).im))
    _ 0 at hh
  have hd : 2 * (‖g k 0‖ ^ 2 + (d k * (starRingEnd ℂ) (f k 0)).re) =
      2 * (((d k).re * (f k 0).re + (g k 0).re * (g k 0).re) +
        ((d k).im * (f k 0).im + (g k 0).im * (g k 0).im)) := by
    simp only [Complex.sq_norm, normSq_apply, mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add]
    ring
  rw [hd]
  simpa only [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add] using hh

lemma affine (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a + (s : ℂ) * b) b t := by
  simpa using (((hasDerivAt_id t).ofReal_comp).mul_const b).const_add a

lemma secondMoment {n : ℕ} (x v : HKSpace n) :
    secondDirDeriv (fun y => -hklrMoment y) x v = ∑ k, ‖v.2 k‖ ^ 2 := by
  change deriv (deriv (fun t : ℝ => -(-(1 / 2 : ℝ) *
    ∑ k : Fin n, ‖x.2 k + (t : ℂ) * v.2 k‖ ^ 2))) 0 = _
  simp only [neg_mul, neg_neg]
  rw [normSecond (fun k t => x.2 k + (t : ℂ) * v.2 k) (fun k _ => v.2 k)
    (fun _ => 0) _ (fun k t => affine _ _ _) (fun k => hasDerivAt_const _ _)]
  simp [← Finset.mul_sum]

lemma omegaFormula {n : ℕ} (u v : HKSpace n) :
    OmegaI u v = ∑ k, (u.1 k * v.2 k - u.2 k * v.1 k) := by
  simp only [OmegaI, omegaJ, omegaK, hkMetric, hkK, hkI, hkJ, Complex.ofReal_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply Complex.ext <;>
    simp [Complex.star_def, mul_re, mul_im, add_re, add_im, sub_re, sub_im] <;> ring

lemma metricFormula {n : ℕ} (v : HKSpace n) :
    hkMetric v v = (∑ k, ‖v.1 k‖ ^ 2) + ∑ k, ‖v.2 k‖ ^ 2 := by
  simp only [hkMetric, Complex.star_def, Complex.mul_conj, ofReal_re, normSq_eq_norm_sq,
    Finset.sum_add_distrib]

lemma laplaceLine {N : ℕ} (γ : ℂ → Fin N → ℂ)
    (h : ∀ k : Fin N, Differentiable ℂ (fun ζ => γ ζ k)) (a b : ℂ) :
    deriv (deriv (fun t : ℝ => stdExhaustion N (γ (a + (t : ℂ) * b)))) 0 =
      ∑ k : Fin N, 2 * (‖b * deriv (fun ζ => γ ζ k) a‖ ^ 2 +
        ((b * (b * deriv (deriv (fun ζ => γ ζ k)) a)) * (starRingEnd ℂ) (γ a k)).re) := by
  unfold stdExhaustion
  have he : ∀ t : ℝ, (∑ k : Fin N, ‖γ (a + (t : ℂ) * b) k‖ ^ 2) =
      1 * ∑ k : Fin N, ‖γ (a + (t : ℂ) * b) k‖ ^ 2 := fun _ => (one_mul _).symm
  rw [funext he]
  simpa using normSecond (fun k t => γ (a + (t : ℂ) * b) k)
    (fun k t => b * deriv (fun ζ => γ ζ k) (a + (t : ℂ) * b))
    (fun k => b * (b * deriv (deriv (fun ζ => γ ζ k)) a)) 1
    (fun k t => along ((h k _).hasDerivAt))
    (fun k => by simpa using (along (a := a) (b := b) (t := 0)
      ((h k).deriv (a + ((0 : ℝ) : ℂ) * b)).hasDerivAt).const_mul b)

end OMA.P_mo_359913

open OMA.P_mo_359913

theorem OMA.solution : type_of% @OMA.S_mo_359913.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n x u v l
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · apply Prod.ext <;> funext k <;> simp [hkI, ← mul_assoc, I_mul_I]
    · apply Prod.ext <;> funext k <;> simp [hkJ]
    · apply Prod.ext <;> funext k <;>
        simp [hkK, hkI, hkJ, star_mul, Complex.star_def, ← mul_assoc, I_mul_I] <;>
        rw [mul_right_comm, I_mul_I, neg_one_mul]
    · apply Prod.ext <;> funext k <;>
        simp [hkK, hkI, hkJ, star_mul, Complex.star_def, mul_comm]
    · intro hl
      have hh : l * (starRingEnd ℂ) l = 1 := by simp [Complex.mul_conj, normSq_eq_norm_sq, hl]
      unfold omegaI hkMetric
      apply Finset.sum_congr rfl
      intro k _
      simp only [hkI, u1Act, Complex.star_def, map_mul]
      congr 2
      calc
        I * (l * u.2 k) * ((starRingEnd ℂ) l * (starRingEnd ℂ) (v.2 k)) =
            (l * (starRingEnd ℂ) l) * (I * u.2 k * (starRingEnd ℂ) (v.2 k)) := by ring
        _ = _ := by rw [hh, one_mul]
    · intro _
      simp only [omegaFormula, u1Act, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    · have hd k := normFirst (affine (x.2 k) (v.2 k) 0)
      have hs := ((HasDerivAt.fun_sum (u := Finset.univ)
        (fun k _ => hd k)).const_mul (-(1 / 2 : ℝ))).deriv
      change deriv (fun t : ℝ => -(1 / 2 : ℝ) *
        ∑ k : Fin n, ‖x.2 k + (t : ℂ) * v.2 k‖ ^ 2) 0 = _
      rw [hs]
      simp only [ofReal_zero, zero_mul, add_zero, omegaI, hkMetric, hkI, u1Vec,
        Complex.star_def, mul_zero, zero_re, zero_add, ← mul_assoc, I_mul_I, neg_mul,
        neg_one_mul, neg_re, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp [mul_re] <;> ring
  · intro n x v
    have hJ : leviForm hkJ (fun y => -hklrMoment y) x v = (1 / 4 : ℝ) * hkMetric v v := by
      simp [leviForm, secondMoment, hkJ, Complex.star_def, norm_conj, metricFormula, add_comm]
    refine ⟨hJ, ?_, ?_⟩
    · simp [leviForm, secondMoment, hkI, norm_mul, norm_I]
      ring
    · intro hv
      rw [hJ, metricFormula]
      apply mul_pos (by norm_num)
      have hsome : ∃ k : Fin n, v.1 k ≠ 0 ∨ v.2 k ≠ 0 := by
        by_contra! hh
        exact hv (Prod.ext (funext fun k => (hh k).1) (funext fun k => (hh k).2))
      obtain ⟨k, hk | hk⟩ := hsome
      · have hle := Finset.single_le_sum (f := fun j : Fin n => ‖v.1 j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ k)
        have hp : 0 < ‖v.1 k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hk) _
        linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg ‖v.2 j‖)]
      · have hle := Finset.single_le_sum (f := fun j : Fin n => ‖v.2 j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ k)
        have hp : 0 < ‖v.2 k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hk) _
        linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg ‖v.1 j‖)]
  · intro N γ h a
    unfold realLaplacian
    have h₁ := laplaceLine γ h a 1
    simp only [mul_one, one_mul] at h₁
    rw [h₁, laplaceLine γ h a I, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [norm_mul, ← mul_assoc, I_mul_I] <;> ring
  · intro N X hX R
    have hc : IsCompact (Set.pi Set.univ (fun _ : Fin N => Metric.closedBall (0 : ℂ)
        (Real.sqrt (max R 0)))) :=
      isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have hs : Continuous (stdExhaustion N) := by
      unfold stdExhaustion
      fun_prop
    refine hc.of_isClosed_subset (hX.inter (isClosed_le hs continuous_const)) ?_
    intro z hz
    rw [Set.mem_pi]
    intro k _
    rw [Metric.mem_closedBall, dist_zero_right]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (le_max_right R 0)]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ k)).trans
      (hz.2.trans (le_max_left _ _))
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp [a1Cone]
  · intro v
    have hd k : HasDerivAt (fun t : ℝ => (t • v) k) (v k) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (v k)
    have hd' : HasDerivAt (fun t : ℝ => (t • v) 0 * (t • v) 1 - ((t • v) 2) ^ 2) 0 0 := by
      have hh := ((hd 0).mul (hd 1)).sub ((hd 2).fun_pow 2)
      change HasDerivAt (fun t : ℝ => (t • v) 0 * (t • v) 1 - ((t • v) 2) ^ 2) _ 0 at hh
      simpa using hh
    exact hd'.deriv
  · constructor
    · intro p _ hp
      simp [naiveBadFn, hp]
    · intro r hr hr' z hz
      have hn : z ≠ 0 := by intro he; simp [he] at hz; linarith
      have hp : (z, (0 : ℂ)) ≠ (0, 0) := fun he => hn (congrArg Prod.fst he)
      simp [axesSpace, naiveBadFn, hp, hz, abs_of_pos hr, hr']
