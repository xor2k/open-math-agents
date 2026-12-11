import OMAStatements.S_mo_478984

namespace OMA.S_mo_478984_Helper

open OMA.S_mo_478984

private lemma part1 (R : ℝ) (b b' σ σ' σ'' f f' f'' : ℝ → ℝ)
    (hb : Continuous b) (hb' : Continuous b')
    (hσ : Continuous σ) (hσ' : Continuous σ') (hσ'' : Continuous σ'')
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hdb : ∀ x : ℝ, HasDerivAt b (b' x) x)
    (hdσ : ∀ x : ℝ, HasDerivAt σ (σ' x) x)
    (hdσ' : ∀ x : ℝ, HasDerivAt σ' (σ'' x) x)
    (hdf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hdf' : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (hfL : f (-R) = 0) (hfR : f R = 0) :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) =
      -(1 / 2 : ℝ) * (∫ x in (-R)..R, (σ x * f' x) ^ 2) +
        ∫ x in (-R)..R, dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2 := by
  let F : ℝ → ℝ := fun x =>
    (1 / 2 : ℝ) * b x * (f x) ^ 2 + (1 / 2 : ℝ) * (σ x) ^ 2 * f x * f' x -
      (1 / 2 : ℝ) * σ x * σ' x * (f x) ^ 2
  have hF : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt F
      (itoGen b σ f' f'' x * f x + (1 / 2 : ℝ) * (σ x * f' x) ^ 2 -
        dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2) x := by
    intro x _
    have h1 := ((hdb x).const_mul (1 / 2 : ℝ)).mul ((hdf x).pow 2)
    have h2 := ((((hdσ x).pow 2).const_mul (1 / 2 : ℝ)).mul (hdf x)).mul (hdf' x)
    have h3 := (((hdσ x).const_mul (1 / 2 : ℝ)).mul (hdσ' x)).mul ((hdf x).pow 2)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    dsimp [itoGen, dissipativityDensity]
    ring
  have hint1 : IntervalIntegrable (fun x => itoGen b σ f' f'' x * f x)
      MeasureTheory.volume (-R) R :=
    (by unfold itoGen; fun_prop : Continuous _).intervalIntegrable (-R) R
  have hint2 : IntervalIntegrable (fun x => (σ x * f' x) ^ 2) MeasureTheory.volume (-R) R :=
    (by fun_prop : Continuous _).intervalIntegrable (-R) R
  have hint3 : IntervalIntegrable (fun x => dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2)
      MeasureTheory.volume (-R) R :=
    (by unfold dissipativityDensity; fun_prop : Continuous _).intervalIntegrable (-R) R
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((hint1.add (hint2.const_mul (1 / 2 : ℝ))).sub hint3)
  have hFR : F R = 0 := by simp [F, hfR]
  have hFL : F (-R) = 0 := by simp [F, hfL]
  rw [hFR, hFL, sub_zero,
    intervalIntegral.integral_sub (hint1.add (hint2.const_mul (1 / 2 : ℝ))) hint3,
    intervalIntegral.integral_add hint1 (hint2.const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma part2 (R ω lam : ℝ) (b b' σ σ' σ'' f f' f'' : ℝ → ℝ)
    (hR : 0 ≤ R)
    (hb : Continuous b) (hb' : Continuous b')
    (hσ : Continuous σ) (hσ' : Continuous σ') (hσ'' : Continuous σ'')
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hdb : ∀ x : ℝ, HasDerivAt b (b' x) x)
    (hdσ : ∀ x : ℝ, HasDerivAt σ (σ' x) x)
    (hdσ' : ∀ x : ℝ, HasDerivAt σ' (σ'' x) x)
    (hdf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hdf' : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (hfL : f (-R) = 0) (hfR : f R = 0)
    (hω : ∀ x ∈ Set.Icc (-R) R, dissipativityDensity b' σ σ' σ'' x ≤ ω) :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) ≤ ω * (∫ x in (-R)..R, (f x) ^ 2) ∧
    (ω < lam →
      (lam - ω) ^ 2 * (∫ x in (-R)..R, (f x) ^ 2) ≤
        ∫ x in (-R)..R, (lam * f x - itoGen b σ f' f'' x) ^ 2) := by
  have hle : -R ≤ R := by linarith
  have hp1 :=
    part1 R b b' σ σ' σ'' f f' f'' hb hb' hσ hσ' hσ'' hf hf' hf'' hdb hdσ hdσ' hdf hdf' hfL hfR
  have hσ_nonneg : 0 ≤ ∫ x in (-R)..R, (σ x * f' x) ^ 2 :=
    intervalIntegral.integral_nonneg hle (fun x _ => sq_nonneg _)
  have hint_d : IntervalIntegrable (fun x => dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2)
      MeasureTheory.volume (-R) R :=
    (by unfold dissipativityDensity; fun_prop : Continuous _).intervalIntegrable (-R) R
  have hint_f2 : IntervalIntegrable (fun x => (f x) ^ 2) MeasureTheory.volume (-R) R :=
    (by fun_prop : Continuous _).intervalIntegrable (-R) R
  have hd_le : (∫ x in (-R)..R, dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2) ≤
      ω * (∫ x in (-R)..R, (f x) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hle hint_d (hint_f2.const_mul ω)
      (fun x hx => mul_le_mul_of_nonneg_right (hω x hx) (sq_nonneg _))
  have hmain1 : (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) ≤
      ω * (∫ x in (-R)..R, (f x) ^ 2) := by
    linarith
  refine ⟨hmain1, fun hlam => ?_⟩
  have hsq : 0 ≤ ∫ x in (-R)..R, ((lam - ω) * f x - (lam * f x - itoGen b σ f' f'' x)) ^ 2 :=
    intervalIntegral.integral_nonneg hle (fun x _ => sq_nonneg _)
  have hint_Lf : IntervalIntegrable (fun x => itoGen b σ f' f'' x * f x) MeasureTheory.volume (-R) R :=
    (by unfold itoGen; fun_prop : Continuous _).intervalIntegrable (-R) R
  have hint_res : IntervalIntegrable (fun x => (lam * f x - itoGen b σ f' f'' x) ^ 2)
      MeasureTheory.volume (-R) R :=
    (by unfold itoGen; fun_prop : Continuous _).intervalIntegrable (-R) R
  have hexp : (∫ x in (-R)..R, ((lam - ω) * f x - (lam * f x - itoGen b σ f' f'' x)) ^ 2) =
      (lam - ω) ^ 2 * (∫ x in (-R)..R, (f x) ^ 2) -
        2 * (lam - ω) * (lam * (∫ x in (-R)..R, (f x) ^ 2) -
          (∫ x in (-R)..R, itoGen b σ f' f'' x * f x)) +
        ∫ x in (-R)..R, (lam * f x - itoGen b σ f' f'' x) ^ 2 := by
    have hcongr : (fun x => ((lam - ω) * f x - (lam * f x - itoGen b σ f' f'' x)) ^ 2) =
        (fun x => ((lam - ω) ^ 2 * (f x) ^ 2 -
          2 * (lam - ω) * (lam * (f x) ^ 2 - itoGen b σ f' f'' x * f x)) +
          (lam * f x - itoGen b σ f' f'' x) ^ 2) := by
      ext x
      ring
    rw [hcongr]
    have h1 := hint_f2.const_mul ((lam - ω) ^ 2)
    have h2 := ((hint_f2.const_mul lam).sub hint_Lf).const_mul (2 * (lam - ω))
    rw [intervalIntegral.integral_add (h1.sub h2) hint_res,
      intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_f2.const_mul lam) hint_Lf,
      intervalIntegral.integral_const_mul]
  have hmul : 2 * (lam - ω) ^ 2 * (∫ x in (-R)..R, (f x) ^ 2) ≤
      2 * (lam - ω) * (lam * (∫ x in (-R)..R, (f x) ^ 2) -
        (∫ x in (-R)..R, itoGen b σ f' f'' x * f x)) := by
    have hdiff : (lam - ω) * (∫ x in (-R)..R, (f x) ^ 2) ≤
        lam * (∫ x in (-R)..R, (f x) ^ 2) - (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) := by
      linarith
    calc
      _ = (2 * (lam - ω)) * ((lam - ω) * (∫ x in (-R)..R, (f x) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (by linarith)
  rw [hexp] at hsq
  linarith

private lemma part3 (R ω : ℝ) (b b' σ σ' σ'' f f' f'' g g' g'' : ℝ → ℝ)
    (hR : 0 ≤ R)
    (hb : Continuous b) (hb' : Continuous b')
    (hσ : Continuous σ) (hσ' : Continuous σ') (hσ'' : Continuous σ'')
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hg : Continuous g) (hg' : Continuous g') (hg'' : Continuous g'')
    (hdb : ∀ x : ℝ, HasDerivAt b (b' x) x)
    (hdσ : ∀ x : ℝ, HasDerivAt σ (σ' x) x)
    (hdσ' : ∀ x : ℝ, HasDerivAt σ' (σ'' x) x)
    (hdf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hdf' : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (hdg : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hdg' : ∀ x : ℝ, HasDerivAt g' (g'' x) x)
    (hfL : f (-R) = 0) (hfR : f R = 0) (hgL : g (-R) = 0) (hgR : g R = 0) :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * g x) =
      ∫ x in (-R)..R, f x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x ∧
    ((∀ x ∈ Set.Icc (-R) R, dissipativityDensity b' σ σ' σ'' x ≤ ω) →
      (∫ x in (-R)..R, fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x * g x) ≤
        ω * (∫ x in (-R)..R, (g x) ^ 2)) := by
  have hduality : ∀ (u u' u'' : ℝ → ℝ),
      Continuous u → Continuous u' → Continuous u'' →
      (∀ x : ℝ, HasDerivAt u (u' x) x) →
      (∀ x : ℝ, HasDerivAt u' (u'' x) x) →
      u (-R) = 0 → u R = 0 →
      (∫ x in (-R)..R, itoGen b σ u' u'' x * g x) =
        ∫ x in (-R)..R, u x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x := by
    intro u u' u'' hu hu' hu'' hdu hdu' huL huR
    let G : ℝ → ℝ := fun x =>
      b x * u x * g x + (1 / 2 : ℝ) * (σ x) ^ 2 * u' x * g x -
        (1 / 2 : ℝ) * (σ x) ^ 2 * u x * g' x - σ x * σ' x * u x * g x
    have hG : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt G
        (itoGen b σ u' u'' x * g x - u x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x) x := by
      intro x _
      have h1 := ((hdb x).mul (hdu x)).mul (hdg x)
      have h2 := ((((hdσ x).pow 2).const_mul (1 / 2 : ℝ)).mul (hdu' x)).mul (hdg x)
      have h3 := ((((hdσ x).pow 2).const_mul (1 / 2 : ℝ)).mul (hdu x)).mul (hdg' x)
      have h4 := (((hdσ x).mul (hdσ' x)).mul (hdu x)).mul (hdg x)
      refine (((h1.add h2).sub h3).sub h4).congr_deriv ?_
      dsimp [itoGen, fokkerPlanckAdj]
      ring
    have hint1 : IntervalIntegrable (fun x => itoGen b σ u' u'' x * g x) MeasureTheory.volume (-R) R :=
      (by unfold itoGen; fun_prop : Continuous _).intervalIntegrable (-R) R
    have hint2 : IntervalIntegrable (fun x => u x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x)
        MeasureTheory.volume (-R) R :=
      (by unfold fokkerPlanckAdj; fun_prop : Continuous _).intervalIntegrable (-R) R
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hint1.sub hint2)
    have hGR : G R = 0 := by simp [G, huR, hgR]
    have hGL : G (-R) = 0 := by simp [G, huL, hgL]
    rw [hGR, hGL, sub_zero, intervalIntegral.integral_sub hint1 hint2] at hftc
    exact sub_eq_zero.mp hftc
  refine ⟨hduality f f' f'' hf hf' hf'' hdf hdf' hfL hfR, fun hω => ?_⟩
  have hcomm : (∫ x in (-R)..R, fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x * g x) =
      ∫ x in (-R)..R, g x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x := by
    congr 1
    ext x
    exact mul_comm _ _
  rw [hcomm, ← hduality g g' g'' hg hg' hg'' hdg hdg' hgL hgR]
  exact (part2 R ω 0 b b' σ σ' σ'' g g' g'' hR hb hb' hσ hσ' hσ'' hg hg' hg''
    hdb hdσ hdσ' hdg hdg' hgL hgR hω).1

private lemma part4 (M : ℕ) (u u' : Fin M → ℝ → ℝ) (ω : ℝ)
    (hdu : ∀ (k : Fin M) (t : ℝ), HasDerivAt (u k) (u' k t) t)
    (hbound : ∀ t : ℝ, 0 ≤ t → (∑ k : Fin M, u' k t * u k t) ≤ ω * ∑ k : Fin M, (u k t) ^ 2) :
    ∀ t : ℝ, 0 ≤ t →
      (∑ k : Fin M, (u k t) ^ 2) ≤ Real.exp (2 * ω * t) * ∑ k : Fin M, (u k 0) ^ 2 := by
  intro t ht
  let E : ℝ → ℝ := fun s => ∑ k : Fin M, (u k s) ^ 2
  let Φ : ℝ → ℝ := fun s => Real.exp (-2 * ω * s) * E s
  have hE (s : ℝ) : HasDerivAt E (2 * ∑ k : Fin M, u' k s * u k s) s := by
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum (u := Finset.univ) ?_
    intro k _
    refine ((hdu k s).pow 2).congr_deriv ?_
    norm_num <;> ring
  have hΦ (s : ℝ) : HasDerivAt Φ
      (2 * Real.exp (-2 * ω * s) * ((∑ k : Fin M, u' k s * u k s) - ω * E s)) s := by
    have hlin : HasDerivAt (fun s => -2 * ω * s) (-2 * ω) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 * ω)
    refine (hlin.exp.mul (hE s)).congr_deriv ?_
    ring
  have hant : AntitoneOn Φ (Set.Ici (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hΦ s).continuousAt.continuousWithinAt)
      (fun s _ => (hΦ s).differentiableAt.differentiableWithinAt) (by
        intro s hs
        rw [interior_Ici] at hs
        rw [(hΦ s).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (Real.exp_pos _).le)
          (sub_nonpos.mpr (hbound s (le_of_lt hs))))
  have hle : Φ t ≤ Φ 0 := hant (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (2 * ω * t)).le
  have hLHS : Real.exp (2 * ω * t) * Φ t = E t := by
    dsimp [Φ]
    rw [← mul_assoc, ← Real.exp_add]
    have : 2 * ω * t + -2 * ω * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hLHS] at hmul
  simpa [Φ, E] using hmul

end OMA.S_mo_478984_Helper

theorem OMA.solution : type_of% @OMA.S_mo_478984.main := by
  exact ⟨OMA.S_mo_478984_Helper.part1, OMA.S_mo_478984_Helper.part2,
    OMA.S_mo_478984_Helper.part3, OMA.S_mo_478984_Helper.part4⟩
