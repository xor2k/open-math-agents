import OMAStatements.S_mo_449916

open scoped ContDiff
open OMA.S_mo_449916

noncomputable section
namespace PoleExample

abbrev E := Chart 0

def Z : E →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0

def R : E →L[ℝ] ℝ := Complex.reCLM.comp (Z.restrictScalars ℝ)
def s (x : E) : ℝ := 1 / 4 + R x
def U : Set E := s ⁻¹' Set.Ioo 0 (1 / 2)

lemma openU : IsOpen U :=
  isOpen_Ioo.preimage (continuous_const.add R.continuous)

lemma memU : (0 : E) ∈ U := by
  change 0 < s 0 ∧ s 0 < 1 / 2
  norm_num [s]

lemma denom {x : E} (hx : x ∈ U) : 1 - Z x ≠ 0 := by
  intro h
  have hh : 1 / 4 + (Z x).re < (1 / 2 : ℝ) := hx.2
  rw [← sub_eq_zero.mp h, Complex.one_re] at hh
  norm_num at hh

def g (x : E) : ℂ := (1 - Z x)⁻¹
def W (x : E) : ℂ := g x - 1

lemma smoothG : ContDiffOn ℂ ∞ g U :=
  (contDiffOn_const.sub Z.contDiff.contDiffOn).inv (fun _ hx => denom hx)

lemma dg {x : E} (hx : x ∈ U) : HasFDerivAt g (g x ^ 2 • Z) x := by
  have h : HasDerivAt (fun t : ℂ => (1 - t)⁻¹) (g x ^ 2) (Z x) := by
    simpa [g, inv_pow] using! (((hasDerivAt_id' (Z x)).const_sub 1).inv (denom hx))
  exact h.comp_hasFDerivAt x Z.hasFDerivAt

lemma W_eq {x : E} (hx : x ∈ U) : W x = Z x * g x := by
  unfold W g
  have := denom hx
  field_simp
  ring

lemma nzZ : Z ≠ 0 := by
  intro h
  have e : (1 : ℂ) = 0 := DFunLike.congr_fun h (fun _ => 1)
  exact one_ne_zero e

lemma localZ : IsLocalEquation Z U Z := by
  refine ⟨Z.contDiff.contDiffOn, fun x _ => ⟨Iff.rfl, fun _ => ?_⟩⟩
  rw [Z.hasFDerivAt.fderiv]
  exact nzZ

lemma localW : IsLocalEquation Z U W := by
  refine ⟨smoothG.sub contDiffOn_const, fun x hx => ?_⟩
  have hn : g x ≠ 0 := inv_ne_zero (denom hx)
  constructor
  · simp [W_eq hx, hn]
  · intro _
    have h : HasFDerivAt W (g x ^ 2 • Z) x := (dg hx).sub_const 1
    rw [h.fderiv]
    exact smul_ne_zero (pow_ne_zero _ hn) nzZ

def B : ℂ →L[ℝ] Numerator 0 :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap

def form (f : E → ℂ) (x : E) : Numerator 0 := B (f x)

lemma form_apply (f : E → ℂ) (x : E) (v : Fin 0 → E) : form f x v = f x := rfl

lemma dform (f : E → ℂ) (x : E) (v : Fin 1 → E) :
    extDeriv (form f) x v = fderiv ℝ f x (v 0) := by
  change extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y)) x v = _
  rw [extDeriv_constOfIsEmpty]
  rfl

lemma smoothForm {f : E → ℂ} (h : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (form f) U :=
  B.contDiff.comp_contDiffOn h

lemma holoForm {f : E → ℂ} (h : ContDiffOn ℂ ∞ f U) : IsHolomorphicNumerator U (form f) := by
  let C := (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ E ℂ (Fin 0)).toContinuousLinearEquiv
    |>.toContinuousLinearMap
  exact ⟨C ∘ f, C.contDiff.comp_contDiffOn h, fun _ _ _ => rfl⟩

lemma wedge (w f : E → ℂ) (x : E) (v : Fin 1 → E) :
    wedgeAt w (form f) x v = fderiv ℂ w x (v 0) * f x := by
  simp [wedgeAt, form_apply]

def P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
def F : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1

lemma affF : affineValue F = ⇑Z := by
  funext x
  simp only [affineValue, F, MvPolynomial.eval_X]
  rfl

lemma rat (x : E) (v : Fin 1 → E) :
    rationalTop P F 3 x v = 1 / Z x ^ 3 * Z (v 0) := by
  unfold rationalTop
  rw [affF]
  have hp : affineValue P x = 1 := by simp [affineValue, P]
  rw [hp]
  exact congrArg (fun t => 1 / Z x ^ 3 * t)
    (Matrix.det_fin_one (fun i l => v l i : Matrix (Fin 1) (Fin 1) ℂ))

def oneF (_ : E) : ℂ := 1

lemma facZ : Factors Z U 3 (rationalTop P F 3) Z (form oneF) := by
  refine ⟨localZ, smoothForm contDiffOn_const, fun x _ _ v => ?_⟩
  rw [rat, wedge, Z.hasFDerivAt.fderiv]
  unfold oneF
  ring

lemma facW : Factors Z U 3 (rationalTop P F 3) W (form g) := by
  refine ⟨localW, smoothForm (smoothG.restrict_scalars ℝ), fun x hx hz v => ?_⟩
  have hd : HasFDerivAt W (g x ^ 2 • Z) x := (dg hx).sub_const 1
  have hn : g x ≠ 0 := inv_ne_zero (denom hx)
  rw [rat, wedge, hd.fderiv, smul_apply, smul_eq_mul, W_eq hx]
  field_simp

def first : TopForm 0 := fun x v => Z (v 0) * (s x : ℂ) / Z x ^ 2
def second : TopForm 0 := fun x v => (R (v 0) : ℂ) / Z x

lemma smoothS : ContDiff ℝ ∞ s := contDiff_const.add R.contDiff

lemma reduceOne : Reduces Z U 2 (rationalTop P F 3) first true := by
  refine ⟨2, ![⇑Z, W], ![form oneF, form g],
    ![fun x => 1 - 2 * s x, fun x => 2 * s x], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact facZ
    · exact facW
  · intro _ i
    fin_cases i
    · exact holoForm (f := oneF) contDiffOn_const
    · exact holoForm smoothG
  · intro i
    fin_cases i
    · exact (contDiff_const.sub (contDiff_const.mul smoothS)).contDiffOn
    · exact (contDiff_const.mul smoothS).contDiffOn
  · intro x hx
    have hl : 0 < s x := hx.1
    have hu : s x < 1 / 2 := hx.2
    constructor
    · intro i
      fin_cases i
      · change 0 ≤ 1 - 2 * s x
        linarith
      · change 0 ≤ 2 * s x
        linarith
    · rw [Fin.sum_univ_two]
      exact sub_add_cancel _ _
  · intro x hx hz v
    have hn : g x ≠ 0 := inv_ne_zero (denom hx)
    have h0 : fderiv ℝ oneF x = 0 := fderiv_const_apply (1 : ℂ)
    have h1 : fderiv ℝ g x (v 0) = g x ^ 2 * Z (v 0) := by
      rw [((dg hx).restrictScalars ℝ).fderiv]
      rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      dform, h0, zero_apply, zero_div, mul_zero, zero_add,
      h1, W_eq hx, first, Nat.cast_ofNat,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp

def c (x : E) : ℂ := s x

lemma reduceTwo : Reduces Z U 1 first second false := by
  refine ⟨1, fun _ => ⇑Z, fun _ => form c, fun _ _ => 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    refine ⟨localZ, smoothForm ?_, fun x _ _ v => ?_⟩
    · exact (Complex.ofRealCLM.contDiff.comp smoothS).contDiffOn
    · rw [wedge, Z.hasFDerivAt.fderiv]
      rfl
  · simp
  · exact fun _ => contDiffOn_const
  · intro x _
    simp
  · intro x _ _ v
    have hs : HasFDerivAt s R x := R.hasFDerivAt.const_add (1 / 4 : ℝ)
    have hc : HasFDerivAt c (Complex.ofRealCLM.comp R) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hs
    simp only [Fin.sum_univ_one, dform, hc.fderiv, Nat.cast_one, pow_one, one_mul,
      Complex.ofReal_one]
    rfl

lemma point {V : Set E} (hV : IsOpen V) (hp : (0 : E) ∈ V) :
    ∃ x ∈ V, Z x ≠ 0 := by
  have hv : ∀ᶠ x in nhdsWithin (0 : E) ({0} : Set E)ᶜ, x ∈ V :=
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hp)
  have he : ∀ᶠ x in nhdsWithin (0 : E) ({0} : Set E)ᶜ, x ≠ 0 := self_mem_nhdsWithin
  obtain ⟨x, hx, hn⟩ := (hv.and he).exists
  refine ⟨x, hx, fun he => hn ?_⟩
  funext i
  have hi : (i : Fin 1) = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [hi]
  exact he

lemma impossible {V : Set E} (hV : IsOpen V) (hp : (0 : E) ∈ V)
    (w : E → ℂ) (ρ : E → Numerator 0) (h : Factors Z V 1 second w ρ) : False := by
  obtain ⟨x, hx, hz⟩ := point hV hp
  let u : E := fun _ => 1
  have step (a : E) : (R a : ℂ) / Z x =
      fderiv ℂ w x a * ρ x Fin.elim0 / w x := by
    have eq := h.2.2 x hx hz (fun _ => a)
    have ht : Fin.tail (fun _ : Fin 1 => a) = (Fin.elim0 : Fin 0 → E) := Subsingleton.elim _ _
    simpa [second, wedgeAt, Fin.sum_univ_one, ht] using eq
  have he : (R (Complex.I • u) : ℂ) / Z x = Complex.I * ((R u : ℂ) / Z x) := by
    rw [step, step, map_smul, smul_eq_mul]
    ring
  have hu : R u = 1 := Complex.one_re
  have hi : R (Complex.I • u) = 0 := by
    change (Complex.I * 1).re = 0
    simp
  rw [hi, hu, Complex.ofReal_zero, zero_div, Complex.ofReal_one] at he
  exact (mul_ne_zero Complex.I_ne_zero (div_ne_zero one_ne_zero hz)) he.symm

end PoleExample

open PoleExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449916.main) := by
  intro h
  have reg : ∀ z : Fin 2 → ℂ, z ≠ 0 → MvPolynomial.eval z F = 0 →
      ∃ i, MvPolynomial.eval z (MvPolynomial.pderiv i F) ≠ 0 := by
    intro z _ _
    exact ⟨1, by simp [F, MvPolynomial.pderiv_X_self]⟩
  have h' := h 0 0 1 1 (by decide) rfl P F
    (MvPolynomial.isHomogeneous_X ℂ 0) (MvPolynomial.isHomogeneous_X ℂ 1) reg U 0 openU memU
  rw [affF] at h'
  obtain ⟨V, w, ρ, hV, hp, _, hf⟩ := h' (map_zero Z) first second reduceOne reduceTwo
  exact impossible hV hp w ρ hf

end
