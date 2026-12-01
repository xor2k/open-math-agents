import OMAStatements.S_mo_462304

/-!
The holomorphic metric on `(ℂˣ)² × ℂ²` is the sum of the squares of
`dz₀ / z₀`, `dz₁ / z₁`, `dz₂`, and `dz₃`. The slice `z₁ = conj z₀` with
real `z₂` and `z₃` has periodic time given by the argument of `z₀`.
The slice with positive `z₀` and `z₁` and real `z₂` and `z₃` is Riemannian.

Periodizing flat time is the gluing construction suggested in MathOverflow answer 462046.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open OMA.S_mo_462304

noncomputable section

namespace WickCylinder

private abbrev V := E ℝ 4
private abbrev W := E ℂ 4
private abbrev coord {K : Type} [NontriviallyNormedField K] (i : Fin 4) : E K 4 →L[K] K :=
  ContinuousLinearMap.proj i

private def plane : V →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (coord 0) + Complex.I • Complex.ofRealCLM.comp (coord 1)

@[simp] private lemma plane_re (x : V) : (plane x).re = x 0 := by
  simp [plane, smul_eq_mul, Complex.mul_re]

@[simp] private lemma plane_im (x : V) : (plane x).im = x 1 := by
  simp [plane, smul_eq_mul, Complex.mul_im]

private def pack (z : ℂ) (u v : ℝ) : V := ![z.re, z.im, u, v]

@[simp] private lemma pack_two (z : ℂ) (u v : ℝ) : pack z u v 2 = u := rfl
@[simp] private lemma pack_three (z : ℂ) (u v : ℝ) : pack z u v 3 = v := rfl

@[simp] private lemma plane_pack (z : ℂ) (u v : ℝ) : plane (pack z u v) = z := by
  apply Complex.ext <;> simp [pack]

@[simp] private lemma pack_plane (x : V) : pack (plane x) (x 2) (x 3) = x := by
  ext i
  fin_cases i <;> simp [pack]

private def punctured : Opens V :=
  ⟨{x | plane x ≠ 0}, isOpen_ne_fun plane.continuous continuous_const⟩

private def positive : Opens V :=
  ⟨{x | 0 < x 0 ∧ 0 < x 1},
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))⟩

private def ambient : Opens W :=
  ⟨{x | x 0 ≠ 0 ∧ x 1 ≠ 0},
    (isOpen_ne_fun (continuous_apply 0) continuous_const).inter
      (isOpen_ne_fun (continuous_apply 1) continuous_const)⟩

private lemma punctured_connected : IsConnected (punctured : Set V) := by
  let f : ℂ × ℝ × ℝ → V := fun x => pack (Complex.exp x.1) x.2.1 x.2.2
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp (Complex.continuous_exp.comp continuous_fst)
    · exact Complex.continuous_im.comp (Complex.continuous_exp.comp continuous_fst)
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  convert isConnected_range hf using 1
  ext x
  constructor
  · intro hx
    exact ⟨(Complex.log (plane x), x 2, x 3), by simp [f, Complex.exp_log hx]⟩
  · rintro ⟨y, rfl⟩
    change plane (f y) ≠ 0
    simp [f]

private lemma two_coords {D : Type*} (s : Set D) :
    ({x : Fin 4 → D | x 0 ∈ s ∧ x 1 ∈ s}) =
      Set.pi univ (fun i => if i = 0 ∨ i = 1 then s else univ) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]
  constructor
  · rintro ⟨h0, h1⟩ i
    by_cases h : i = 0 ∨ i = 1
    · rcases h with rfl | rfl <;> simp_all
    · simp [h]
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩

private lemma two_coords_connected {D : Type*} [TopologicalSpace D] [ConnectedSpace D]
    {s : Set D} (hs : IsConnected s) : IsConnected {x : Fin 4 → D | x 0 ∈ s ∧ x 1 ∈ s} := by
  rw [two_coords, isConnected_univ_pi]
  intro i
  split_ifs
  · exact hs
  · exact isConnected_univ

private lemma positive_connected : IsConnected (positive : Set V) :=
  two_coords_connected (isConnected_Ioi (a := (0 : ℝ)))

private lemma ambient_connected : IsConnected (ambient : Set W) :=
  two_coords_connected (s := ({0} : Set ℂ)ᶜ)
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0)

private abbrev openMfd {K : Type} [NontriviallyNormedField K] [SecondCountableTopology K] (k : ℕ∞ω)
    (U : Opens (E K 4)) (h : IsConnected (U : Set (E K 4))) : Mfd K 4 k where
  X := U
  top := inferInstance
  charts := inferInstance
  reg := inferInstance
  sep := inferInstance
  count := inferInstance
  conn := isConnected_iff_connectedSpace.mp h

private abbrev P : R4 := openMfd ∞ punctured punctured_connected
private abbrev Q : R4 := openMfd ∞ positive positive_connected
private abbrev A : C4 := openMfd ω ambient ambient_connected

section OpenCharts

variable {K F G : Type} [NontriviallyNormedField K]
  [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup G] [NormedSpace K G]

private lemma open_chart_target {U : Opens F} (p : U) : (chartAt F p).target = (U : Set F) := by
  rw [← OpenPartialHomeomorph.image_source_eq_target]
  change Subtype.val '' (chartAt F p).source = _
  have hs : (chartAt F p).source = univ := by
    rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source, chartAt_self_eq]
    simp
  rw [hs, image_univ, Subtype.range_coe]

private lemma open_chart_symm {U : Opens F} (p : U) {x : F}
    (hx : x ∈ (chartAt F p).target) : ((chartAt F p).symm x : F) = x :=
  (chartAt F p).right_inv hx

private lemma hasMFDerivAt_openTarget {U : Opens G} {f : F → U} {x : F} {L : F →L[K] G}
    (h : HasFDerivAt (fun t => (f t : G)) L x) : HasMFDerivAt 𝓘(K, F) 𝓘(K, G) f x L := by
  refine ⟨?_, ?_⟩
  · exact IsInducing.subtypeVal.continuousAt_iff.mpr h.continuousAt
  · exact h.hasFDerivWithinAt

private lemma hasMFDerivAt_openMap {U : Opens F} {Z : Opens G} {f : U → Z}
    {g : F → G} {x : U} {L : F →L[K] G} (hg : HasFDerivAt g L x)
    (hf : ∀ y : U, (f y : G) = g y) : HasMFDerivAt 𝓘(K, F) 𝓘(K, G) f x L := by
  refine ⟨?_, ?_⟩
  · apply IsInducing.subtypeVal.continuousAt_iff.mpr
    change ContinuousAt (fun y : U => (f y : G)) x
    simp only [hf]
    exact hg.continuousAt.comp continuous_subtype_val.continuousAt
  · have he : writtenInExtChartAt 𝓘(K, F) 𝓘(K, G) x f =ᶠ[𝓝 (x : F)] g := by
      filter_upwards [U.isOpen.mem_nhds x.property] with y hy
      change (f ((chartAt F x).symm y) : G) = g y
      rw [hf, open_chart_symm x ((open_chart_target x).symm ▸ hy)]
    exact (hg.congr_of_eventuallyEq he).hasFDerivWithinAt

private lemma open_chart_mfderiv {U : Opens F} (p : U) {x : F}
    (hx : x ∈ (chartAt F p).target) :
    mfderiv 𝓘(K, F) 𝓘(K, F) (chartAt F p).symm x = ContinuousLinearMap.id K F := by
  apply HasMFDerivAt.mfderiv
  apply hasMFDerivAt_openTarget
  apply (hasFDerivAt_id x).congr_of_eventuallyEq
  filter_upwards [(chartAt F p).open_target.mem_nhds hx] with y hy
  exact open_chart_symm p hy

private def openMetric {K : Type} [NontriviallyNormedField K] [SecondCountableTopology K] {k : ℕ∞ω}
    {U : Opens (E K 4)} {hU : IsConnected (U : Set (E K 4))}
    (g : E K 4 → E K 4 →L[K] E K 4 →L[K] K)
    (symm : ∀ x v w, g x v w = g x w v)
    (nd : ∀ x ∈ U, ∀ v, (∀ w, g x v w = 0) → v = 0)
    (reg : ∀ v w, ContDiffOn K k (fun x => g x v w) U) : Metric (openMfd k U hU) where
  g x := g x
  symm x := symm x
  nd x := nd x x.property
  regular p v w := by
    have h := reg v w
    rw [← open_chart_target p] at h
    refine h.congr fun x hx => ?_
    change g (↑((chartAt (E K 4) p).symm x)) _ _ = g x v w
    rw [open_chart_mfderiv p hx, open_chart_symm p hx]
    rfl

end OpenCharts

private def fourForm {K : Type} [NontriviallyNormedField K] (a b : K)
    (f g : E K 4 →L[K] K) : E K 4 →L[K] E K 4 →L[K] K :=
  a • f.smulRight f + b • g.smulRight g + (coord 2).smulRight (coord 2) +
    (coord 3).smulRight (coord 3)

private lemma fourForm_apply {K : Type} [NontriviallyNormedField K] (a b : K)
    (f g : E K 4 →L[K] K) (v w : E K 4) :
    fourForm a b f g v w = a * (f v * f w) + b * (g v * g w) + v 2 * w 2 + v 3 * w 3 := by
  simp [fourForm, smulRight_apply, smul_eq_mul]

private def diagonal {K : Type} [NontriviallyNormedField K] (x : E K 4) :
    E K 4 →L[K] E K 4 →L[K] K :=
  fourForm 1 1 ((x 0)⁻¹ • coord 0) ((x 1)⁻¹ • coord 1)

private lemma diagonal_apply {K : Type} [NontriviallyNormedField K] (x v w : E K 4) :
    diagonal x v w = v 0 / x 0 * (w 0 / x 0) + v 1 / x 1 * (w 1 / x 1) +
      v 2 * w 2 + v 3 * w 3 := by
  simp [diagonal, fourForm_apply, smul_eq_mul, div_eq_inv_mul]

private lemma diagonal_symm {K : Type} [NontriviallyNormedField K] (x v w : E K 4) :
    diagonal x v w = diagonal x w v := by
  simp only [diagonal_apply, mul_comm]

private lemma diagonal_nd {K : Type} [NontriviallyNormedField K] (x v : E K 4)
    (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h : ∀ w, diagonal x v w = 0) : v = 0 := by
  funext i
  have hi := h (Pi.single i (1 : K))
  fin_cases i <;> simpa [diagonal_apply, Pi.single_apply, h0, h1] using hi

private lemma diagonal_reg {K : Type} [NontriviallyNormedField K] {k : ℕ∞ω}
    {U : Set (E K 4)} (h0 : ∀ x ∈ U, x 0 ≠ 0) (h1 : ∀ x ∈ U, x 1 ≠ 0)
    (v w : E K 4) : ContDiffOn K k (fun x : E K 4 => diagonal x v w) U := by
  have hc (i : Fin 4) : ContDiffOn K k (fun x : E K 4 => x i) U :=
    (coord (K := K) i).contDiff.contDiffOn
  have d0 (c : K) : ContDiffOn K k (fun x : E K 4 => c / x 0) U :=
    contDiffOn_const.div (hc 0) h0
  have d1 (c : K) : ContDiffOn K k (fun x : E K 4 => c / x 1) U :=
    contDiffOn_const.div (hc 1) h1
  simpa only [diagonal_apply] using
    ((((d0 (v 0)).mul (d0 (w 0))).add ((d1 (v 1)).mul (d1 (w 1)))).add
      (contDiffOn_const (c := v 2 * w 2))).add (contDiffOn_const (c := v 3 * w 3))

private def holomorphicMetric : Metric A :=
  openMetric diagonal diagonal_symm
    (fun x hx v h => diagonal_nd x v hx.1 hx.2 h)
    (diagonal_reg (fun _ hx => hx.1) (fun _ hx => hx.2))

private def euclideanMetric : Metric Q :=
  openMetric diagonal diagonal_symm
    (fun x hx v h => diagonal_nd x v (ne_of_gt hx.1) (ne_of_gt hx.2) h)
    (diagonal_reg (fun _ hx => ne_of_gt hx.1) (fun _ hx => ne_of_gt hx.2))

private lemma euclidean_pos (x : Q.X) (v : V) (hv : v ≠ 0) :
    0 < euclideanMetric.g x v v := by
  change 0 < diagonal (x : V) v v
  rw [diagonal_apply]
  have h0 : (x : V) 0 ≠ 0 := ne_of_gt x.property.1
  have h1 : (x : V) 1 ≠ 0 := ne_of_gt x.property.2
  by_contra! h
  apply hv
  funext i
  have h₀ : v 0 / (x : V) 0 = 0 := by
    nlinarith [sq_nonneg (v 0 / (x : V) 0), sq_nonneg (v 1 / (x : V) 1),
      sq_nonneg (v 2), sq_nonneg (v 3)]
  have h₁ : v 1 / (x : V) 1 = 0 := by
    nlinarith [sq_nonneg (v 0 / (x : V) 0), sq_nonneg (v 1 / (x : V) 1),
      sq_nonneg (v 2), sq_nonneg (v 3)]
  have h₂ : v 2 = 0 := by
    nlinarith [sq_nonneg (v 0 / (x : V) 0), sq_nonneg (v 1 / (x : V) 1),
      sq_nonneg (v 2), sq_nonneg (v 3)]
  have h₃ : v 3 = 0 := by
    nlinarith [sq_nonneg (v 0 / (x : V) 0), sq_nonneg (v 1 / (x : V) 1),
      sq_nonneg (v 2), sq_nonneg (v 3)]
  fin_cases i
  · simpa [h0] using h₀
  · simpa [h1] using h₁
  · exact h₂
  · exact h₃

private def logDiff (x : V) : V →L[ℝ] ℂ := (plane x)⁻¹ • plane

@[simp] private lemma logDiff_apply (x v : V) : logDiff x v = plane v / plane x := by
  simp [logDiff, smul_eq_mul, div_eq_inv_mul]

private def lorentz (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  fourForm 2 (-2) (Complex.reCLM.comp (logDiff x)) (Complex.imCLM.comp (logDiff x))

private lemma lorentz_apply (x v w : V) :
    lorentz x v w = 2 * ((logDiff x v).re * (logDiff x w).re) -
      2 * ((logDiff x v).im * (logDiff x w).im) + v 2 * w 2 + v 3 * w 3 := by
  simp only [lorentz, fourForm_apply, coe_comp, Function.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, neg_mul, sub_eq_add_neg]

private lemma lorentz_nd (x : V) (hx : plane x ≠ 0) (v : V)
    (h : ∀ w, lorentz x v w = 0) : v = 0 := by
  have hR : (logDiff x v).re = 0 := by
    have hv := h (pack (plane x) 0 0)
    simpa [lorentz_apply, hx] using hv
  have hI : (logDiff x v).im = 0 := by
    have hv := h (pack (Complex.I * plane x) 0 0)
    simpa [lorentz_apply, hx] using hv
  have h₂ : v 2 = 0 := by simpa [lorentz_apply] using h (pack 0 1 0)
  have h₃ : v 3 = 0 := by simpa [lorentz_apply] using h (pack 0 0 1)
  have hz : logDiff x v = 0 := Complex.ext hR hI
  have hv : plane v = 0 := by simpa [hx] using hz
  rw [← pack_plane v, hv, h₂, h₃]
  funext i
  fin_cases i <;> rfl

private lemma lorentz_reg (v w : V) :
    ContDiffOn ℝ ∞ (fun x => lorentz x v w) punctured := by
  have hd (u : V) : ContDiffOn ℝ ∞ (fun x => logDiff x u) punctured := by
    simp only [logDiff_apply, div_eq_mul_inv]
    exact contDiffOn_const.mul (plane.contDiff.contDiffOn.fun_inv (fun _ hx => hx))
  have hr (u : V) := Complex.reCLM.contDiff.comp_contDiffOn (hd u)
  have hi (u : V) := Complex.imCLM.contDiff.comp_contDiffOn (hd u)
  simp only [lorentz_apply]
  exact (((contDiffOn_const.mul ((hr v).mul (hr w))).sub
    (contDiffOn_const.mul ((hi v).mul (hi w)))).add contDiffOn_const).add contDiffOn_const

private def lorentzMetric : Metric P :=
  openMetric lorentz (by intro x v w; simp only [lorentz_apply, mul_comm])
    (fun x hx => lorentz_nd x hx) lorentz_reg

private def rotation (x : V) : V := pack (Complex.I * plane x) 0 0

private lemma rotation_smooth : ContDiff ℝ ∞ rotation := by
  have h : ContDiff ℝ ∞ (fun x : V => Complex.I * plane x) :=
    contDiff_const.mul plane.contDiff
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp h
  · exact Complex.imCLM.contDiff.comp h
  · exact contDiff_const
  · exact contDiff_const

private lemma rotation_section : ContMDiff (I ℝ 4) ((I ℝ 4).prod (I ℝ 4)) ∞
    (fun x : P.X => (⟨x, rotation x⟩ : TangentBundle (I ℝ 4) P.X)) := by
  intro p
  apply (Bundle.contMDiffAt_section (IB := I ℝ 4) (E := (TangentSpace (I ℝ 4) : P.X → Type))
    (s := fun x : P.X => (rotation x : TangentSpace (I ℝ 4) x)) p).2
  have he : (fun x : P.X => (trivializationAt V (TangentSpace (I ℝ 4)) p
      (⟨x, rotation x⟩ : TangentBundle (I ℝ 4) P.X)).2) = fun x : P.X => rotation x := by
    funext x
    rw [TangentBundle.trivializationAt_apply]
    have hc : chartAt V p = chartAt V x := rfl
    rw [hc]
    exact tangentCoordChange_self (I := I ℝ 4) (mem_extChartAt_source x)
  rw [he]
  exact (rotation_smooth.contMDiff.comp contMDiff_subtype_val).contMDiffAt

private lemma lorentz_rotation (x : V) (hx : plane x ≠ 0) (v : V) :
    lorentz x (rotation x) v = -2 * (logDiff x v).im := by
  simp [lorentz_apply, rotation, hx]

private lemma logDiff_rotation (x : V) (hx : plane x ≠ 0) :
    logDiff x (rotation x) = Complex.I := by
  simp [rotation, hx]

private def cylinder : Space where
  P := P
  m := lorentzMetric
  T x := rotation x
  smoothT := rotation_section
  timelike x := by
    change lorentz (x : V) (rotation x) (rotation x) < 0
    rw [lorentz_rotation _ x.property, logDiff_rotation _ x.property]
    norm_num
  spaceLike x v hv horth := by
    change V at v
    change lorentz (x : V) (rotation x) v = 0 at horth
    change 0 < lorentz (x : V) v v
    rw [lorentz_rotation _ x.property] at horth
    have hi : (logDiff x v).im = 0 := by linarith
    by_contra! h
    rw [lorentz_apply, hi] at h
    have hr : (logDiff x v).re = 0 := by
      nlinarith [sq_nonneg (logDiff x v).re, sq_nonneg (v 2), sq_nonneg (v 3)]
    have h₂ : v 2 = 0 := by
      nlinarith [sq_nonneg (logDiff x v).re, sq_nonneg (v 2), sq_nonneg (v 3)]
    have h₃ : v 3 = 0 := by
      nlinarith [sq_nonneg (logDiff x v).re, sq_nonneg (v 2), sq_nonneg (v 3)]
    have hz : logDiff x v = 0 := Complex.ext hr hi
    have hx : plane (x : V) ≠ 0 := x.property
    have hp : plane v = 0 := by simpa [hx] using hz
    apply hv
    rw [← pack_plane v, hp, h₂, h₃]
    funext i
    fin_cases i <;> rfl

private def leftLin : V →L[ℝ] W :=
  ContinuousLinearMap.pi ![plane, Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.comp
    plane, Complex.ofRealCLM.comp (coord 2), Complex.ofRealCLM.comp (coord 3)]

@[simp] private lemma leftLin_zero (x : V) : leftLin x 0 = plane x := rfl
@[simp] private lemma leftLin_one (x : V) : leftLin x 1 = conj (plane x) := rfl
@[simp] private lemma leftLin_two (x : V) : leftLin x 2 = (x 2 : ℂ) := rfl
@[simp] private lemma leftLin_three (x : V) : leftLin x 3 = (x 3 : ℂ) := rfl

private def rightLin : V →L[ℝ] W :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (coord i)

@[simp] private lemma rightLin_apply (x : V) (i : Fin 4) : rightLin x i = (x i : ℂ) := rfl

private def leftMap (x : P.X) : A.X :=
  ⟨leftLin x, by
    have hx : plane (x : V) ≠ 0 := x.property
    change leftLin (x : V) 0 ≠ 0 ∧ leftLin (x : V) 1 ≠ 0
    simp [hx]⟩

private def rightMap (x : Q.X) : A.X :=
  ⟨rightLin x, by
    have h0 : (x : V) 0 ≠ 0 := ne_of_gt x.property.1
    have h1 : (x : V) 1 ≠ 0 := ne_of_gt x.property.2
    change rightLin (x : V) 0 ≠ 0 ∧ rightLin (x : V) 1 ≠ 0
    simp [h0, h1]⟩

private lemma leftLin_embedding : IsEmbedding leftLin := by
  let g : W → V := fun x => pack (x 0) (x 2).re (x 3).re
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp (continuous_apply 0)
    · exact Complex.continuous_im.comp (continuous_apply 0)
    · exact Complex.continuous_re.comp (continuous_apply 2)
    · exact Complex.continuous_re.comp (continuous_apply 3)
  have hi : Function.LeftInverse g leftLin := fun x => by simp [g]
  exact hi.isEmbedding hg leftLin.continuous

private lemma rightLin_embedding : IsEmbedding rightLin := by
  let g : W → V := fun x i => (x i).re
  have hg : Continuous g := continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  have hi : Function.LeftInverse g rightLin := fun x => by ext i; simp [g]
  exact hi.isEmbedding hg rightLin.continuous

private lemma openMap_embedding {U : Opens V} {Z : Opens W} (f : U → Z) (L : V →L[ℝ] W)
    (h : ∀ x : U, (f x : W) = L x) (hL : IsEmbedding L) : IsEmbedding f := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  have he : Subtype.val ∘ f = L ∘ Subtype.val := funext h
  rw [he]
  exact hL.comp IsEmbedding.subtypeVal

-- As in mo-343856, smoothness into an open submanifold can be checked after inclusion.
private lemma openMap_smooth {U : Opens V} {Z : Opens W} (f : U → Z) (L : V →L[ℝ] W)
    (h : ∀ x : U, (f x : W) = L x) : ContMDiff (I ℝ 4) IR ∞ f := by
  rw [← ContMDiff.subtypeVal_comp_iff Z f]
  have he : Subtype.val ∘ f = L ∘ Subtype.val := funext h
  rw [he]
  exact L.contDiff.contMDiff.comp contMDiff_subtype_val

private lemma leftMap_deriv (x : P.X) : mfderiv (I ℝ 4) IR leftMap x = leftLin :=
  (hasMFDerivAt_openMap (f := leftMap) (x := x) leftLin.hasFDerivAt (fun _ => rfl)).mfderiv

private lemma rightMap_deriv (x : Q.X) : mfderiv (I ℝ 4) IR rightMap x = rightLin :=
  (hasMFDerivAt_openMap (f := rightMap) (x := x) rightLin.hasFDerivAt (fun _ => rfl)).mfderiv

private def leftSlice : Slice P lorentzMetric A holomorphicMetric where
  f := leftMap
  emb := openMap_embedding leftMap leftLin (fun _ => rfl) leftLin_embedding
  smooth := openMap_smooth leftMap leftLin (fun _ => rfl)
  induced x v w := by
    change V at v w
    dsimp only
    rw [leftMap_deriv]
    change diagonal (leftLin x) (leftLin v) (leftLin w) = (lorentz x v w : ℂ)
    simp only [diagonal_apply, lorentz_apply, logDiff_apply, leftLin_zero, leftLin_one,
      leftLin_two, leftLin_three, ← map_div₀ (starRingEnd ℂ)]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im] <;> ring

private def rightSlice : Slice Q euclideanMetric A holomorphicMetric where
  f := rightMap
  emb := openMap_embedding rightMap rightLin (fun _ => rfl) rightLin_embedding
  smooth := openMap_smooth rightMap rightLin (fun _ => rfl)
  induced x v w := by
    change V at v w
    dsimp only
    rw [rightMap_deriv]
    change diagonal (rightLin x) (rightLin v) (rightLin w) = (diagonal (x : V) v w : ℂ)
    simp only [diagonal_apply, rightLin_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div]

private def wickPair : WickPair cylinder where
  A := A
  realSmoothA := inferInstanceAs (IsManifold IR ∞ ambient)
  h := holomorphicMetric
  Q := Q
  mQ := euclideanMetric
  pos := euclidean_pos
  l := leftSlice
  r := rightSlice

private def p₀ : P.X := ⟨pack 1 0 0, by change plane (pack 1 0 0) ≠ 0; simp⟩

private def q₀ : Q.X :=
  ⟨![1, 1, 0, 0], by change (0 : ℝ) < 1 ∧ (0 : ℝ) < 1; simp⟩

private def swapFirst : Fin 4 → Fin 4 := Equiv.swap 0 1

@[simp] private lemma swapFirst_zero : swapFirst 0 = 1 := by decide
@[simp] private lemma swapFirst_one : swapFirst 1 = 0 := by decide
@[simp] private lemma swapFirst_two : swapFirst 2 = 2 := by decide
@[simp] private lemma swapFirst_three : swapFirst 3 = 3 := by decide

private def conjugation (σ : Fin 4 → Fin 4) : W →ₗ[ℝ] W where
  toFun v i := conj (v (σ i))
  map_add' v w := by
    funext i
    exact map_add conj _ _
  map_smul' c v := by
    funext i
    change conj ((c : ℂ) * v (σ i)) = (c : ℂ) * conj (v (σ i))
    simp

private lemma conjugation_involutive (σ : Fin 4 → Fin 4) (hσ : Function.Involutive σ) :
    Function.Involutive (conjugation σ) := by
  intro v
  funext i
  change conj (conj (v (σ (σ i)))) = v i
  simp [hσ i]

private lemma conjugation_anti (σ : Fin 4 → Fin 4) (v : W) :
    conjugation σ (Complex.I • v) = -Complex.I • conjugation σ v := by
  funext i
  change conj (Complex.I * v (σ i)) = -Complex.I * conj (v (σ i))
  simp

private lemma conjugation_left_fixed (v : W) :
    conjugation swapFirst v = v ↔ v ∈ Set.range leftLin := by
  constructor
  · intro h
    have hv (i : Fin 4) : conj (v (swapFirst i)) = v i := congrFun h i
    refine ⟨pack (v 0) (v 2).re (v 3).re, ?_⟩
    funext i
    fin_cases i
    · simp
    · simpa using hv 1
    · simpa using Complex.conj_eq_iff_re.mp (by simpa using hv 2)
    · simpa using Complex.conj_eq_iff_re.mp (by simpa using hv 3)
  · rintro ⟨x, rfl⟩
    funext i
    change conj (leftLin x (swapFirst i)) = leftLin x i
    fin_cases i <;> simp

private lemma conjugation_right_fixed (v : W) :
    conjugation id v = v ↔ v ∈ Set.range rightLin := by
  constructor
  · intro h
    refine ⟨fun i => (v i).re, ?_⟩
    funext i
    exact Complex.conj_eq_iff_re.mp (congrFun h i)
  · rintro ⟨x, rfl⟩
    funext i
    change conj (rightLin x i) = rightLin x i
    simp

private lemma standard : StandardWickRotation wickPair := by
  refine ⟨p₀, q₀, ?_, conjugation swapFirst, conjugation id, ?_, ?_, ?_⟩
  · change leftMap p₀ = rightMap q₀
    apply Subtype.ext
    change leftLin (pack 1 0 0) = rightLin ![1, 1, 0, 0]
    funext i
    fin_cases i <;> simp
  · change ConjFor (Set.range (mfderiv (I ℝ 4) IR leftMap p₀)) (conjugation swapFirst)
    rw [leftMap_deriv]
    refine ⟨conjugation_involutive _ ?_, conjugation_anti _, conjugation_left_fixed⟩
    intro i
    fin_cases i <;> simp
  · change ConjFor (Set.range (mfderiv (I ℝ 4) IR rightMap q₀)) (conjugation id)
    rw [rightMap_deriv]
    exact ⟨conjugation_involutive _ (fun _ => rfl), conjugation_anti _, conjugation_right_fixed⟩
  · intro v
    rfl

-- In logarithmic coordinates the velocity is constant, and extra turns increase
-- only its time component.
private lemma chronology (p q : P.X) : chronoBefore cylinder p q := by
  have hp : plane (p : V) ≠ 0 := p.property
  have hq : plane (q : V) ≠ 0 := q.property
  let d₂ := (q : V) 2 - (p : V) 2
  let d₃ := (q : V) 3 - (p : V) 3
  let b := Complex.log (plane (q : V) / plane (p : V))
  let R := |b.re| + |d₂| + |d₃|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hπ : 0 < 2 * Real.pi := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + |b.im|) / (2 * Real.pi))
  have hN' := (div_lt_iff₀ hπ).mp hN
  let a : ℂ := b + (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
  have haR : a.re = b.re := by simp [a, Complex.mul_re, Complex.mul_im]
  have haI : a.im = b.im + (N : ℝ) * (2 * Real.pi) := by
    simp [a, Complex.mul_re, Complex.mul_im]
  have hRa : R < a.im := by rw [haI]; linarith [neg_abs_le b.im]
  have ha : 0 < a.im := hR.trans_lt hRa
  have htimelike : 2 * a.re ^ 2 - 2 * a.im ^ 2 + d₂ ^ 2 + d₃ ^ 2 < 0 := by
    rw [haR]
    have hsq := (sq_lt_sq₀ hR ha.le).mpr hRa
    dsimp [R] at hsq
    nlinarith only [hsq, sq_abs b.re, sq_abs d₂, sq_abs d₃, sq_nonneg d₂, sq_nonneg d₃,
      mul_nonneg (abs_nonneg b.re) (abs_nonneg d₂),
      mul_nonneg (abs_nonneg b.re) (abs_nonneg d₃),
      mul_nonneg (abs_nonneg d₂) (abs_nonneg d₃)]
  have hexp : Complex.exp a = plane (q : V) / plane (p : V) := by
    simp [a, b, Complex.exp_add, Complex.exp_log (div_ne_zero hq hp)]
  let z (t : ℝ) : ℂ := plane (p : V) * Complex.exp ((t : ℂ) * a)
  have hz (t : ℝ) : z t ≠ 0 := mul_ne_zero hp (Complex.exp_ne_zero _)
  let c (t : ℝ) : P.X :=
    ⟨pack (z t) ((p : V) 2 + t * d₂) ((p : V) 3 + t * d₃), by
      change plane (pack (z t) _ _) ≠ 0
      simpa only [plane_pack] using hz t⟩
  have hzS : ContDiff ℝ ∞ z :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hzD (t : ℝ) : HasDerivAt z (z t * a) t := by
    simpa [z, mul_assoc] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const a).cexp.const_mul (plane (p : V))
  have hcD (t : ℝ) : HasDerivAt (fun s => (c s : V)) (pack (z t * a) d₂ d₃) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hzD t)
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hzD t)
    · change HasDerivAt (fun s => (p : V) 2 + s * d₂) d₂ t
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const d₂).const_add ((p : V) 2)
    · change HasDerivAt (fun s => (p : V) 3 + s * d₃) d₃ t
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const d₃).const_add ((p : V) 3)
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · apply (ContMDiff.subtypeVal_comp_iff punctured c).mp
    apply ContDiff.contMDiff
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.comp hzS
    · exact Complex.imCLM.contDiff.comp hzS
    · exact contDiff_const.add (contDiff_id.mul contDiff_const)
    · exact contDiff_const.add (contDiff_id.mul contDiff_const)
  · apply Subtype.ext
    change pack (z 0) _ _ = (p : V)
    simp [z]
  · apply Subtype.ext
    change pack (z 1) _ _ = (q : V)
    have hz₁ : z 1 = plane (q : V) := by
      simp only [z, Complex.ofReal_one, one_mul, hexp]
      rw [mul_comm, div_mul_cancel₀ _ hp]
    simp [hz₁, d₂, d₃]
  · intro t _
    have hd : mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) c t 1 = pack (z t * a) d₂ d₃ := by
      rw [(hasMFDerivAt_openTarget (f := c) (hcD t).hasFDerivAt).mfderiv]
      exact toSpanSingleton_apply_one (R₁ := ℝ) (pack (z t * a) d₂ d₃)
    have hlog : logDiff (c t : V) (pack (z t * a) d₂ d₃) = a := by
      change logDiff (pack (z t) _ _) (pack (z t * a) d₂ d₃) = a
      simp [hz t, mul_div_cancel_left₀]
    have hcurve : let v : V := mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) c t 1
        lorentz (c t : V) v v < 0 ∧ lorentz (c t : V) (rotation (c t : V)) v < 0 := by
      dsimp only
      rw [hd]
      constructor
      · simpa only [lorentz_apply, hlog, pack_two, pack_three, pow_two] using htimelike
      · rw [lorentz_rotation _ (c t).property, hlog]
        linarith
    exact hcurve

private lemma not_stronglyCausal : ¬ StronglyCausal cylinder := by
  intro h
  let p₁ : P.X := ⟨pack 1 1 0, by change plane (pack 1 1 0) ≠ 0; simp⟩
  have hne : p₀ ≠ p₁ := by
    intro he
    have hcoord := congrArg (fun x : P.X => (x : V) 2) he
    norm_num [p₀, p₁] at hcoord
  have hp₀ : p₀ ∈ ({p₁}ᶜ : Set P.X) := hne
  obtain ⟨l, r, _, _, hsub⟩ :=
    h p₀ ({p₁}ᶜ) isOpen_compl_singleton hp₀
  have hm := hsub (show p₁ ∈ {x | chronoBefore cylinder l x ∧ chronoBefore cylinder x r} from
    ⟨chronology l p₁, chronology p₁ r⟩)
  exact hm (mem_singleton p₁)

end WickCylinder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462304.main) := by
  intro h
  exact WickCylinder.not_stronglyCausal (h WickCylinder.cylinder
    ⟨WickCylinder.wickPair, WickCylinder.standard⟩)
