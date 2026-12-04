import OMAStatements.S_mo_334968
open OMA.S_mo_334968
open scoped Manifold
open Set Topology Filter

abbrev V := EuclideanSpace ℝ (Fin 3)
def punct : TopologicalSpace.Opens V := ⟨{x | x ≠ 0}, isClosed_singleton.isOpen_compl⟩
abbrev M3 := ↥punct
noncomputable def flow (t : ℝ) (x : M3) : M3 :=
  ⟨Real.exp t • (x : V), smul_ne_zero (Real.exp_ne_zero _) x.property⟩

lemma chart3 (x y : M3) : extChartAt 𝓘(ℝ, V) x y = (y : V) := rfl
lemma chart_symm3 (x : M3) {y : V} (hy : y ∈ (extChartAt 𝓘(ℝ,V) x).target) :
    ((extChartAt 𝓘(ℝ,V) x).symm y : V) = y :=
  (extChartAt 𝓘(ℝ,V) x).right_inv hy

lemma flow_smooth : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ⊤
    (fun p : ℝ × M3 => flow p.1 p.2) := by
  rw [contMDiff_iff]
  constructor
  · apply Continuous.subtype_mk
    exact (Real.continuous_exp.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)
  · intro x y
    have hc : ContDiff ℝ ⊤ (fun p : ℝ × V => Real.exp p.1 • p.2) :=
      (Real.contDiff_exp.comp contDiff_fst).smul contDiff_snd
    apply hc.contDiffOn.congr
    intro p hp
    rw [Function.comp_apply, Function.comp_apply, chart3]
    change Real.exp _ • _ = Real.exp p.1 • p.2
    rw [extChartAt_prod] at hp ⊢
    change Real.exp p.1 • ((extChartAt 𝓘(ℝ,V) x.2).symm p.2 : V) = _
    rw [chart_symm3]
    exact hp.1.2

lemma flow_generator (x : M3) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V) (fun t => flow t x) 0 1 = (x : V) := by
  have hh := (Real.hasDerivAt_exp (0 : ℝ)).smul_const (x : V)
  have h : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) (fun t => flow t x) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (x : V)) := by
    refine ⟨?_, ?_⟩
    · exact (Real.continuous_exp.smul continuous_const).subtype_mk _ |>.continuousAt
    · change HasFDerivWithinAt (fun t : ℝ => Real.exp t • (x : V))
        (ContinuousLinearMap.toSpanSingleton ℝ (x : V)) _ 0
      simpa using hh.hasFDerivAt
  rw [h.mfderiv]
  change (1 : ℝ) • (x : V) = _
  simp

noncomputable def ratio (p : M3 × M3) : ℝ := ‖(p.1 : V)‖ / ‖(p.2 : V)‖

lemma ratio_pos (p : M3 × M3) : 0 < ratio p :=
  div_pos (norm_pos_iff.mpr p.1.property) (norm_pos_iff.mpr p.2.property)

lemma ratio_cont : Continuous ratio :=
  (continuous_subtype_val.comp continuous_fst).norm.div
    (continuous_subtype_val.comp continuous_snd).norm (fun p => norm_ne_zero_iff.mpr p.2.property)

lemma flow_proper : IsProperMap (fun p : ℝ × M3 => (flow p.1 p.2, p.2)) := by
  let inv : M3 × M3 → ℝ × M3 := fun p => (Real.log (ratio p), p.2)
  have hinv : Continuous inv := (ratio_cont.log (fun p => (ratio_pos p).ne')).prodMk continuous_snd
  have eqratio (t : ℝ) (x : M3) : ratio (flow t x, x) = Real.exp t := by
    simp [ratio, flow, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le,
      norm_ne_zero_iff.mpr x.property]
  have hl : Function.LeftInverse inv (fun p : ℝ × M3 => (flow p.1 p.2, p.2)) := by
    rintro ⟨t,x⟩
    simp [inv, eqratio]
  have hc : Continuous (fun p : ℝ × M3 => (flow p.1 p.2, p.2)) :=
    flow_smooth.continuous.prodMk continuous_snd
  apply (IsClosedEmbedding.mk (IsEmbedding.of_leftInverse hl hinv hc) ?_).isProperMap
  have hr : Set.range (fun p : ℝ × M3 => (flow p.1 p.2, p.2)) =
      {p : M3 × M3 | (p.1 : V) = ratio p • (p.2 : V)} := by
    ext p
    constructor
    · rintro ⟨⟨t,x⟩, rfl⟩
      change Real.exp t • (x : V) = ratio (flow t x, x) • (x : V)
      rw [eqratio]
    · intro hp
      refine ⟨inv p, Prod.ext (Subtype.ext ?_) rfl⟩
      change Real.exp (Real.log (ratio p)) • (p.2 : V) = (p.1 : V)
      rw [Real.exp_log (ratio_pos p)]
      exact hp.symm
  rw [hr]
  exact isClosed_eq (continuous_subtype_val.comp continuous_fst)
    (ratio_cont.smul (continuous_subtype_val.comp continuous_snd))

lemma proper3 : IsProperSmoothFlow (n := 3) flow := by
  refine ⟨flow_smooth, ?_, ?_, flow_proper, ?_⟩
  · intro x
    apply Subtype.ext
    simp [flow]
  · intro s t x
    apply Subtype.ext
    simp [flow, Real.exp_add, mul_smul]
  · intro x
    rw [flow_generator]
    exact x.property

lemma exp_four (t : ℝ) : Circle.exp (4 * t) = Circle.exp t ^ 4 := by
  rw [show 4 * t = (t + t) + (t + t) by ring]
  simp [Circle.exp_add, pow_succ, mul_assoc]

lemma circle_obstruction (F G : C(ℂ, Circle))
    (h : ∀ t : ℝ, G (Circle.exp t : Circle) =
      Circle.exp (4*t) * (F (Circle.exp t : Circle))⁻¹) : False := by
  obtain ⟨f, hf, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 _ (Circle.exp_arg (F 0))
  obtain ⟨g, hg, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G 0 _ (Circle.exp_arg (G 0))
  let p : C(ℝ, Circle) := ⟨Circle.exp ∘ (fun t : ℝ => 4*t), Circle.isCoveringMap_exp.continuous.comp (by fun_prop)⟩
  let a : C(ℝ, ℝ) := ⟨fun t => g (Circle.exp t : Circle) + f (Circle.exp t : Circle),
    (g.continuous.comp (continuous_subtype_val.comp Circle.isCoveringMap_exp.continuous)).add
      (f.continuous.comp (continuous_subtype_val.comp Circle.isCoveringMap_exp.continuous))⟩
  have ha (t : ℝ) : Circle.exp (a t) = p t := by
    change Circle.exp (g _ + f _) = _
    have hG : Circle.exp (g (Circle.exp t : Circle)) = G (Circle.exp t : Circle) := congrFun hg.2 _
    have hF : Circle.exp (f (Circle.exp t : Circle)) = F (Circle.exp t : Circle) := congrFun hf.2 _
    rw [Circle.exp_add, hG, hF, h]
    simp [p, mul_assoc]
  let b : C(ℝ, ℝ) := ⟨fun t => 4*t + a 0, by fun_prop⟩
  have hb (t : ℝ) : Circle.exp (b t) = p t := by
    change Circle.exp (4*t + a 0) = _
    rw [Circle.exp_add, ha]
    simp [p, Circle.exp_zero]
  obtain ⟨c, _, hu⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts p 0 (a 0) (ha 0)
  have he : a = b := (hu a ⟨rfl, funext ha⟩).trans
    (hu b ⟨by simp [b], funext hb⟩).symm
  have ht : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
    rw [Circle.exp_zero, Circle.exp_eq_one]
    exact ⟨1, by simp⟩
  have hu' : a (2 * Real.pi) = a 0 := by change g _ + f _ = g _ + f _; rw [ht]
  rw [he] at hu'
  change 4*(2*Real.pi) + a 0 = 4*0 + a 0 at hu'
  linarith [Real.pi_pos]

noncomputable def radial (s : ℝ) (z : ℂ) : V :=
  WithLp.toLp 2 ![2*z.re, 2*z.im, s*(1-Complex.normSq z)]

lemma radial_ne (s : ℝ) (hs : s ≠ 0) (z : ℂ) : radial s z ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : V => v 0) h
  have h1 := congrArg (fun v : V => v 1) h
  have h2 := congrArg (fun v : V => v 2) h
  change 2*z.re = 0 at h0
  change 2*z.im = 0 at h1
  change s*(1-Complex.normSq z) = 0 at h2
  have e0 : z.re = 0 := by linarith
  have e1 : z.im = 0 := by linarith
  simpa [Complex.normSq_apply, e0, e1, hs] using h2

noncomputable def pole (s : ℝ) (hs : s ≠ 0) (z : ℂ) : M3 :=
  ⟨radial s z, radial_ne s hs z⟩

lemma pole_cont (s : ℝ) (hs : s ≠ 0) : Continuous (pole s hs) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.mul Complex.continuous_re
  · exact continuous_const.mul Complex.continuous_im
  · exact continuous_const.mul (continuous_const.sub Complex.continuous_normSq)

noncomputable def planar (v : V) : ℂ := ⟨v 0, v 1⟩

noncomputable def frame (s : ℝ) (z : ℂ) (v : V) : ℂ :=
  planar v - z^2 * star (planar v) - 2*z*((s * v 2 : ℝ) : ℂ)

lemma frame_smul (s : ℝ) (z : ℂ) (r : ℝ) (v : V) :
    frame s z (r • v) = (r : ℂ) * frame s z v := by
  apply Complex.ext <;>
    simp [frame, planar, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring

lemma frame_cont (s : ℝ) {v : ℂ → V} (hv : Continuous v) :
    Continuous (fun z => frame s z (v z)) := by
  have h (i : Fin 3) : Continuous (fun z => v z i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hv
  have hq : Continuous (fun z => planar (v z)) := by
    convert (Complex.continuous_ofReal.comp (h 0)).add
      ((Complex.continuous_ofReal.comp (h 1)).mul (continuous_const (y := Complex.I))) using 1
    funext z
    apply Complex.ext <;> simp [planar, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hc : Continuous (fun z : ℂ => ((s * v z 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (h 2))
  exact (hq.sub ((continuous_id.pow 2).mul (Complex.continuous_conj.comp hq))).sub
    ((continuous_const.mul continuous_id).mul hc)

lemma frame_kernel (s : ℝ) (hs : s*s = 1) (z : ℂ) (v : V)
    (h : frame s z v = 0) : ∃ c : ℝ, v = c • radial s z := by
  let d : ℝ := 1 + Complex.normSq z
  let b : ℝ := 2*z.re*v 0 + 2*z.im*v 1 + s*(1-Complex.normSq z)*v 2
  have hd : d^2 ≠ 0 := pow_ne_zero _ (by dsimp [d]; linarith [Complex.normSq_nonneg z])
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [frame, planar, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at hr hi
  refine ⟨b / d^2, ?_⟩
  ext i
  fin_cases i
  · change v 0 = (b / d^2) * (2*z.re)
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    dsimp [b,d]
    simp only [Complex.normSq_apply]
    linear_combination (1-z.re^2+z.im^2)*hr + (-2*z.re*z.im)*hi
  · change v 1 = (b / d^2) * (2*z.im)
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    dsimp [b,d]
    simp only [Complex.normSq_apply]
    linear_combination (-2*z.re*z.im)*hr + (1+z.re^2-z.im^2)*hi
  · change v 2 = (b / d^2) * (s*(1-Complex.normSq z))
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    dsimp [b,d]
    simp only [Complex.normSq_apply]
    linear_combination (-2*s*z.re)*hr + (-2*s*z.im)*hi +
      (-(1-z.re^2-z.im^2)^2*v 2 - 4*(z.re^2+z.im^2)*v 2)*hs

lemma pole_equator (z : Circle) : pole (-1) (by norm_num) z = pole 1 (by norm_num) z := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [pole, radial, Circle.normSq_coe]

lemma frame_equator (z : Circle) (v : V) :
    frame (-1) z v = -(z : ℂ)^2 * star (frame 1 z v) := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  apply Complex.ext
  · simp [frame, planar, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    linear_combination -((z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im + 1) * (v 0) * h - 2*(z : ℂ).re*(v 2)*h
  · simp [frame, planar, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    linear_combination -((z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im + 1) * (v 1) * h - 2*(z : ℂ).im*(v 2)*h

lemma connected3 : ConnectedSpace M3 := by
  apply isConnected_iff_connectedSpace.mp
  have hh := Submodule.finrank_quotient_add_finrank (⊥ : Submodule ℝ V)
  simp [finrank_euclideanSpace] at hh
  have h : 1 < Module.rank ℝ (V ⧸ (⊥ : Submodule ℝ V)) := by
    rw [← Module.finrank_eq_rank, hh]
    norm_num
  change IsConnected ({0}ᶜ : Set V)
  simpa using (isPathConnected_compl_of_one_lt_codim h).isConnected

lemma noncompact3 : ¬ CompactSpace M3 := by
  intro hc
  have h := (isCompact_univ.image (continuous_subtype_val.norm : Continuous (fun x : M3 => ‖(x : V)‖))).bddAbove
  obtain ⟨b, hb⟩ := h
  let x : M3 := pole 1 one_ne_zero 0
  set r := (|b| + 1) / ‖(x : V)‖ with hr
  have hx : 0 < ‖(x : V)‖ := norm_pos_iff.mpr x.property
  have hrp : 0 < r := div_pos (by positivity) hx
  let y : M3 := ⟨r • (x : V), smul_ne_zero hrp.ne' x.property⟩
  have hy : ‖(y : V)‖ ≤ b := hb ⟨y, mem_univ _, rfl⟩
  change ‖r • (x : V)‖ ≤ b at hy
  rw [norm_smul, Real.norm_of_nonneg hrp.le, hr, div_mul_cancel₀ _ hx.ne'] at hy
  linarith [le_abs_self b]

abbrev T3 := TangentBundle 𝓘(ℝ,V) M3

lemma triv3 (x : M3) (z : T3) :
    trivializationAt V (TangentSpace 𝓘(ℝ,V)) x z = (z.1, z.2) := by
  rw [TangentBundle.trivializationAt_apply]
  change (_, (fderivWithin ℝ (extChartAt 𝓘(ℝ,V) x ∘ (extChartAt 𝓘(ℝ,V) z.1).symm)
    (range 𝓘(ℝ,V)) (z.1 : V)) z.2) = _
  have he : (extChartAt 𝓘(ℝ,V) x ∘ (extChartAt 𝓘(ℝ,V) z.1).symm) =ᶠ[𝓝 (z.1 : V)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ,V)) z.1] with y hy
    exact chart_symm3 z.1 hy
  have hd := (hasFDerivAt_id (𝕜 := ℝ) (z.1 : V)).congr_of_eventuallyEq he
  rw [show range 𝓘(ℝ,V) = univ by simp, fderivWithin_univ, hd.fderiv]
  rfl

lemma const_tangent (v : V) : Continuous (fun x : M3 => (⟨x,v⟩ : T3)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace V]
  simp only [triv3]
  exact ⟨continuousAt_id, continuousAt_const⟩

lemma tangent_snd : Continuous (fun x : T3 => (id (α := V)) x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := (FiberBundle.continuousAt_totalSpace V (fun y : T3 => y) (x₀ := x)).mp continuousAt_id
  have hh := h.2
  simp only [triv3] at hh
  exact hh

lemma project_cont {P : M3 → V →L[ℝ] V}
    (h : Continuous (fun p : T3 => (⟨p.1, P p.1 p.2⟩ : T3))) (v : V) :
    Continuous (fun x => P x v) :=
  tangent_snd.comp (h.comp (const_tangent v))

lemma range_le (A B D : V →L[ℝ] V) (x u : V) (hx : x ≠ 0) (hu : u ≠ 0)
    (hAx : A x = 0) (hAu : A u = 0)
    (hBx : B x = x) (hBu : B u = 0)
    (hDx : D x = 0) (hDu : D u = u) :
    Module.finrank ℝ (LinearMap.range A.toLinearMap) ≤ 1 := by
  let X : LinearMap.ker A.toLinearMap := ⟨x, hAx⟩
  let U : LinearMap.ker A.toLinearMap := ⟨u, hAu⟩
  have hi : LinearIndependent ℝ ![X,U] := LinearIndependent.pair_iff.mpr (by
    intro a b h
    have hh : a • x + b • u = 0 := congrArg Subtype.val h
    have hb := congrArg B hh
    have hd := congrArg D hh
    simp [map_add, map_smul, hBx, hBu, hx] at hb
    simp [map_add, map_smul, hDx, hDu, hu] at hd
    exact ⟨hb,hd⟩)
  have hk := hi.fintype_card_le_finrank
  have hn := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
  simp [finrank_euclideanSpace] at hk hn
  omega

lemma cols (A : V →L[ℝ] V) (h : ∃ v, A v ≠ 0) :
    ∃ k : Fin 3, A (EuclideanSpace.basisFun (Fin 3) ℝ k) ≠ 0 := by
  classical
  by_contra! hh
  obtain ⟨v,hv⟩ := h
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he := b.sum_repr v
  apply hv
  rw [← he, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul, show A (b i) = 0 from hh i, smul_zero]

lemma proportional (A : V →L[ℝ] V) (h : Module.finrank ℝ (LinearMap.range A.toLinearMap) ≤ 1)
    (v : V) (hv : A v ≠ 0) (w : V) : ∃ c : ℝ, A w = c • A v := by
  obtain ⟨r, hr⟩ := finrank_le_one_iff.mp h
  obtain ⟨a, ha⟩ := hr ⟨A v, ⟨v,rfl⟩⟩
  obtain ⟨b, hb⟩ := hr ⟨A w, ⟨w,rfl⟩⟩
  have ha' : a • (r : V) = A v := congrArg Subtype.val ha
  have hb' : b • (r : V) = A w := congrArg Subtype.val hb
  have hna : a ≠ 0 := by
    rintro rfl
    exact hv (by simpa using ha'.symm)
  refine ⟨b / a, ?_⟩
  rw [← ha', ← hb', smul_smul, div_mul_cancel₀ _ hna]

noncomputable def squareSum (w : Fin 3 → ℂ) : ℂ := ∑ i, w i ^ 2

lemma sum_ne (w : Fin 3 → ℂ) (k : Fin 3) (hk : w k ≠ 0)
    (h : ∀ i, ∃ a : ℝ, w i = (a : ℂ) * w k) : squareSum w ≠ 0 := by
  classical
  choose a ha using h
  have han : a k ≠ 0 := by
    intro hh
    apply hk
    simpa [hh] using ha k
  have hp : 0 < ∑ i, (a i)^2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero han⟩
  have he : squareSum w = (↑(∑ i, (a i)^2) : ℂ) * w k ^ 2 := by
    unfold squareSum
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ha i, mul_pow]
  rw [he]
  exact mul_ne_zero (by exact_mod_cast hp.ne') (pow_ne_zero _ hk)

noncomputable def toCircle (w : ℂ) (h : w ≠ 0) : Circle := by
  refine ⟨w / (‖w‖ : ℂ), ?_⟩
  change w / (‖w‖ : ℂ) ∈ Metric.sphere 0 1
  rw [mem_sphere_zero_iff_norm]
  simp [norm_div, abs_of_nonneg (norm_nonneg w), norm_ne_zero_iff.mpr h]

lemma toCircle_cont {w : ℂ → ℂ} (h : ∀ z, w z ≠ 0) (hw : Continuous w) :
    Continuous (fun z => toCircle (w z) (h z)) := by
  apply Continuous.subtype_mk
  exact hw.div (Complex.continuous_ofReal.comp hw.norm) (fun z => by
    exact_mod_cast norm_ne_zero_iff.mpr (h z))

lemma no_projection (A : M3 → V →L[ℝ] V)
    (hc : ∀ v, Continuous (fun x => A x v))
    (hA : ∀ x, ∃ v, A x v ≠ 0)
    (hI : ∀ x v, A x (A x v) = A x v)
    (hK : ∀ x, A x (x : V) = 0)
    (hR : ∀ x, Module.finrank ℝ (LinearMap.range (A x).toLinearMap) ≤ 1) : False := by
  let w (s : ℝ) (hs : s ≠ 0) (z : ℂ) (i : Fin 3) : ℂ :=
    frame s z (A (pole s hs z) (EuclideanSpace.basisFun (Fin 3) ℝ i))
  have hw (s : ℝ) (hs : s ≠ 0) (hss : s*s = 1) (z : ℂ) :
      squareSum (w s hs z) ≠ 0 := by
    let x := pole s hs z
    obtain ⟨k, hk⟩ := cols (A x) (hA x)
    refine sum_ne _ k ?_ ?_
    · intro he
      let v := A x (EuclideanSpace.basisFun (Fin 3) ℝ k)
      obtain ⟨c, hcv⟩ := frame_kernel s hss z v he
      apply hk
      change v = 0
      calc
        v = A x v := (hI x _).symm
        _ = 0 := by rw [hcv, map_smul, show A x (radial s z) = 0 from hK x, smul_zero]
    · intro i
      obtain ⟨r, hr⟩ := proportional _ (hR x) _ hk (EuclideanSpace.basisFun (Fin 3) ℝ i)
      refine ⟨r, ?_⟩
      change frame s z (A x _) = _ * frame s z (A x _)
      rw [hr, frame_smul]
  have hwc (s : ℝ) (hs : s ≠ 0) : Continuous (fun z => squareSum (w s hs z)) := by
    unfold squareSum
    exact continuous_finset_sum _ (fun i _ =>
      (frame_cont s ((hc (EuclideanSpace.basisFun (Fin 3) ℝ i)).comp (pole_cont s hs))).pow 2)
  let hp : (1 : ℝ) ≠ 0 := by norm_num
  let hm : (-1 : ℝ) ≠ 0 := by norm_num
  let F : C(ℂ, Circle) := ⟨fun z => toCircle _ (hw 1 hp (by norm_num) z),
    toCircle_cont _ (hwc 1 hp)⟩
  let G : C(ℂ, Circle) := ⟨fun z => toCircle _ (hw (-1) hm (by norm_num) z),
    toCircle_cont _ (hwc (-1) hm)⟩
  apply circle_obstruction F G
  intro t
  let z := Circle.exp t
  have he (i : Fin 3) : w (-1) hm z i = -(z : ℂ)^2 * star (w 1 hp z i) := by
    dsimp [w]
    rw [pole_equator]
    exact frame_equator z _
  have hs : squareSum (w (-1) hm z) = (z : ℂ)^4 * star (squareSum (w 1 hp z)) := by
    simp only [squareSum, he, mul_pow, neg_sq, ← pow_mul, map_sum, map_pow, Finset.mul_sum]
    norm_num
    rw [Finset.mul_sum]
  have hn : ‖squareSum (w (-1) hm z)‖ = ‖squareSum (w 1 hp z)‖ := by
    rw [hs, norm_mul, norm_pow, Circle.norm_coe]
    simp
  rw [exp_four]
  apply Subtype.ext
  rw [Circle.coe_mul, Circle.coe_pow, Circle.coe_inv_eq_conj]
  change squareSum (w (-1) hm z) / (‖squareSum (w (-1) hm z)‖ : ℂ) =
    (z : ℂ)^4 * star (squareSum (w 1 hp z) / (‖squareSum (w 1 hp z)‖ : ℂ))
  rw [hn, hs]
  simp [div_eq_mul_inv, mul_assoc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334968.main) := by
  intro h
  letI : ConnectedSpace M3 := connected3
  obtain ⟨g, _, han⟩ := h 3 (by decide) M3 noncompact3 flow proper3
  obtain ⟨B,A,D,_,hAc,_,_,hI,hO,hB,hA,hD,_⟩ := han
  have hspan (x : M3) : LinearMap.range (B x).toLinearMap = Submodule.span ℝ {(x : V)} := by
    exact (hB x).trans
      (congrArg (fun y : V => Submodule.span ℝ ({y} : Set V)) (flow_generator x))
  have hfix (x : M3) : B x (x : V) = (x : V) := by
    have hx : (x : V) ∈ LinearMap.range (B x).toLinearMap := by
      have hh : (x : V) ∈ Submodule.span ℝ ({(x : V)} : Set V) :=
        Submodule.subset_span (by simp)
      exact (hspan x).symm ▸ hh
    obtain ⟨y,hy⟩ := hx
    change B x y = (x : V) at hy
    rw [← hy]
    exact (hI x y).1
  have hK (x : M3) : A x (x : V) = 0 := by
    have hh := (hO x (x : V)).2.2.1
    rwa [hfix] at hh
  refine no_projection A (project_cont hAc) hA (fun x v => (hI x v).2.1) hK ?_
  intro x
  obtain ⟨v,hv⟩ := hD x
  refine range_le (A x) (B x) (D x) (x : V) (D x v) x.property hv (hK x)
    (hO x v).2.2.2.1 (hfix x) (hO x v).2.1 ?_ (hI x v).2.2
  have hh := (hO x (x : V)).2.2.2.2.1
  rwa [hfix] at hh
