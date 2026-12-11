import OMAStatements.S_mo_272031

open Set MeasureTheory Filter Topology
open scoped ContDiff Manifold BigOperators Pointwise

namespace OMA.CutOffProof

open OMA.S_mo_272031

private theorem graph_proper : IsProperMap translationGraph := by
  let r : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
    fun p => (p.1.1 - p.2.1, p.2)
  have hc : Continuous translationGraph := by unfold translationGraph; fun_prop
  have hr : Continuous r := by dsimp [r]; fun_prop
  have hl : Function.LeftInverse r translationGraph := by
    rintro ⟨a, x, y⟩
    simp [r, translationGraph]
  have hclosed : IsClosed (range translationGraph) := by
    have he : range translationGraph =
        {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.2 = p.2.2} := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        rfl
      · intro hp
        refine ⟨r p, Prod.ext (Prod.ext ?_ hp.symm) rfl⟩
        simp [r, translationGraph]
    rw [he]
    exact isClosed_eq (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)
  exact (show IsClosedEmbedding translationGraph from ⟨.of_leftInverse hl hr hc, hclosed⟩).isProperMap

private theorem half_bound (g : ℝ → ℝ) (hg : Differentiable ℝ g) (c : ℝ) (hc : 0 ≤ c)
    (hd : ∀ x ≥ 0, - (c * Real.exp (-x)) ≤ deriv g x)
    (hz : ∀ x, ∃ t ≥ x, g t = 0) :
    ∀ x ≥ 0, g x ≤ c * Real.exp (-x) := by
  have hm : MonotoneOn (fun t => g t - c * Real.exp (-t)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (hg.continuous.sub (by fun_prop)).continuousOn
    · exact (hg.sub (by fun_prop)).differentiableOn
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      have he := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul c
      have he' : HasDerivAt (fun z => g z - c * Real.exp (-z))
          (deriv g t - c * (Real.exp (-t) * -1)) t := (hg t).hasDerivAt.sub he
      rw [he'.deriv]
      have h := hd t ht'
      linarith
  intro x hx
  obtain ⟨t, hxt, ht⟩ := hz x
  have h := hm (show x ∈ Ici 0 from hx) (show t ∈ Ici 0 from hx.trans hxt) hxt
  change g x - c * Real.exp (-x) ≤ g t - c * Real.exp (-t) at h
  rw [ht] at h
  have hp : 0 ≤ c * Real.exp (-t) := by positivity
  linarith

private theorem no_fades : ¬ ∃ f : ℝ × ℝ → ℝ, TranslationCutOff f ∧ GaussianFades f := by
  rintro ⟨f, ⟨hf, hn, _, hs, hi⟩, hfade⟩
  let ε : ℝ := (4 * Real.exp 1)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K, hK, hKf⟩ := hfade ε hε
  obtain ⟨Y, hY⟩ := (hK.image continuous_snd).bddAbove
  let y := Y + 1
  let g : ℝ → ℝ := fun x => f (x, y)
  have hg : Differentiable ℝ g := by
    apply (hf.differentiable (by simp)).comp
    fun_prop
  obtain ⟨L, hL⟩ := ((hs {y} isCompact_singleton).image continuous_fst).bddAbove
  obtain ⟨l, hl⟩ := ((hs {y} isCompact_singleton).image continuous_fst).bddBelow
  have hzero (x : ℝ) (hx : x < l ∨ L < x) : g x = 0 := by
    by_contra hnz
    have hm : x ∈ Prod.fst '' (tsupport f ∩ Prod.snd ⁻¹' {y}) :=
      ⟨(x, y), ⟨subset_closure hnz, rfl⟩, rfl⟩
    exact hx.elim (fun h => (not_lt_of_ge (hl hm)) h) (fun h => (not_lt_of_ge (hL hm)) h)
  let c : ℝ := ε * Real.exp 1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd (x : ℝ) : |deriv g x| ≤ c * Real.exp (-|x|) := by
    have hout : (x,y) ∉ K := fun h =>
      (not_le_of_gt (show Y < y by dsimp [y]; linarith)) (hY ⟨(x,y), h, rfl⟩)
    have hsqrt := hKf x y hout
    have habs : |Real.exp (x ^ 2) * deriv g x| ≤ GaussianDifferentialNorm f x y := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      linarith [sq_nonneg (deriv (fun t : ℝ => f (x,t)) y)]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at habs
    have hmul := le_of_lt (habs.trans_lt hsqrt)
    have hq : -x ^ 2 ≤ 1 - |x| := by
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    calc
      |deriv g x| ≤ ε * Real.exp (- (x ^ 2)) := by
        have h := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (- (x ^ 2))).le
        rw [mul_comm (Real.exp (x ^ 2)), mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one] at h
        exact h
      _ ≤ c * Real.exp (-|x|) := by
        dsimp [c]
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hε.le
  have hpos : ∀ x ≥ 0, g x ≤ c * Real.exp (-x) := by
    apply half_bound g hg c hc
    · intro x hx
      have h := hd x
      rw [abs_of_nonneg hx] at h
      exact (abs_le.mp h).1
    · intro x
      refine ⟨max x (L + 1), le_max_left .., hzero _ (Or.inr ?_)⟩
      exact lt_of_lt_of_le (by linarith) (le_max_right ..)
  have hneg : ∀ x ≥ 0, g (-x) ≤ c * Real.exp (-x) := by
    apply half_bound (fun t => g (-t)) (hg.comp differentiable_neg) c hc
    · intro x hx
      have he : HasDerivAt (fun t => g (-t)) (deriv g (-x) * -1) x :=
        (hg (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
      rw [he.deriv]
      have h := hd (-x)
      rw [abs_neg, abs_of_nonneg hx] at h
      linarith [(abs_le.mp h).2]
    · intro x
      refine ⟨max x (1-l), le_max_left .., hzero _ (Or.inl ?_)⟩
      have := le_max_right x (1-l)
      linarith
  have hbound (x : ℝ) : g x ≤ c * Real.exp (-|x|) := by
    by_cases hx : 0 ≤ x
    · simpa [abs_of_nonneg hx] using hpos x hx
    · have h := hneg (-x) (by linarith)
      simpa [abs_of_neg (lt_of_not_ge hx)] using h
  have hint : (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
    rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]
  have hgi : Integrable g := by
    by_contra h
    have hh : (∫ x, g x) = 1 := hi y
    rw [integral_undef h] at hh
    norm_num at hh
  have hei : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
    by_contra h
    rw [integral_undef h] at hint
    norm_num at hint
  have hmass := integral_mono hgi (hei.const_mul c) hbound
  rw [integral_const_mul, hint, show (∫ x, g x) = 1 from hi y] at hmass
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
  have hcval : c = 1 / 4 := by dsimp [c, ε]; field_simp
  rw [hcval] at hmass
  norm_num at hmass

private theorem orbit_smul {G M : Type} [Group G] [MulAction G M] (a : G) (x : M) : (orbitProjection (G := G)) (a • x) = (orbitProjection (G := G)) x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit x a))

section General

variable {G M E H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ∞ M] [MulAction G M] [ProperSMul G M]
  (μ : Measure G) [Measure.IsHaarMeasure μ] [Measure.InnerRegular μ]

omit [LocallyCompactSpace G] [T2Space M] [SigmaCompactSpace M] [Measure.InnerRegular μ] in
private theorem orbit_integrable (w : M → ℝ) (hw : Continuous w)
    (C : Set M) (hC : IsCompact C) (hsub : Function.support w ⊆ C) (x : M) :
    Integrable (fun g : G => w (g⁻¹ • x)) μ := by
  let act : G → M := fun g => g⁻¹ • x
  have ha : Continuous act := by dsimp [act]; fun_prop
  have hc : IsCompact {g : G | (g • ({x} : Set M) ∩ C).Nonempty} :=
    ProperSMul.isCompact_setOfPred_inter_nonempty isCompact_singleton hC
  apply (hw.comp ha).integrable_of_hasCompactSupport
  apply (hc.image continuous_inv).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hc.image continuous_inv).isClosed
  intro g hg
  refine ⟨g⁻¹, ⟨g⁻¹ • x, ?_, hsub hg⟩, inv_inv g⟩
  exact ⟨x, by simp, rfl⟩

omit [T2Space G] [T2Space M] [SigmaCompactSpace M] in
private theorem right_mass (w : M → ℝ) (hw : Continuous w) (a : G) (x : M) :
    (∫ g : G, w (a⁻¹ • (g⁻¹ • x)) ∂μ) =
      (Measure.modularCharacterFun a : ℝ) * ∫ g : G, w (g⁻¹ • x) ∂μ := by
  let F : G → ℝ := fun g => w (g⁻¹ • x)
  have hF : Continuous F := hw.comp (by fun_prop)
  have hr : Continuous (fun g : G => g * a) := by fun_prop
  calc
    _ = ∫ g : G, F (g * a) ∂μ := by simp [F, mul_smul]
    _ = ∫ g : G, F g ∂Measure.map (fun g : G => g * a) μ :=
      (integral_map hr.measurable.aemeasurable hF.measurable.aestronglyMeasurable).symm
    _ = _ := by
      rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
      change (∫ g : G, F g ∂((↑(Measure.modularCharacterFun a) : ENNReal) • μ)) = _
      rw [integral_smul_measure]
      rfl

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem large_translate (hnc : ¬ IsCompact (univ : Set G))
    (D : Set G) (hD : IsCompact D) :
    ∃ a : G, 1 ≤ Measure.modularCharacterFun a ∧ a ∉ D := by
  by_contra! h
  apply hnc
  have he : D ∪ (fun a : G => a⁻¹) '' D = univ := by
    apply eq_univ_of_forall
    intro a
    by_cases ha : 1 ≤ Measure.modularCharacterFun a
    · exact Or.inl (h a ha)
    · apply Or.inr
      refine ⟨a⁻¹, h _ ?_, inv_inv a⟩
      have hm : Measure.modularCharacterFun a * Measure.modularCharacterFun a⁻¹ = 1 := by
        change Measure.modularCharacter a * Measure.modularCharacter a⁻¹ = 1
        rw [← map_mul, mul_inv_cancel, map_one]
      by_contra! hb
      have hlt : Measure.modularCharacterFun a * Measure.modularCharacterFun a⁻¹ < 1 := calc
        _ ≤ Measure.modularCharacterFun a * 1 := mul_le_mul_of_nonneg_left hb.le (by positivity)
        _ < 1 := by simpa using lt_of_not_ge ha
      exact hlt.ne hm
  rw [← he]
  exact hD.union (hD.image continuous_inv)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem spread (hnc : ¬ IsCompact (univ : Set G))
    (ha : ∀ a : G, ContMDiff I I ∞ (fun x : M => a • x))
    (w : M → ℝ) (C : Set M) (hC : IsCompact C) (hwC : Function.support w ⊆ C)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (B : ℝ) (hB : 0 ≤ B)
    (hwb : ∀ x, 0 ≤ w x ∧ w x ≤ B) (n : ℕ) :
    ∃ (v : M → ℝ) (T : Set M), IsCompact T ∧ Function.support v ⊆ T ∧
      (orbitProjection (G := G)) '' T ⊆ (orbitProjection (G := G)) '' C ∧ ContMDiff I 𝓘(ℝ) ∞ v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      ∀ x : M, (∫ g : G, v (g⁻¹ • x) ∂μ) = n * ∫ g : G, w (g⁻¹ • x) ∂μ := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, ∅, isCompact_empty, by simp, by simp, contMDiff_const,
      fun _ => ⟨le_rfl, hB⟩, by simp⟩
  | succ n ih =>
    obtain ⟨v, T, hT, hvT, hTC, hv, hvb, hvi⟩ := ih
    obtain ⟨a, ham, hd⟩ := large_translate hnc _
      (ProperSMul.isCompact_setOfPred_inter_nonempty hC hT)
    let k : ℝ := (Measure.modularCharacterFun a : ℝ)⁻¹
    have hm : (1 : ℝ) ≤ (Measure.modularCharacterFun a : ℝ) := by exact_mod_cast ham
    have hp : (0 : ℝ) < (Measure.modularCharacterFun a : ℝ) := by linarith
    have hk : 0 ≤ k := inv_nonneg.mpr hp.le
    have hk' : k ≤ 1 := inv_le_one_of_one_le₀ hm
    let W : M → ℝ := fun x => k * w (a⁻¹ • x)
    have hW : ContMDiff I 𝓘(ℝ) ∞ W := contMDiff_const.mul (hw.comp (ha a⁻¹))
    have hWb (x : M) : 0 ≤ W x ∧ W x ≤ B :=
      ⟨mul_nonneg hk (hwb _).1, (mul_le_mul_of_nonneg_right hk' (hwb _).1).trans
        (by simpa using (hwb (a⁻¹ • x)).2)⟩
    have hWC : Function.support W ⊆ a • C := by
      intro x hx
      refine ⟨a⁻¹ • x, hwC ?_, by simp⟩
      intro he
      exact hx (by simp [W, he])
    have hA : IsCompact (a • C) := hC.image (continuous_const_smul a)
    refine ⟨fun x => v x + W x, T ∪ a • C, hT.union hA, ?_, ?_, hv.add hW, ?_, ?_⟩
    · intro x hx
      by_contra! hn
      have h0 : v x = 0 := Function.notMem_support.mp (fun h => hn (Or.inl (hvT h)))
      have h1 : W x = 0 := Function.notMem_support.mp (fun h => hn (Or.inr (hWC h)))
      exact hx (by simp [h0, h1])
    · rintro _ ⟨x, hx | hx, rfl⟩
      · exact hTC ⟨x, hx, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := hx
        exact ⟨z, hz, (orbit_smul a z).symm⟩
    · intro x
      refine ⟨add_nonneg (hvb x).1 (hWb x).1, ?_⟩
      by_cases hx : x ∈ T
      · have hnot : x ∉ Function.support W := fun hy => hd ⟨x, hWC hy, hx⟩
        simpa [Function.notMem_support.mp hnot] using (hvb x).2
      · have hnot : x ∉ Function.support v := fun hy => hx (hvT hy)
        simpa [Function.notMem_support.mp hnot] using (hWb x).2
    · intro x
      rw [integral_add (orbit_integrable μ v hv.continuous T hT hvT x)
        (orbit_integrable μ W hW.continuous _ hA hWC x), hvi, show
          (∫ g : G, W (g⁻¹ • x) ∂μ) = k * (∫ g : G, w (a⁻¹ • (g⁻¹ • x)) ∂μ) from
            integral_const_mul k _, right_mass μ w hw.continuous a x]
      have hkm : k * (Measure.modularCharacterFun a : ℝ) = 1 := inv_mul_cancel₀ hp.ne'
      rw [← mul_assoc, hkm, one_mul, Nat.cast_succ, add_mul, one_mul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem small_piece (hnc : ¬ IsCompact (univ : Set G))
    (ha : ∀ a : G, ContMDiff I I ∞ (fun x : M => a • x))
    (w : M → ℝ) (C : Set M) (hC : IsCompact C) (hwC : Function.support w ⊆ C)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (B : ℝ) (hB : 0 ≤ B)
    (hwb : ∀ x, 0 ≤ w x ∧ w x ≤ B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (v : M → ℝ) (T : Set M), IsCompact T ∧ Function.support v ⊆ T ∧
      (orbitProjection (G := G)) '' T ⊆ (orbitProjection (G := G)) '' C ∧ ContMDiff I 𝓘(ℝ) ∞ v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ δ) ∧
      ∀ x : M, (∫ g : G, v (g⁻¹ • x) ∂μ) = ∫ g : G, w (g⁻¹ • x) ∂μ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B / δ)
  have hn' : B < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  have hn0 : 0 < (n : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hδ.le]
  obtain ⟨v, T, hT, hvT, hTC, hv, hvb, hvi⟩ := spread I μ hnc ha w C hC hwC hw B hB hwb n
  refine ⟨fun x => (n : ℝ)⁻¹ * v x, T, hT, ?_, hTC, contMDiff_const.mul hv, ?_, ?_⟩
  · intro x hx
    apply hvT
    intro hz
    exact hx (by simp [hz])
  · intro x
    refine ⟨mul_nonneg (inv_nonneg.mpr hn0.le) (hvb x).1, ?_⟩
    change (n : ℝ)⁻¹ * v x ≤ δ
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hn0).mpr ((hvb x).2.trans (by simpa [mul_comm] using hn'.le))
  · intro x
    rw [integral_const_mul, hvi, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]

private theorem approximation
    (ha : ∀ a : G, ContMDiff I I ∞ (fun x : M => a • x)) :
    SmoothApproximation (M := M) I μ := by
  classical
  intro hex
  by_cases hcg : IsCompact (univ : Set G)
  · let c : ℝ := (μ.real univ)⁻¹
    have hc : 0 < μ.real univ := ENNReal.toReal_pos
      (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)) hcg.measure_lt_top.ne
    refine ⟨fun _ => c, contMDiff_const, ⟨fun _ => inv_nonneg.mpr hc.le, ⟨c, fun _ => le_rfl⟩,
      ?_, ?_⟩, ?_⟩
    · intro K hK
      obtain ⟨u, _, _, _, huK, hui⟩ := hex
      have hsub : ((orbitProjection (G := G)) ⁻¹' K : Set M) ⊆
          (fun p : G × M => p.1 • p.2) '' (univ ×ˢ (tsupport u ∩ (orbitProjection (G := G)) ⁻¹' K)) := by
        intro x hx
        have hn : ∃ a : G, u (a⁻¹ • x) ≠ 0 := by
          by_contra! hz
          have hm := hui x
          simp [hz] at hm
        obtain ⟨a, hn⟩ := hn
        refine ⟨(a,a⁻¹ • x), ⟨trivial, subset_closure hn, ?_⟩, by simp⟩
        change (orbitProjection (G := G)) (a⁻¹ • x) ∈ K
        rwa [orbit_smul]
      have hp : Continuous ((orbitProjection (G := G)) : M → _) := continuous_quotient_mk'
      let := t2Space_quotient_mulAction_of_properSMul (G := G) (X := M)
      exact ((hcg.prod (huK K hK)).image (by fun_prop :
        Continuous (fun p : G × M => p.1 • p.2))).of_isClosed_subset
          (isClosed_closure.inter (hK.isClosed.preimage hp)) (inter_subset_right.trans hsub)
    · intro x
      simp [integral_const, c, hc.ne']
    · intro ε hε
      exact ⟨fun _ => c, contMDiff_const, Or.inl ⟨c, fun _ => rfl⟩, fun _ => by simpa using hε⟩
  · obtain ⟨u, hu, hun, ⟨B, huB⟩, huK, hui⟩ := hex
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    let := t2Space_quotient_mulAction_of_properSMul (G := G) (X := M)
    let p : M → Quotient (MulAction.orbitRel G M) := orbitProjection
    have hp : Continuous p := continuous_quotient_mk'
    let L := CompactExhaustion.choice M
    have hcover : (univ : Set M) ⊆ ⋃ n : ℕ, interior (L n) := by
      intro x _
      obtain ⟨n, hn⟩ : ∃ n, x ∈ L n := mem_iUnion.mp (by rw [L.iUnion_eq]; trivial)
      exact mem_iUnion.mpr ⟨n + 1, L.subset_interior_succ n hn⟩
    obtain ⟨P, hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
      (fun n : ℕ => interior (L n)) (fun _ => isOpen_interior) hcover
    let w : ℕ → M → ℝ := fun n x => P n x * u x
    let C : ℕ → Set M := fun n => tsupport (w n)
    have hws (n : ℕ) : Function.support (w n) ⊆ Function.support (P n) := by
      intro x hx hz
      exact hx (show P n x * u x = 0 by rw [show P n x = 0 from hz, zero_mul])
    have hCu (n : ℕ) : C n ⊆ tsupport u := by
      apply closure_mono
      intro x hx hz
      exact hx (show P n x * u x = 0 by rw [show u x = 0 from hz, mul_zero])
    have hC (n : ℕ) : IsCompact (C n) :=
      (L.isCompact n).of_isClosed_subset isClosed_closure
        ((closure_mono (hws n)).trans ((hP n).trans interior_subset))
    have hLC : LocallyFinite C := P.locallyFinite.closure.subset (fun n => closure_mono (hws n))
    let b : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
    have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
    have hpieces (n : ℕ) :
        ∃ (v : M → ℝ) (T : Set M), IsCompact T ∧ Function.support v ⊆ T ∧
          p '' T ⊆ p '' C n ∧ ContMDiff I 𝓘(ℝ) ∞ v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ b n) ∧
          ∀ x : M, (∫ g : G, v (g⁻¹ • x) ∂μ) = ∫ g : G, w n (g⁻¹ • x) ∂μ := by
      apply small_piece I μ hcg ha (w n) (C n) (hC n) subset_closure
        ((P n).contMDiff.mul hu) (max 0 B) (le_max_left ..) _ (b n) (hb n)
      intro x
      refine ⟨mul_nonneg (P.nonneg n x) (hun x), ?_⟩
      calc
        _ ≤ 1 * u x := mul_le_mul_of_nonneg_right (P.le_one n x) (hun x)
        _ ≤ max 0 B := by rw [one_mul]; exact (huB x).trans (le_max_right ..)
    choose v T hT hvT hTC hv hvb hvi using hpieces
    let J (K : Set (Quotient (MulAction.orbitRel G M))) :=
      {i : ℕ | (C i ∩ p ⁻¹' K).Nonempty}
    have hJ (K : Set (Quotient (MulAction.orbitRel G M))) (hK : IsCompact K) : (J K).Finite := by
      apply (hLC.finite_nonempty_inter_compact (huK K hK)).subset
      rintro i ⟨x, hx, hk⟩
      exact ⟨x, hx, hCu i hx, hk⟩
    have hmem {K : Set (Quotient (MulAction.orbitRel G M))} {i : ℕ} {x : M}
        (hx : x ∈ T i) (hk : p x ∈ K) : i ∈ J K := by
      obtain ⟨z, hz, he⟩ := hTC i ⟨x, hx, rfl⟩
      exact ⟨z, hz, show p z ∈ K by rwa [he]⟩
    have hLT : LocallyFinite T := by
      intro x
      obtain ⟨D, hD, hDx⟩ := exists_compact_mem_nhds x
      refine ⟨D, hDx, (hJ (p '' D) (hD.image hp)).subset ?_⟩
      rintro i ⟨z, hz, hd⟩
      exact hmem hz ⟨z, hd, rfl⟩
    let f : M → ℝ := fun x => ∑ᶠ i, v i x
    have hfs : ContMDiff I 𝓘(ℝ) ∞ f := contMDiff_finsum hv (hLT.subset hvT)
    have hfsupp : tsupport f ⊆ ⋃ i, T i := by
      apply closure_minimal _ (hLT.isClosed_iUnion (fun i => (hT i).isClosed))
      intro x hx
      by_contra h
      have hz (i : ℕ) : v i x = 0 := Function.notMem_support.mp
        (fun hi => h (mem_iUnion.mpr ⟨i, hvT i hi⟩))
      exact hx (by simp [f, hz])
    have hfseries (x : M) : f x = ∑' i, v i x := by
      let s := (hJ {p x} isCompact_singleton).toFinset
      have hs (i : ℕ) (hi : v i x ≠ 0) : i ∈ s :=
        (Set.Finite.mem_toFinset _).mpr (hmem (hvT i hi) rfl)
      rw [show f x = ∑ i ∈ s, v i x from finsum_eq_sum_of_support_subset _ (fun i => hs i),
        tsum_eq_sum (fun i hi => by by_contra h; exact hi (hs i h))]
    have hbs : Summable b := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hvnorm (i : ℕ) (x : M) : ‖v i x‖ ≤ b i := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hvb i x).1] using (hvb i x).2
    have hvsum (x : M) : Summable (fun i => v i x) :=
      hbs.of_norm_bounded (fun i => hvnorm i x)
    refine ⟨f, hfs, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x
      rw [hfseries]
      exact tsum_nonneg (fun i => (hvb i x).1)
    · refine ⟨∑' i, b i, fun x => ?_⟩
      rw [hfseries]
      exact (hvsum x).tsum_le_tsum (fun i => (hvb i x).2) hbs
    · intro K hK
      apply ((hJ K hK).isCompact_biUnion (fun i _ => hT i)).of_isClosed_subset
        (isClosed_closure.inter (hK.isClosed.preimage hp))
      rintro x ⟨hx, hk⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hfsupp hx)
      exact mem_iUnion₂.mpr ⟨i, hmem hi hk, hi⟩
    · intro x
      let s := (hJ {p x} isCompact_singleton).toFinset
      have horbit (a : G) : p (a⁻¹ • x) ∈ ({p x} : Set _) := orbit_smul a⁻¹ x
      have hfin (a : G) : f (a⁻¹ • x) = ∑ i ∈ s, v i (a⁻¹ • x) :=
        finsum_eq_sum_of_support_subset _ (fun i hi =>
          (Set.Finite.mem_toFinset _).mpr (hmem (hvT i hi) (horbit a)))
      have hwfin (a : G) : (∑ i ∈ s, w i (a⁻¹ • x)) = u (a⁻¹ • x) := by
        let z := a⁻¹ • x
        by_cases hz : u z = 0
        · simp [w, show u (a⁻¹ • x) = 0 from hz]
        · change (∑ i ∈ s, P i z * u z) = u z
          rw [← Finset.sum_mul, ← finsum_eq_sum_of_support_subset _ (s := s) ?_,
            P.sum_eq_one (mem_univ z), one_mul]
          intro i hi
          refine (Set.Finite.mem_toFinset _).mpr ⟨z, subset_closure ?_, horbit a⟩
          exact mul_ne_zero hi hz
      simp_rw [hfin]
      rw [integral_finsetSum _ (fun i _ => orbit_integrable μ (v i) (hv i).continuous
        (T i) (hT i) (hvT i) x)]
      simp_rw [hvi]
      rw [← integral_finsetSum _ (fun i _ => orbit_integrable μ (w i)
        ((P i).contMDiff.mul hu).continuous (C i) (hC i) subset_closure x)]
      simp_rw [hwfin]
      exact hui x
    · intro ε hε
      have huni := tendstoUniformlyOn_tsum_nat (f := v) (s := univ) hbs
        (fun i x _ => hvnorm i x)
      obtain ⟨N, hN⟩ := ((Metric.tendstoUniformlyOn_iff.mp huni) ε hε).exists
      let V : M → ℝ := fun x => ∑ i ∈ Finset.range N, v i x
      refine ⟨V, contMDiff_finsetSum (fun i _ => hv i), Or.inr ?_, ?_⟩
      · apply ((Finset.range N).isCompact_biUnion (fun i _ => hT i)).of_isClosed_subset
          isClosed_closure
        apply closure_minimal _ ((Finset.range N).isCompact_biUnion (fun i _ => hT i)).isClosed
        intro x hx
        by_contra hn
        have hz (i : ℕ) (hi : i ∈ Finset.range N) : v i x = 0 :=
          Function.notMem_support.mp (fun hh => hn (mem_iUnion₂.mpr ⟨i, hi, hvT i hh⟩))
        exact hx (Finset.sum_eq_zero hz)
      · intro x
        simpa [Real.dist_eq, ← hfseries x, V] using hN x (mem_univ x)

end General

end OMA.CutOffProof

theorem OMA.solution : type_of% @OMA.S_mo_272031.main := by
  refine ⟨OMA.CutOffProof.graph_proper, OMA.CutOffProof.no_fades, ?_⟩
  intro G M E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ _ _ μ _ _ h
  exact OMA.CutOffProof.approximation I μ h
