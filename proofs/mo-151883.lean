import OMAStatements.S_mo_151883
import Mathlib

open OMA.S_mo_151883
open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

private theorem exists_injective_into_lp (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [SeparableSpace B] :
    ∃ T : B →L[ℝ] lp (fun _ : ℕ => ℝ) 2, Function.Injective T := by
  obtain ⟨s, hs⟩ := exists_dense_seq B
  choose f hf hfs using fun n => exists_dual_vector'' ℝ (s n)
  let w (n : ℕ) : ℝ := (1 / 2) ^ n
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hwlp : Memℓp (E := fun _ : ℕ => ℝ) w 2 := by
    apply memℓp_gen
    have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ 2) ^ n) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    convert hgeom using 1
    funext n
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (hw n).le]
    dsimp only [w]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  let v : lp (fun _ : ℕ => ℝ) 2 := ⟨w, hwlp⟩
  have hbound (x : B) (n : ℕ) : ‖w n * f n x‖ ≤ w n * ‖x‖ := by
    rw [norm_mul, Real.norm_of_nonneg (hw n).le]
    exact mul_le_mul_of_nonneg_left ((f n).le_opNorm x |>.trans
      (by simpa using mul_le_mul_of_nonneg_right (hf n) (norm_nonneg x))) (hw n).le
  let L : B →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
    { toFun := fun x =>
        ⟨fun n => w n * f n x, (hwlp.const_smul ‖x‖).mono (by
          simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using hbound x)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext n
        change w n * f n (x + y) = w n * f n x + w n * f n y
        rw [map_add, mul_add]
      map_smul' := by
        intro c x
        apply lp.ext
        funext n
        change w n * f n (c • x) = c * (w n * f n x)
        rw [map_smul, smul_eq_mul, mul_left_comm] }
  have hL (x : B) : ‖L x‖ ≤ ‖v‖ * ‖x‖ := by
    rw [mul_comm, ← Real.norm_of_nonneg (norm_nonneg x), ← norm_smul]
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    change ‖w n * f n x‖ ≤ ‖‖x‖ * w n‖
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (hw n).le), mul_comm ‖x‖]
    exact hbound x n
  let T := L.mkContinuous ‖v‖ hL
  refine ⟨T, ?_⟩
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hxzero (n : ℕ) : f n x = 0 := by
    have hn := congrArg (fun z : lp (fun _ : ℕ => ℝ) 2 => z n) (LinearMap.mem_ker.mp hx)
    change w n * f n x = 0 at hn
    exact (mul_eq_zero.mp hn).resolve_left (hw n).ne'
  by_contra hne
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hs x (‖x‖ / 2) (by positivity)
  have he : ‖s n‖ ≤ ‖x - s n‖ := by
    have h := (f n).le_opNorm (x - s n)
    have hf' : f n (s n) = ‖s n‖ := hfs n
    rw [map_sub, hxzero, zero_sub, norm_neg, hf', Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right (hf n) (norm_nonneg (x - s n)))
  rw [dist_eq_norm] at hn
  have := norm_sub_norm_le x (s n)
  linarith

private theorem unitSup_le_iff {D H : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (J : D →ₗ[ℝ] H) (e : D →ₗ[ℝ] ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    (⨆ (d : D) (_ : ‖J d‖ ≤ 1), ENNReal.ofReal (e d)) ≤ ENNReal.ofReal r ↔
      ∀ d, ‖e d‖ ≤ r * ‖J d‖ := by
  simp only [iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hr]
  constructor
  · intro h d
    have unitBound (a : D) (ha : ‖J a‖ ≤ 1) : ‖e a‖ ≤ r := by
      have hn := h (-a) (by simpa using ha)
      rw [map_neg] at hn
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, h a ha⟩
    by_cases hzero : ‖J d‖ = 0
    · rw [hzero, mul_zero]
      by_contra! hp
      have hb := unitBound (((r + 1) / ‖e d‖) • d) (by simp [norm_smul, hzero])
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hp.ne'] at hb
      linarith
    · have hp : 0 < ‖J d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hb := unitBound (‖J d‖⁻¹ • d) (by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
          inv_mul_cancel₀ hzero])
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul] at hb
      exact (div_le_iff₀ hp).mp hb
  · intro h d hd
    exact (le_abs_self (e d)).trans <| (h d).trans (by simpa using mul_le_mul_of_nonneg_left hd hr)

private theorem bounded_iff_inner {D H : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : D →ₗ[ℝ] H) (e : D →ₗ[ℝ] ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∀ d, ‖e d‖ ≤ r * ‖J d‖) ↔
      ∃ g : H, ‖g‖ ≤ r ∧ ∀ d, e d = ⟪g, J d⟫_ℝ := by
  constructor
  · intro h
    have hk : J.ker ≤ e.ker := by
      intro d hd
      have hd' : J d = 0 := LinearMap.mem_ker.mp hd
      apply LinearMap.mem_ker.mpr
      exact norm_eq_zero.mp (le_antisymm (by simpa [hd'] using h d) (norm_nonneg _))
    let a : J.range →ₗ[ℝ] ℝ := (J.ker.liftQ e hk).comp J.quotKerEquivRange.symm.toLinearMap
    have ha (d : D) (hd : J d ∈ J.range) : a ⟨J d, hd⟩ = e d := by
      simp [a, LinearMap.quotKerEquivRange_symm_apply_image]
    have hab (x : J.range) : ‖a x‖ ≤ r * ‖x‖ := by
      obtain ⟨d, hd⟩ := x.property
      have hm : J d ∈ J.range := LinearMap.mem_range_self J d
      have hx : x = ⟨J d, hm⟩ := Subtype.ext hd.symm
      rw [hx, ha d hm]
      exact h d
    let A := a.mkContinuous r hab
    obtain ⟨F, hF, hFn⟩ := exists_extension_norm_eq J.range A
    refine ⟨(InnerProductSpace.toDual ℝ H).symm F, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map, hFn]
      exact A.opNorm_le_bound hr hab
    · intro d
      rw [InnerProductSpace.toDual_symm_apply]
      exact (ha d _).symm.trans (hF ⟨J d, ⟨d, rfl⟩⟩).symm
  · rintro ⟨g, hg, he⟩ d
    rw [he]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))

private theorem eq_of_dual_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (h : ∀ f : StrongDual ℝ E, f x = f y) : x = y := by
  obtain ⟨f, -, hf⟩ := exists_dual_vector'' ℝ (x - y)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  change f (x - y) = ‖x - y‖ at hf
  rw [← hf, map_sub, h f, sub_self]

/-- Every finite Cameron–Martin sublevel of the pushforward is the image of a ball in
the original scalar L² space under the Bochner integral map followed by the linear map. -/
private theorem cmNorm_map_le_iff {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Q : Measure B) [IsGaussian Q] (T : B →L[ℝ] E) (y : E) {r : ℝ} (hr : 0 ≤ r) :
    cmNorm (Q.map T) y ≤ ENNReal.ofReal r ↔
      ∃ g : Lp ℝ 2 Q, ‖g‖ ≤ r ∧ T (∫ x, g x • x ∂Q) = y := by
  have mem (f : StrongDual ℝ E) : MemLp (fun x => f (T x)) 2 Q :=
    IsGaussian.memLp_dual Q (f.comp T) 2 (by norm_num)
  let J : StrongDual ℝ E →ₗ[ℝ] Lp ℝ 2 Q :=
    { toFun := fun f => (mem f).toLp _
      map_add' := fun f g => MemLp.toLp_add (mem f) (mem g)
      map_smul' := fun c f => MemLp.toLp_const_smul c (mem f) }
  let e : StrongDual ℝ E →ₗ[ℝ] ℝ :=
    { toFun := fun f => f y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnorm (f : StrongDual ℝ E) :
      eLpNorm (fun x => f x) 2 (Q.map T) = ENNReal.ofReal ‖J f‖ := by
    rw [eLpNorm_map_measure f.continuous.aestronglyMeasurable T.continuous.measurable.aemeasurable,
      ofReal_norm]
    exact (Lp.enorm_toLp (mem f)).symm
  have heval (g : Lp ℝ 2 Q) (f : StrongDual ℝ E) :
      ⟪g, J f⟫_ℝ = f (T (∫ x, g x • x ∂Q)) := by
    have hg : Integrable (fun x : B => g x • x) Q :=
      memLp_one_iff_integrable.mp ((IsGaussian.memLp_two_fun_id (μ := Q)).smul (Lp.memLp g))
    change _ = (f.comp T) (∫ x, g x • x ∂Q)
    rw [← (f.comp T).integral_comp_comm hg, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(mem f).coeFn_toLp] with x hx
    change (J f) x = f (T x) at hx
    rw [RCLike.inner_apply', hx]
    simp
  simp only [cmNorm, hnorm, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
  change ((⨆ (f : StrongDual ℝ E) (_ : ‖J f‖ ≤ 1), ENNReal.ofReal (e f)) ≤ _) ↔ _
  rw [unitSup_le_iff J e hr, bounded_iff_inner J e hr]
  simp only [heval]
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, eq_of_dual_eq (fun f => (h f).symm)⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, fun f => by rw [h]; rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_151883.main := by
  intro B _ _ _ _ _ _ Q _ _
  obtain ⟨T, hT⟩ := exists_injective_into_lp B
  let S := (LinearMap.range T.toLinearMap).topologicalClosure
  let G := ↥S
  have : CompleteSpace G := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let ι : B →L[ℝ] G := T.codRestrict S
    (fun x => Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
  have hinj : Function.Injective ι := fun _ _ h => hT (congrArg Subtype.val h)
  have hdense : DenseRange ι := by
    intro y
    rw [closure_subtype]
    change (y : lp (fun _ : ℕ => ℝ) 2) ∈ closure (Subtype.val '' Set.range ι)
    rw [← Set.range_comp]
    exact y.property
  let W : Measure G := Q.map ι
  have hB (x : B) {r : ℝ} (hr : 0 ≤ r) :
      cmNorm Q x ≤ ENNReal.ofReal r ↔
        ∃ g : Lp ℝ 2 Q, ‖g‖ ≤ r ∧ (∫ z, g z • z ∂Q) = x := by
    simpa using cmNorm_map_le_iff Q (ContinuousLinearMap.id ℝ B) x hr
  have sublevel (y : G) {r : ℝ} (hr : 0 ≤ r) :
      cmNorm W y ≤ ENNReal.ofReal r ↔ ∃ x, cmNorm Q x ≤ ENNReal.ofReal r ∧ ι x = y := by
    change cmNorm (Q.map ι) y ≤ _ ↔ _
    rw [cmNorm_map_le_iff Q ι y hr]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, (hB _ hr).mpr ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g, hg, he⟩ := (hB x hr).mp hx
      exact ⟨g, hg, congrArg ι he⟩
  have hnorm (x : B) : cmNorm W (ι x) = cmNorm Q x := by
    apply ENNReal.eq_of_forall_le_nnreal_iff
    intro r
    rw [← ENNReal.ofReal_coe_nnreal, sublevel _ r.coe_nonneg]
    exact ⟨fun ⟨z, hz, he⟩ => hinj he ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, W,
    inferInstance, hinj, hdense, ι.continuous.measurableEmbedding hinj |>.comap_map Q, ?_, ?_⟩
  · ext y
    change cmNorm W y < ⊤ ↔ y ∈ ι '' cmSpace Q
    constructor
    · intro hy
      obtain ⟨x, hx, he⟩ := (sublevel y ENNReal.toReal_nonneg).mp
        (le_of_eq (ENNReal.ofReal_toReal hy.ne).symm)
      exact ⟨x, hx.trans_lt (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top), he⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hnorm]
      exact hx
  · exact fun x _ => hnorm x
