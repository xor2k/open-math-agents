import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1

-- Step mo-294500.R1.H4.R1.H4.R1.H2: hypothesis H2 of reduction mo-294500.R1.H4.R1.H4.R1
-- Credit: @ordinarybob

open MeasureTheory Set Metric Filter Topology OMA.S_mo_294500
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

section Helpers

private lemma euclidean_hausdorff_bounds (d : ℕ) (E : Set (Space d)) :
    volume E ≤ Measure.hausdorffMeasure (d : ℝ) E ∧
    Measure.hausdorffMeasure (d : ℝ) E ≤
      ENNReal.ofReal ((Real.sqrt d) ^ d) * volume E := by
  let e : Space d ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hvp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hvol_eq : volume (e '' E) = volume E := by
    have hpre : e ⁻¹' (e '' E) = E := Set.preimage_image_eq E e.injective
    rw [← hvp.measure_preimage_emb e.measurableEmbedding, hpre]
  have hpi : (Measure.hausdorffMeasure (d : ℝ) : Measure (Fin d → ℝ)) = volume := by
    have h := hausdorffMeasure_pi_real (ι := Fin d)
    simpa [Fintype.card_fin] using h
  have hlip1 : LipschitzWith 1 e := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    change ‖(WithLp.equiv 2 (Fin d → ℝ)) x - (WithLp.equiv 2 (Fin d → ℝ)) y‖ ≤ ‖x - y‖
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))]
    intro i
    simpa using PiLp.norm_apply_le (x - y) i
  let c : ℝ≥0 := ⟨Real.sqrt d, Real.sqrt_nonneg d⟩
  have hlip2 : LipschitzWith c e.symm := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(WithLp.equiv 2 (Fin d → ℝ)).symm x - (WithLp.equiv 2 (Fin d → ℝ)).symm y‖ ≤
      Real.sqrt d * ‖x - y‖
    have hsq : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm x - (WithLp.equiv 2 (Fin d → ℝ)).symm y‖ ^ 2 ≤
        (Real.sqrt d * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, ‖((WithLp.equiv 2 (Fin d → ℝ)).symm x -
              (WithLp.equiv 2 (Fin d → ℝ)).symm y) i‖ ^ 2
          = ∑ i : Fin d, ‖(x - y) i‖ ^ 2 := by rfl
        _ ≤ ∑ _i : Fin d, ‖x - y‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x - y) i) 2
        _ = (d : ℝ) * ‖x - y‖ ^ 2 := by simp
    nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin d → ℝ)).symm x -
      (WithLp.equiv 2 (Fin d → ℝ)).symm y), mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg (x - y))]
  constructor
  · calc volume E = volume (e '' E) := hvol_eq.symm
      _ = Measure.hausdorffMeasure (d : ℝ) (e '' E) := by rw [hpi]
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (d : ℝ) * Measure.hausdorffMeasure (d : ℝ) E :=
          hlip1.hausdorffMeasure_image_le (Nat.cast_nonneg d) E
      _ = Measure.hausdorffMeasure (d : ℝ) E := by simp
  · have himg : e.symm '' (e '' E) = E := by
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        simpa using hw
      · intro hz
        exact ⟨e z, ⟨z, hz, rfl⟩, by simp⟩
    have hcoeff : (c : ℝ≥0∞) ^ (d : ℝ) = ENNReal.ofReal ((Real.sqrt d) ^ d) := by
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (Real.sqrt_nonneg d)]
      congr 1
      exact (ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg d)).symm
    calc Measure.hausdorffMeasure (d : ℝ) E
        = Measure.hausdorffMeasure (d : ℝ) (e.symm '' (e '' E)) := by rw [himg]
      _ ≤ (c : ℝ≥0∞) ^ (d : ℝ) * Measure.hausdorffMeasure (d : ℝ) (e '' E) :=
          hlip2.hausdorffMeasure_image_le (Nat.cast_nonneg d) _
      _ = ENNReal.ofReal ((Real.sqrt d) ^ d) * volume E := by rw [hcoeff, hpi, hvol_eq]

private lemma tangent_normal_frame {n : ℕ} (hn : 3 ≤ n) (L : Space n →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ (ν : Space n) (ι : Space (n - 1) →ₗᵢ[ℝ] Space n) (π : Space n →L[ℝ] Space (n - 1)),
      ‖ν‖ = 1 ∧ 0 < L ν ∧ (∀ u, ⟪ι u, ν⟫ = 0) ∧ (∀ u, L (ι u) = 0) ∧
      (∀ w, L w = 0 → ∃ u, ι u = w) ∧
      (∀ y, ‖π y‖ ≤ ‖y‖) ∧ (∀ u, π (ι u) = u) ∧ π ν = 0 ∧
      (∀ y, ι (π y) + ⟪y, ν⟫ • ν = y) := by
  let g : Space n := (InnerProductSpace.toDual ℝ (Space n)).symm L
  have hg_eq : ∀ w : Space n, ⟪g, w⟫ = L w := fun w => by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Space n) (y := L) (x := w)
    exact h
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hL
    ext w
    rw [← hg_eq w, h0, inner_zero_left, zero_apply]
  have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  let ν : Space n := ‖g‖⁻¹ • g
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (ne_of_gt hgnorm)
  have hν_ne : ν ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hν_norm; norm_num at hν_norm
  have hL_eq : ∀ w : Space n, L w = ‖g‖ * ⟪ν, w⟫ := by
    intro w
    rw [← hg_eq w]
    simp only [ν, inner_smul_left, RCLike.conj_to_real]
    field_simp [ne_of_gt hgnorm]
  have hLν : 0 < L ν := by
    rw [hL_eq ν, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
    exact hgnorm
  let W : Submodule ℝ (Space n) := (Submodule.span ℝ {ν})ᗮ
  have hmemW : ∀ w : Space n, w ∈ W ↔ ⟪w, ν⟫ = 0 := by
    intro w
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  have hfinW : Module.finrank ℝ W = n - 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({ν} : Set (Space n)))
    change Module.finrank ℝ (Submodule.span ℝ ({ν} : Set (Space n))) + Module.finrank ℝ W =
      Module.finrank ℝ (Space n) at h1
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({ν} : Set (Space n))) = 1 :=
      finrank_span_singleton hν_ne
    have h3 : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
    omega
  let b : OrthonormalBasis (Fin (n - 1)) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hfinW)
  let ι : Space (n - 1) →ₗᵢ[ℝ] Space n := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hι_mem : ∀ u, ι u ∈ W := fun u => (b.repr.symm u).property
  have hι_orth : ∀ u, ⟪ι u, ν⟫ = 0 := fun u => (hmemW (ι u)).mp (hι_mem u)
  have hι_L : ∀ u, L (ι u) = 0 := fun u => by
    rw [hL_eq (ι u), real_inner_comm, hι_orth u, mul_zero]
  have hι_surj : ∀ w, L w = 0 → ∃ u, ι u = w := by
    intro w hw
    have hwW : w ∈ W := by
      rw [hmemW, real_inner_comm]
      rw [hL_eq w] at hw
      exact (mul_eq_zero.mp hw).resolve_left (ne_of_gt hgnorm)
    refine ⟨b.repr ⟨w, hwW⟩, ?_⟩
    simp [ι]
  let projW : Space n →ₗ[ℝ] W :=
    { toFun := fun y => ⟨y - ⟪y, ν⟫ • ν, by
        rw [hmemW, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
        simp⟩
      map_add' := fun x y => by
        ext1; simp only [Submodule.coe_add, inner_add_left, add_smul]; abel
      map_smul' := fun r x => by
        ext1; simp only [SetLike.val_smul, inner_smul_left, RCLike.conj_to_real,
          RingHom.id_apply, smul_sub, smul_smul] }
  have hprojW_norm : ∀ y : Space n, ‖projW y‖ ≤ ‖y‖ := by
    intro y
    have horth : ⟪y - ⟪y, ν⟫ • ν, ⟪y, ν⟫ • ν⟫ = 0 := by
      rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
      simp
    have hpyth : ‖y - ⟪y, ν⟫ • ν‖ ^ 2 + ‖⟪y, ν⟫ • ν‖ ^ 2 = ‖y‖ ^ 2 := by
      have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
      simpa [sub_add_cancel, sq] using h1.symm
    have hsq : ‖projW y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      change ‖y - ⟪y, ν⟫ • ν‖ ^ 2 ≤ ‖y‖ ^ 2
      nlinarith [sq_nonneg ‖⟪y, ν⟫ • ν‖]
    nlinarith [norm_nonneg (projW y), norm_nonneg y]
  let πLin : Space n →ₗ[ℝ] Space (n - 1) := b.repr.toLinearMap.comp projW
  let π : Space n →L[ℝ] Space (n - 1) :=
    πLin.mkContinuous 1 fun y => by
      rw [one_mul]
      simpa [πLin, LinearIsometryEquiv.norm_map] using hprojW_norm y
  refine ⟨ν, ι, π, hν_norm, hLν, hι_orth, hι_L, hι_surj, ?_, ?_, ?_, ?_⟩
  · intro y
    simpa [π, πLin, LinearIsometryEquiv.norm_map] using hprojW_norm y
  · intro u
    have h1 : projW (ι u) = b.repr.symm u := by
      ext1
      simp only [projW, LinearMap.coe_mk, AddHom.coe_mk, hι_orth u, zero_smul, sub_zero, ι]
      rfl
    change b.repr (projW (ι u)) = u
    rw [h1, LinearIsometryEquiv.apply_symm_apply]
  · change b.repr (projW ν) = 0
    have h1 : projW ν = 0 := by
      ext1
      simp only [projW, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq, hν_norm,
        one_pow, one_smul, sub_self, ZeroMemClass.coe_zero]
    rw [h1, map_zero]
  · intro y
    change ((b.repr.symm (b.repr (projW y)) : W) : Space n) + ⟪y, ν⟫ • ν = y
    rw [LinearIsometryEquiv.symm_apply_apply]
    simp [projW]

private noncomputable def lowerTriEquiv {d : ℕ} (a : Space d →L[ℝ] ℝ) (b : ℝ) (hb : b ≠ 0) :
    (Space d × ℝ) ≃L[ℝ] (Space d × ℝ) :=
  { toFun := fun p => (p.1, a p.1 + b * p.2)
    invFun := fun p => (p.1, b⁻¹ * (p.2 - a p.1))
    map_add' := fun p q => by
      ext
      · rfl
      · simp only [Prod.snd_add, Prod.fst_add, map_add]; ring
    map_smul' := fun r p => by
      ext
      · rfl
      · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_eq_mul, RingHom.id_apply]; ring
    left_inv := fun p => by
      ext
      · rfl
      · dsimp only; field_simp [hb]; ring
    right_inv := fun p => by
      ext
      · rfl
      · dsimp only; field_simp [hb]; ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma continuousLinearMap_lower_bound {d : ℕ}
    (H : Space d →L[ℝ] (Space d →L[ℝ] ℝ)) (hinj : Function.Injective H) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Space d, 2 * c * ‖w‖ ≤ ‖H w‖ := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, fun w => ?_⟩
    have hw : w = 0 := Subsingleton.elim w 0
    simp [hw]
  · have hne : (Metric.sphere (0 : Space d) 1).Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ (1 : ℝ), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.single, PiLp.norm_single,
        Real.norm_eq_abs, abs_one]
    have hcomp : IsCompact (Metric.sphere (0 : Space d) 1) := isCompact_sphere 0 1
    have hcont : ContinuousOn (fun w : Space d => ‖H w‖) (Metric.sphere 0 1) :=
      (H.continuous.norm).continuousOn
    obtain ⟨w₀, hw₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw₀
      norm_num at hw₀
    have hpos : 0 < ‖H w₀‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hw₀_ne (hinj (by rwa [map_zero]))
    refine ⟨‖H w₀‖ / 2, by linarith, fun w => ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hmem : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : Space d) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (ne_of_gt hwn)
      have hle : ‖H w₀‖ ≤ ‖H (‖w‖⁻¹ • w)‖ := hmin hmem
      rw [map_smul, norm_smul, norm_inv, norm_norm] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hwn)
      have hmul' : ‖w‖⁻¹ * ‖H w‖ * ‖w‖ = ‖H w‖ := by field_simp [ne_of_gt hwn]
      linarith

private lemma implicit_graph_fn {n : ℕ}
    {U : Set (Space n)} {F : Space n → ℝ} {x : Space n}
    {ν : Space n} {ι : Space (n - 1) →ₗᵢ[ℝ] Space n} {π : Space n →L[ℝ] Space (n - 1)}
    (hU : IsOpen U) (hxU : x ∈ U) (hF : ContDiffOn ℝ ∞ F U) (hFx : F x = 0)
    (hLν : 0 < fderiv ℝ F x ν) (hdecomp : ∀ y, ι (π y) + ⟪y, ν⟫ • ν = y) :
    ∃ (φ : Space (n - 1) → ℝ) (r₀ : ℝ),
      0 < r₀ ∧ ContDiffOn ℝ ∞ φ (Metric.ball 0 r₀) ∧ φ 0 = 0 ∧
      (∀ u ∈ Metric.ball 0 r₀, x + ι u + φ u • ν ∈ U ∧ F (x + ι u + φ u • ν) = 0) ∧
      (∀ r : ℝ, 0 < r → 2 * r ≤ r₀ →
        ∃ V : Set (Space n), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
          ∀ y ∈ V, F y = 0 →
            π (y - x) ∈ Metric.ball 0 (r / 2) ∧ y = x + ι (π (y - x)) + φ (π (y - x)) • ν) := by
  let coord : Space (n - 1) × ℝ → Space n := fun p => x + ι p.1 + p.2 • ν
  let Φ : Space (n - 1) × ℝ → Space (n - 1) × ℝ := fun p => (p.1, F (coord p))
  have hcoord_cd : ContDiff ℝ ∞ coord := by
    change ContDiff ℝ ∞ (fun p : Space (n - 1) × ℝ => (x + ι.toContinuousLinearMap p.1) + p.2 • ν)
    fun_prop
  have hcoord0 : coord (0, 0) = x := by simp [coord]
  have hF_at : ∀ p : Space (n - 1) × ℝ, coord p ∈ U → ContDiffAt ℝ ∞ F (coord p) :=
    fun p hp => hF.contDiffAt (hU.mem_nhds hp)
  have hΦ_at : ∀ p : Space (n - 1) × ℝ, coord p ∈ U → ContDiffAt ℝ ∞ Φ p := fun p hp => by
    have h1 : ContDiffAt ℝ ∞ (fun q : Space (n - 1) × ℝ => q.1) p := contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun q : Space (n - 1) × ℝ => F (coord q)) p :=
      (hF_at p hp).comp p hcoord_cd.contDiffAt
    exact h1.prodMk h2
  have hcoord_fd : ∀ p : Space (n - 1) × ℝ,
      HasFDerivAt coord
        (ι.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (Space (n - 1)) ℝ) +
          (ContinuousLinearMap.snd ℝ (Space (n - 1)) ℝ).smulRight ν) p := by
    intro p
    have h1 : HasFDerivAt (fun q : Space (n - 1) × ℝ => x + ι.toContinuousLinearMap q.1)
        (ι.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (Space (n - 1)) ℝ)) p := by
      have h := (hasFDerivAt_const x p).add (ι.toContinuousLinearMap.hasFDerivAt.comp p hasFDerivAt_fst)
      rw [zero_add] at h
      exact h
    have h2 : HasFDerivAt (fun q : Space (n - 1) × ℝ => q.2 • ν)
        ((ContinuousLinearMap.snd ℝ (Space (n - 1)) ℝ).smulRight ν) p :=
      hasFDerivAt_snd.smul_const ν
    exact h1.add h2
  have hΦ_fd : ∀ p : Space (n - 1) × ℝ, coord p ∈ U →
      ∀ hb : fderiv ℝ F (coord p) ν ≠ 0,
        HasFDerivAt Φ
          (lowerTriEquiv ((fderiv ℝ F (coord p)).comp ι.toContinuousLinearMap)
            (fderiv ℝ F (coord p) ν) hb : (Space (n - 1) × ℝ) →L[ℝ] (Space (n - 1) × ℝ)) p := by
    intro p hp hb
    have hFp : HasFDerivAt F (fderiv ℝ F (coord p)) (coord p) :=
      ((hF_at p hp).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun q : Space (n - 1) × ℝ => F (coord q))
        ((fderiv ℝ F (coord p)).comp
          (ι.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (Space (n - 1)) ℝ) +
            (ContinuousLinearMap.snd ℝ (Space (n - 1)) ℝ).smulRight ν)) p :=
      hFp.comp p (hcoord_fd p)
    have hprod := hasFDerivAt_fst.prodMk h2
    have hderiv :
        (lowerTriEquiv ((fderiv ℝ F (coord p)).comp ι.toContinuousLinearMap)
            (fderiv ℝ F (coord p) ν) hb : (Space (n - 1) × ℝ) →L[ℝ] (Space (n - 1) × ℝ)) =
          (ContinuousLinearMap.fst ℝ (Space (n - 1)) ℝ).prod
            ((fderiv ℝ F (coord p)).comp
              (ι.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (Space (n - 1)) ℝ) +
                (ContinuousLinearMap.snd ℝ (Space (n - 1)) ℝ).smulRight ν)) := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, t⟩
      apply Prod.ext
      · rfl
      · simp [lowerTriEquiv, mul_comm]
    rw [hderiv]
    exact hprod
  have hΦ_cd0 : ContDiffAt ℝ ∞ Φ (0, 0) := hΦ_at (0, 0) (by rwa [hcoord0])
  have hLν_ne : fderiv ℝ F (coord (0, 0)) ν ≠ 0 := by
    rw [hcoord0]; exact ne_of_gt hLν
  let Φ'0 := lowerTriEquiv ((fderiv ℝ F (coord (0, 0))).comp ι.toContinuousLinearMap)
    (fderiv ℝ F (coord (0, 0)) ν) hLν_ne
  have hΦ_fd0 : HasFDerivAt Φ (Φ'0 : (Space (n - 1) × ℝ) →L[ℝ] (Space (n - 1) × ℝ)) (0, 0) :=
    hΦ_fd (0, 0) (by rwa [hcoord0]) hLν_ne
  have hΦ0 : Φ (0, 0) = (0, 0) := by simp [Φ, hcoord0, hFx]
  have he_exists :
      ∃ e : OpenPartialHomeomorph (Space (n - 1) × ℝ) (Space (n - 1) × ℝ),
        (∀ p, e p = Φ p) ∧ (0, 0) ∈ e.source ∧ (0, 0) ∈ e.target ∧
        (∀ q ∈ e.target, coord (e.symm q) ∈ U →
          fderiv ℝ F (coord (e.symm q)) ν ≠ 0 → ContDiffAt ℝ ∞ e.symm q) := by
    let e0 : OpenPartialHomeomorph (Space (n - 1) × ℝ) (Space (n - 1) × ℝ) :=
      hΦ_cd0.toOpenPartialHomeomorph Φ hΦ_fd0 (by simp)
    refine ⟨e0, fun _ => rfl, hΦ_cd0.mem_toOpenPartialHomeomorph_source hΦ_fd0 (by simp), ?_, ?_⟩
    · rw [← hΦ0]
      exact hΦ_cd0.image_mem_toOpenPartialHomeomorph_target hΦ_fd0 (by simp)
    · intro q hq hqU hqne
      exact e0.contDiffAt_symm hq (hΦ_fd (e0.symm q) hqU hqne) (hΦ_at (e0.symm q) hqU)
  obtain ⟨e, he_coe, he_src, he_tgt, he_symm_cd⟩ := he_exists
  have he_symm0 : e.symm (0, 0) = (0, 0) := by
    calc e.symm (0, 0) = e.symm (e (0, 0)) := by rw [he_coe, hΦ0]
      _ = (0, 0) := e.left_inv he_src
  let φ : Space (n - 1) → ℝ := fun u => (e.symm (u, 0)).2
  have hφ0 : φ 0 = 0 := by simp [φ, he_symm0]
  have hU_open_p : IsOpen {p : Space (n - 1) × ℝ | coord p ∈ U} := hU.preimage hcoord_cd.continuous
  have hfderiv_cont : ContinuousOn (fun y => fderiv ℝ F y ν) U :=
    (hF.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hpos_open : IsOpen {y ∈ U | fderiv ℝ F y ν ≠ 0} := by
    have h2 : IsOpen (U ∩ {y | fderiv ℝ F y ν ≠ 0}) :=
      hfderiv_cont.isOpen_inter_preimage hU isOpen_ne
    simpa [Set.inter_def] using h2
  have hx_pos : x ∈ {y ∈ U | fderiv ℝ F y ν ≠ 0} := ⟨hxU, ne_of_gt hLν⟩
  have hgood_tgt : {u : Space (n - 1) | (u, (0 : ℝ)) ∈ e.target ∧
      coord (e.symm (u, (0 : ℝ))) ∈ {y ∈ U | fderiv ℝ F y ν ≠ 0}} ∈ 𝓝 (0 : Space (n - 1)) := by
    have hcont_i : Continuous (fun u : Space (n - 1) => (u, (0 : ℝ))) :=
      continuous_id.prodMk continuous_const
    have h1 : {u : Space (n - 1) | (u, (0 : ℝ)) ∈ e.target} ∈ 𝓝 (0 : Space (n - 1)) :=
      (e.open_target.preimage hcont_i).mem_nhds he_tgt
    have hsymm_cont : ContinuousAt e.symm (0, (0 : ℝ)) :=
      e.symm.continuousOn.continuousAt (e.open_target.mem_nhds he_tgt)
    have hcont_symm : ContinuousAt (fun u : Space (n - 1) => coord (e.symm (u, (0 : ℝ)))) 0 :=
      hcoord_cd.continuous.continuousAt.comp
        (hsymm_cont.comp (f := fun u : Space (n - 1) => (u, (0 : ℝ))) hcont_i.continuousAt)
    have h2 : {u : Space (n - 1) | coord (e.symm (u, (0 : ℝ))) ∈ {y ∈ U | fderiv ℝ F y ν ≠ 0}} ∈
        𝓝 (0 : Space (n - 1)) :=
      hcont_symm.preimage_mem_nhds (hpos_open.mem_nhds (by simpa [he_symm0, hcoord0] using hx_pos))
    exact Filter.inter_mem h1 h2
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hgood_tgt
  obtain ⟨r₄, hr₄_pos, hr₄_src⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he_src)
  obtain ⟨r₅, hr₅_pos, hr₅_U⟩ := Metric.mem_nhds_iff.mp
    (hU_open_p.mem_nhds (show coord (0, 0) ∈ U by rwa [hcoord0]))
  have hφ_cd_on : ContDiffOn ℝ ∞ φ (Metric.ball 0 r₁) := by
    intro u hu
    have hgu := hr₁_sub hu
    have hcd_symm : ContDiffAt ℝ ∞ e.symm (u, (0 : ℝ)) :=
      he_symm_cd (u, (0 : ℝ)) hgu.1 hgu.2.1 hgu.2.2
    exact (contDiffAt_snd.comp (u, (0 : ℝ)) hcd_symm |>.comp u
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hgraph_eq : ∀ u ∈ Metric.ball 0 r₁,
      x + ι u + φ u • ν ∈ U ∧ F (x + ι u + φ u • ν) = 0 := by
    intro u hu
    have hgu := hr₁_sub hu
    have hri : Φ (e.symm (u, 0)) = (u, 0) := by
      rw [← he_coe]
      exact e.right_inv hgu.1
    have h1 : (e.symm (u, 0)).1 = u := congrArg Prod.fst hri
    have hpair : e.symm (u, 0) = (u, φ u) := Prod.ext h1 rfl
    have h2 : F (coord (e.symm (u, 0))) = 0 := congrArg Prod.snd hri
    rw [hpair] at h2
    refine ⟨?_, h2⟩
    simpa [hpair, coord] using hgu.2.1
  have hφ_cd0 : ContDiffAt ℝ ∞ φ 0 :=
    hφ_cd_on.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr₁_pos))
  let r₀ : ℝ := min (min r₁ r₄) r₅
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hr₁_pos hr₄_pos) hr₅_pos
  have hr₀_r1 : r₀ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_r4 : r₀ ≤ r₄ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_r5 : r₀ ≤ r₅ := min_le_right _ _
  refine ⟨φ, r₀, hr₀_pos, hφ_cd_on.mono (Metric.ball_subset_ball hr₀_r1), hφ0,
    fun u hu => hgraph_eq u (Metric.ball_subset_ball hr₀_r1 hu), ?_⟩
  intro r hr_pos h2r
  have hφ_small_r : ∀ᶠ u : Space (n - 1) in 𝓝 0, |φ u| < r / 2 := by
    have hcont : ContinuousAt (fun u => |φ u|) 0 := hφ_cd0.continuousAt.abs
    exact hcont.eventually (gt_mem_nhds (by simp [hφ0]; linarith))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_φ⟩ := Metric.mem_nhds_iff.mp hφ_small_r
  let ρ : ℝ := min (r / 2) δ₀
  have hρ_pos : 0 < ρ := lt_min (by linarith) hδ₀_pos
  let V : Set (Space n) := {y : Space n | ‖π (y - x)‖ < ρ ∧ |⟪y - x, ν⟫| < r / 2}
  have hV_open : IsOpen V := by
    have h1 : IsOpen {y : Space n | ‖π (y - x)‖ < ρ} :=
      isOpen_lt (π.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const
    have h2 : IsOpen {y : Space n | |⟪y - x, ν⟫| < r / 2} :=
      isOpen_lt (((continuous_id.sub continuous_const).inner continuous_const).abs) continuous_const
    exact h1.inter h2
  have hxV : x ∈ V := by simp [V, hρ_pos, hr_pos]
  have hV_sub_U : V ⊆ U := by
    intro y hy
    have h1 : ‖π (y - x)‖ < r₅ := lt_of_lt_of_le (lt_of_lt_of_le hy.1 (min_le_left _ _)) (by linarith)
    have h2 : |⟪y - x, ν⟫| < r₅ := lt_of_lt_of_le hy.2 (by linarith)
    have hmem : (π (y - x), ⟪y - x, ν⟫) ∈ Metric.ball ((0 : Space (n - 1)), (0 : ℝ)) r₅ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [dist_zero_right, Real.norm_eq_abs]
      exact ⟨h1, h2⟩
    have hU' := hr₅_U hmem
    have hy_eq : coord (π (y - x), ⟪y - x, ν⟫) = y := by
      simp only [coord]
      have hd := hdecomp (y - x)
      rw [add_assoc, hd, add_sub_cancel]
    rwa [← hy_eq]
  refine ⟨V, hV_open, hxV, hV_sub_U, ?_⟩
  intro y hy hFy
  set u := π (y - x)
  set t := ⟪y - x, ν⟫
  have hu_r : u ∈ Metric.ball 0 (r / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hy.1 (min_le_left _ _)
  have hu_δ : u ∈ Metric.ball 0 δ₀ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hy.1 (min_le_right _ _)
  have hφu_lt : |φ u| < r / 2 := hδ₀_φ hu_δ
  have hut_src : (u, t) ∈ e.source := by
    apply hr₄_src
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [dist_zero_right, Real.norm_eq_abs]
    exact ⟨lt_of_lt_of_le (mem_ball_zero_iff.mp hu_r) (by linarith),
      lt_of_lt_of_le hy.2 (by linarith)⟩
  have huφ_src : (u, φ u) ∈ e.source := by
    apply hr₄_src
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [dist_zero_right, Real.norm_eq_abs]
    exact ⟨lt_of_lt_of_le (mem_ball_zero_iff.mp hu_r) (by linarith),
      lt_of_lt_of_le hφu_lt (by linarith)⟩
  have hy_eq : coord (u, t) = y := by
    simp only [coord, u, t]
    have hd := hdecomp (y - x)
    rw [add_assoc, hd, add_sub_cancel]
  have hΦ_eq : e (u, t) = e (u, φ u) := by
    have h1 : e (u, t) = (u, 0) := by
      rw [he_coe]
      change (u, F (coord (u, t))) = (u, 0)
      rw [hy_eq, hFy]
    have h2 : e (u, φ u) = (u, 0) := by
      rw [he_coe]
      change (u, F (x + ι u + φ u • ν)) = (u, 0)
      have hg := hgraph_eq u (Metric.ball_subset_ball (by linarith : r / 2 ≤ r₁) hu_r)
      rw [hg.2]
    rw [h1, h2]
  have ht_eq : t = φ u := congrArg Prod.snd (e.injOn hut_src huφ_src hΦ_eq)
  refine ⟨hu_r, ?_⟩
  rw [← ht_eq]
  exact hy_eq.symm

private lemma graph_hessian_inj {n : ℕ}
    {U : Set (Space n)} {F : Space n → ℝ} {x : Space n}
    {ν : Space n} {ι : Space (n - 1) →ₗᵢ[ℝ] Space n}
    {φ : Space (n - 1) → ℝ} {r₀ : ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hF : ContDiffOn ℝ ∞ F U) (hcurv : CurvedAt F x)
    (hLν : 0 < fderiv ℝ F x ν) (hι_L : ∀ u, fderiv ℝ F x (ι u) = 0)
    (hι_surj : ∀ w, fderiv ℝ F x w = 0 → ∃ u, ι u = w)
    (hr₀ : 0 < r₀) (hφ_cd_on : ContDiffOn ℝ ∞ φ (Metric.ball 0 r₀)) (hφ0 : φ 0 = 0)
    (hgraph_eq : ∀ u ∈ Metric.ball 0 r₀, x + ι u + φ u • ν ∈ U ∧ F (x + ι u + φ u • ν) = 0) :
    fderiv ℝ φ 0 = 0 ∧ Function.Injective (fderiv ℝ (fderiv ℝ φ) 0) := by
  let Ψ : Space (n - 1) → Space n := fun u => x + ι u + φ u • ν
  have hΨ0 : Ψ 0 = x := by simp [Ψ, hφ0]
  have hφ_cd0 : ContDiffAt ℝ ∞ φ 0 :=
    hφ_cd_on.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))
  have hdφ_cd0 : ContDiffAt ℝ ∞ (fderiv ℝ φ) 0 := hφ_cd0.fderiv_right (by simp)
  have hΨ_fd : ∀ u ∈ Metric.ball 0 r₀,
      HasFDerivAt Ψ (ι.toContinuousLinearMap + (fderiv ℝ φ u).smulRight ν) u := by
    intro u hu
    have hφd : HasFDerivAt φ (fderiv ℝ φ u) u :=
      ((hφ_cd_on.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivAt (fun v : Space (n - 1) => x + ι.toContinuousLinearMap v)
        ι.toContinuousLinearMap u := by
      have h := (hasFDerivAt_const x u).add ι.toContinuousLinearMap.hasFDerivAt
      rw [zero_add] at h
      exact h
    exact h1.add (hφd.smul_const ν)
  have hFΨ_zero : ∀ u ∈ Metric.ball 0 r₀,
      (fderiv ℝ F (Ψ u)).comp (ι.toContinuousLinearMap + (fderiv ℝ φ u).smulRight ν) = 0 := by
    intro u hu
    have hloc : (F ∘ Ψ) =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_ball.mem_nhds hu] with v hv
      exact (hgraph_eq v hv).2
    have hFu : HasFDerivAt F (fderiv ℝ F (Ψ u)) (Ψ u) :=
      ((hF.contDiffAt (hU.mem_nhds (hgraph_eq u hu).1)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hFu.comp u (hΨ_fd u hu)
    have h0 : HasFDerivAt (F ∘ Ψ) (0 : Space (n - 1) →L[ℝ] ℝ) u :=
      (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hloc
    exact hcomp.unique h0
  have hfderivφ0 : fderiv ℝ φ 0 = 0 := by
    ext w
    have h0 := congrArg (fun T : Space (n - 1) →L[ℝ] ℝ => T w) (hFΨ_zero 0 (mem_ball_self hr₀))
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, LinearIsometry.coe_toContinuousLinearMap,
      zero_apply, hΨ0, map_add, map_smul, smul_eq_mul, hι_L w, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hLν)
  refine ⟨hfderivφ0, ?_⟩
  intro v₁ v₂ hv
  have hvsub : fderiv ℝ (fderiv ℝ φ) 0 (v₁ - v₂) = 0 := by
    rw [map_sub, hv, sub_self]
  suffices h0 : v₁ - v₂ = 0 from sub_eq_zero.mp h0
  set v := v₁ - v₂
  have hΨ_fd0 : HasFDerivAt Ψ ι.toContinuousLinearMap 0 := by
    have h := hΨ_fd 0 (mem_ball_self hr₀)
    rw [hfderivφ0] at h
    have hz : (0 : Space (n - 1) →L[ℝ] ℝ).smulRight ν = 0 := by ext u; simp
    rw [hz, add_zero] at h
    exact h
  have hdF_cd0 : ContDiffAt ℝ ∞ (fderiv ℝ F) x :=
    (hF.contDiffAt (hU.mem_nhds hxU)).fderiv_right (by simp)
  have hdF_fd0 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) (Ψ 0) := by
    rw [hΨ0]
    exact (hdF_cd0.differentiableAt (by simp)).hasFDerivAt
  have hv_zero : ∀ w : Space (n - 1), fderiv ℝ (fderiv ℝ F) x (ι v) (ι w) = 0 := by
    intro w
    have hloc : (fun u => fderiv ℝ F (Ψ u) (ι w) + fderiv ℝ φ u w * fderiv ℝ F (Ψ u) ν) =ᶠ[𝓝 0]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with u hu
      have hu0 := congrArg (fun T : Space (n - 1) →L[ℝ] ℝ => T w) (hFΨ_zero u hu)
      simpa [map_add, map_smul, smul_eq_mul] using hu0
    have hterm1 : HasFDerivAt (fun u => fderiv ℝ F (Ψ u) (ι w))
        ((ContinuousLinearMap.apply ℝ ℝ (ι w)).comp
          ((fderiv ℝ (fderiv ℝ F) x).comp ι.toContinuousLinearMap)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (ι w)).hasFDerivAt.comp 0 (hdF_fd0.comp 0 hΨ_fd0)
    have hφw_fd : HasFDerivAt (fun u => fderiv ℝ φ u w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ φ) 0)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp 0
        (hdφ_cd0.differentiableAt (by simp)).hasFDerivAt
    have hFν_fd : HasFDerivAt (fun u => fderiv ℝ F (Ψ u) ν)
        ((ContinuousLinearMap.apply ℝ ℝ ν).comp
          ((fderiv ℝ (fderiv ℝ F) x).comp ι.toContinuousLinearMap)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ ν).hasFDerivAt.comp 0 (hdF_fd0.comp 0 hΨ_fd0)
    have hterm2 := hφw_fd.mul hFν_fd
    have hsum_fd := hterm1.add hterm2
    have h0_fd : HasFDerivAt (fun u => fderiv ℝ F (Ψ u) (ι w) + fderiv ℝ φ u w * fderiv ℝ F (Ψ u) ν)
        (0 : Space (n - 1) →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq hloc
    have heq := congrArg (fun T : Space (n - 1) →L[ℝ] ℝ => T v) (hsum_fd.unique h0_fd)
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_apply,
      zero_apply, LinearIsometry.coe_toContinuousLinearMap,
      hfderivφ0, hΨ0, zero_smul, zero_add, hvsub, smul_zero, add_zero] at heq
    exact heq
  have hιv_zero : ι v = 0 := by
    apply hcurv.2 (ι v) (hι_L v)
    intro w' hw'
    obtain ⟨w, rfl⟩ := hι_surj w' hw'
    exact hv_zero w
  exact ι.injective (by rwa [map_zero])

private lemma local_graph_at {n : ℕ} (hn : 3 ≤ n)
    {U : Set (Space n)} {F : Space n → ℝ} {x : Space n}
    (hU : IsOpen U) (hxU : x ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hFx : F x = 0) (hcurv : CurvedAt F x) :
    ∃ (ι : Space (n - 1) →ₗᵢ[ℝ] Space n) (ν : Space n) (π : Space n →L[ℝ] Space (n - 1))
      (φ : Space (n - 1) → ℝ) (r c : ℝ),
      0 < r ∧ 0 < c ∧ ‖ν‖ = 1 ∧ (∀ u, ⟪ι u, ν⟫ = 0) ∧
      (∀ y, ‖π y‖ ≤ ‖y‖) ∧ (∀ u, π (ι u) = u) ∧ (∀ y, ι (π y) + ⟪y, ν⟫ • ν = y) ∧
      ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)) ∧
      φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
      (∀ u ∈ Metric.ball 0 (2 * r), ‖fderiv ℝ φ u‖ ≤ 1) ∧
      (∀ u ∈ Metric.ball 0 (2 * r), x + ι u + φ u • ν ∈ U ∧ F (x + ι u + φ u • ν) = 0) ∧
      (∀ u ∈ Metric.ball 0 (2 * r), ∀ v ∈ Metric.ball 0 (2 * r),
        c * ‖u - v‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖) ∧
      ∃ V : Set (Space n), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∀ y ∈ V, F y = 0 →
          π (y - x) ∈ Metric.ball 0 (r / 2) ∧ y = x + ι (π (y - x)) + φ (π (y - x)) • ν := by
  obtain ⟨ν, ι, π, hν_norm, hLν, hι_orth, hι_L, hι_surj, hπ_norm, hπ_ι, _, hdecomp⟩ :=
    tangent_normal_frame hn (fderiv ℝ F x) hcurv.1
  obtain ⟨φ, r₀, hr₀_pos, hφ_cd_on, hφ0, hgraph_eq, hV_of_r⟩ :=
    implicit_graph_fn hU hxU hF hFx hLν hdecomp
  obtain ⟨hfderivφ0, hH_inj⟩ :=
    graph_hessian_inj hU hxU hF hcurv hLν hι_L hι_surj hr₀_pos hφ_cd_on hφ0 hgraph_eq
  obtain ⟨c, hc_pos, hc_lb⟩ := continuousLinearMap_lower_bound (fderiv ℝ (fderiv ℝ φ) 0) hH_inj
  have hφ_cd0 : ContDiffAt ℝ ∞ φ 0 :=
    hφ_cd_on.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos))
  have hdφ_cd0 : ContDiffAt ℝ ∞ (fderiv ℝ φ) 0 := hφ_cd0.fderiv_right (by simp)
  have hstrict : HasStrictFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) 0) 0 :=
    hdφ_cd0.hasStrictFDerivAt (by simp)
  have hsmall_o : ∀ᶠ p : Space (n - 1) × Space (n - 1) in 𝓝 (0, 0),
      ‖fderiv ℝ φ p.1 - fderiv ℝ φ p.2 - fderiv ℝ (fderiv ℝ φ) 0 (p.1 - p.2)‖ ≤ c * ‖p.1 - p.2‖ :=
    hstrict.isLittleO.bound hc_pos
  have hsmall_grad : ∀ᶠ u : Space (n - 1) in 𝓝 0, ‖fderiv ℝ φ u‖ ≤ 1 := by
    have hcont : ContinuousAt (fun u => ‖fderiv ℝ φ u‖) 0 := (hdφ_cd0.continuousAt).norm
    have hlt : ‖fderiv ℝ φ 0‖ < 1 := by simp [hfderivφ0]
    exact Filter.Eventually.mono (hcont.eventually (gt_mem_nhds hlt)) fun u hu => le_of_lt hu
  obtain ⟨r₂, hr₂_pos, hr₂_o⟩ := Metric.mem_nhds_iff.mp hsmall_o
  obtain ⟨r₃, hr₃_pos, hr₃_g⟩ := Metric.mem_nhds_iff.mp hsmall_grad
  let r : ℝ := min (min (r₀ / 4) (r₂ / 4)) (r₃ / 4)
  have hr_pos : 0 < r := by positivity
  have hr_r0 : 2 * r ≤ r₀ := by
    have : r ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hr_r2 : 2 * r ≤ r₂ := by
    have : r ≤ r₂ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr_r3 : 2 * r ≤ r₃ := by
    have : r ≤ r₃ / 4 := min_le_right _ _
    linarith
  obtain ⟨V, hV_open, hxV, hV_sub_U, hV_eq⟩ := hV_of_r r hr_pos hr_r0
  refine ⟨ι, ν, π, φ, r, c, hr_pos, hc_pos, hν_norm, hι_orth, hπ_norm, hπ_ι, hdecomp,
    hφ_cd_on.mono (Metric.ball_subset_ball hr_r0), hφ0, hfderivφ0, ?_, ?_, ?_,
    V, hV_open, hxV, hV_sub_U, hV_eq⟩
  · intro u hu
    exact hr₃_g (Metric.ball_subset_ball hr_r3 hu)
  · intro u hu
    exact hgraph_eq u (Metric.ball_subset_ball hr_r0 hu)
  · intro u hu v hv
    have hmem : (u, v) ∈ Metric.ball ((0 : Space (n - 1)), (0 : Space (n - 1))) r₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.ball_subset_ball hr_r2 hu, Metric.ball_subset_ball hr_r2 hv⟩
    have hrem := Set.mem_ofPred_eq.mp (hr₂_o hmem)
    dsimp only at hrem
    have hlb := hc_lb (u - v)
    have htri2 : ‖fderiv ℝ (fderiv ℝ φ) 0 (u - v)‖ ≤
        ‖fderiv ℝ φ u - fderiv ℝ φ v‖ +
        ‖fderiv ℝ φ u - fderiv ℝ φ v - fderiv ℝ (fderiv ℝ φ) 0 (u - v)‖ := by
      have h1 : fderiv ℝ (fderiv ℝ φ) 0 (u - v) =
          (fderiv ℝ φ u - fderiv ℝ φ v) -
          (fderiv ℝ φ u - fderiv ℝ φ v - fderiv ℝ (fderiv ℝ φ) 0 (u - v)) := by abel
      calc ‖fderiv ℝ (fderiv ℝ φ) 0 (u - v)‖
          = ‖(fderiv ℝ φ u - fderiv ℝ φ v) -
              (fderiv ℝ φ u - fderiv ℝ φ v - fderiv ℝ (fderiv ℝ φ) 0 (u - v))‖ := by rw [← h1]
        _ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖ +
            ‖fderiv ℝ φ u - fderiv ℝ φ v - fderiv ℝ (fderiv ℝ φ) 0 (u - v)‖ :=
            norm_sub_le _ _
    linarith only [hrem, hlb, htri2]

private lemma exists_interior_point {n : ℕ} (hn : 3 ≤ n) {S : Set (Space n)}
    (hS : CurvedHypersurface S) :
    ∃ (x : Space n) (U : Set (Space n)) (F G : Space n → ℝ),
      x ∈ S ∧ IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ G U ∧
      (∀ y ∈ U, y ∈ S ↔ F y = 0 ∧ 0 ≤ G y) ∧ CurvedAt F x ∧ 0 < G x := by
  obtain ⟨x₀, hx₀S⟩ := hS.1
  obtain ⟨U₀, F₀, G₀, hU₀, hx₀U₀, hF₀, hG₀, hmem₀, hcurv₀, hbdy₀⟩ := hS.2.2 x₀ hx₀S
  have hFx₀ : F₀ x₀ = 0 := ((hmem₀ x₀ hx₀U₀).mp hx₀S).1
  have hGx₀_nn : 0 ≤ G₀ x₀ := ((hmem₀ x₀ hx₀U₀).mp hx₀S).2
  by_cases hGx₀_pos : 0 < G₀ x₀
  · exact ⟨x₀, U₀, F₀, G₀, hx₀S, hU₀, hx₀U₀, hF₀, hG₀, hmem₀, hcurv₀, hGx₀_pos⟩
  · have hGx₀_zero : G₀ x₀ = 0 := le_antisymm (not_lt.mp hGx₀_pos) hGx₀_nn
    obtain ⟨ι₀, ν₀, π₀, φ₀, r₀, c₀, hr₀, hc₀, hν₀, hι₀_orth, hπ₀_norm, hπ₀_ι, hdecomp₀,
      hφ₀_cd, hφ₀_0, hφ₀_fd0, _, hφ₀_graph, _, _⟩ :=
      local_graph_at hn hU₀ hx₀U₀ hF₀ hFx₀ hcurv₀
    obtain ⟨v₀, hv₀F, hv₀G⟩ := hbdy₀ hGx₀_zero
    let Ψ₀ : Space (n - 1) → Space n := fun u => x₀ + ι₀ u + φ₀ u • ν₀
    have hΨ₀_0 : Ψ₀ 0 = x₀ := by simp [Ψ₀, hφ₀_0]
    have hΨ₀_fd0 : HasFDerivAt Ψ₀ ι₀.toContinuousLinearMap 0 := by
      have h1' : HasFDerivAt (fun u => x₀ + ι₀.toContinuousLinearMap u)
          ι₀.toContinuousLinearMap 0 := by
        have h := (hasFDerivAt_const x₀ 0).add ι₀.toContinuousLinearMap.hasFDerivAt
        rw [zero_add] at h
        exact h
      have h2' : HasFDerivAt (fun u => φ₀ u • ν₀) (0 : Space (n - 1) →L[ℝ] Space n) 0 := by
        have hd := ((hφ₀_cd.contDiffAt (isOpen_ball.mem_nhds
          (mem_ball_self (by linarith : 0 < 2 * r₀)))).differentiableAt (by simp)).hasFDerivAt
        rw [hφ₀_fd0] at hd
        have hsm := hd.smul_const ν₀
        have hz : (0 : Space (n - 1) →L[ℝ] ℝ).smulRight ν₀ = 0 := by ext u; simp
        rw [hz] at hsm
        exact hsm
      have hsum := h1'.add h2'
      rw [add_zero] at hsum
      exact hsum
    have hF₀_comp_zero : (fderiv ℝ F₀ x₀).comp ι₀.toContinuousLinearMap = 0 := by
      have hloc : (fun u => F₀ (Ψ₀ u)) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < 2 * r₀))] with u hu
        exact (hφ₀_graph u hu).2
      have hF_fd0 : HasFDerivAt F₀ (fderiv ℝ F₀ x₀) (Ψ₀ 0) := by
        rw [hΨ₀_0]
        exact ((hF₀.contDiffAt (hU₀.mem_nhds hx₀U₀)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hF_fd0.comp 0 hΨ₀_fd0
      exact hcomp.unique ((hasFDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq hloc)
    -- Express v₀ = ι₀ w₀
    have hv₀_orth : ⟪v₀, ν₀⟫ = 0 := by
      have h1 : fderiv ℝ F₀ x₀ (ι₀ (π₀ v₀)) = 0 :=
        congrArg (fun T : Space (n - 1) →L[ℝ] ℝ => T (π₀ v₀)) hF₀_comp_zero
      have hν_ne0 : fderiv ℝ F₀ x₀ ν₀ ≠ 0 := by
        intro hzero
        apply hcurv₀.1
        ext y
        rw [← hdecomp₀ y, map_add, map_smul, hzero, smul_zero, add_zero]
        exact congrArg (fun T : Space (n - 1) →L[ℝ] ℝ => T (π₀ y)) hF₀_comp_zero
      have h2 := congrArg (fderiv ℝ F₀ x₀) (hdecomp₀ v₀)
      rw [hv₀F, map_add, map_smul, h1, zero_add, smul_eq_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_right hν_ne0
    have hv₀_eq : ι₀ (π₀ v₀) = v₀ := by
      have h := hdecomp₀ v₀
      rw [hv₀_orth, zero_smul, add_zero] at h
      exact h
    let w₀ : Space (n - 1) := if 0 < fderiv ℝ G₀ x₀ v₀ then π₀ v₀ else -(π₀ v₀)
    have hw₀_pos : 0 < fderiv ℝ G₀ x₀ (ι₀ w₀) := by
      dsimp only [w₀]
      split_ifs with hpos
      · rwa [hv₀_eq]
      · rw [map_neg, map_neg, hv₀_eq]
        have hneg : fderiv ℝ G₀ x₀ v₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv₀G
        linarith
    have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < G₀ (Ψ₀ (t • w₀)) := by
      have hline : HasDerivAt (fun t : ℝ => t • w₀) w₀ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w₀
      have hG_fd0 : HasFDerivAt G₀ (fderiv ℝ G₀ x₀) (Ψ₀ 0) := by
        rw [hΨ₀_0]
        exact ((hG₀.contDiffAt (hU₀.mem_nhds hx₀U₀)).differentiableAt (by simp)).hasFDerivAt
      have hGΨ : HasFDerivAt (fun u => G₀ (Ψ₀ u))
          ((fderiv ℝ G₀ x₀).comp ι₀.toContinuousLinearMap) ((0 : ℝ) • w₀) := by
        rw [zero_smul]
        exact hG_fd0.comp 0 hΨ₀_fd0
      have hcurve := hGΨ.comp_hasDerivAt 0 hline
      have htend := hcurve.tendsto_slope_zero_right
      have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0,
          0 < t⁻¹ • (G₀ (Ψ₀ ((0 + t) • w₀)) - G₀ (Ψ₀ ((0 : ℝ) • w₀))) :=
        htend.eventually (Ioi_mem_nhds hw₀_pos)
      filter_upwards [hgt, self_mem_nhdsWithin] with t ht htpos
      have h0 : G₀ (Ψ₀ ((0 : ℝ) • w₀)) = 0 := by simp [Ψ₀, hφ₀_0, hGx₀_zero]
      rw [zero_add, h0, sub_zero, smul_eq_mul] at ht
      have hinv : 0 < t⁻¹ := inv_pos.mpr htpos
      nlinarith
    have hev_ball : ∀ᶠ t : ℝ in 𝓝[>] 0, t • w₀ ∈ Metric.ball (0 : Space (n - 1)) r₀ := by
      have hcont : Continuous (fun t : ℝ => t • w₀) := continuous_id.smul continuous_const
      exact nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (show (0 : ℝ) • w₀ ∈ Metric.ball 0 r₀ by
          rw [zero_smul]; exact mem_ball_self hr₀)))
    obtain ⟨t₁, ht₁_pos, ht₁_ball⟩ := (hev_pos.and hev_ball).exists
    let u₁ : Space (n - 1) := t₁ • w₀
    let x₁ : Space n := Ψ₀ u₁
    have hu₁_2r : u₁ ∈ Metric.ball 0 (2 * r₀) := Metric.ball_subset_ball (by linarith) ht₁_ball
    have hx₁U₀ : x₁ ∈ U₀ := (hφ₀_graph u₁ hu₁_2r).1
    have hF₀x₁ : F₀ x₁ = 0 := (hφ₀_graph u₁ hu₁_2r).2
    have hG₀x₁ : 0 < G₀ x₁ := ht₁_pos
    have hx₁S : x₁ ∈ S := (hmem₀ x₁ hx₁U₀).mpr ⟨hF₀x₁, le_of_lt hG₀x₁⟩
    obtain ⟨U₁, F₁, G₁, hU₁, hx₁U₁, hF₁, hG₁, hmem₁, hcurv₁, hbdy₁⟩ := hS.2.2 x₁ hx₁S
    refine ⟨x₁, U₁, F₁, G₁, hx₁S, hU₁, hx₁U₁, hF₁, hG₁, hmem₁, hcurv₁, ?_⟩
    have hG₁_nn : 0 ≤ G₁ x₁ := ((hmem₁ x₁ hx₁U₁).mp hx₁S).2
    by_contra hnotpos
    have hG₁_zero : G₁ x₁ = 0 := le_antisymm (not_lt.mp hnotpos) hG₁_nn
    obtain ⟨v₁, hv₁F, hv₁G⟩ := hbdy₁ hG₁_zero
    -- Near u₁, Ψ₀(u) ∈ S ∩ U₁
    have hΨ₀_cd : ContDiffAt ℝ ∞ Ψ₀ u₁ := by
      have h1 := hφ₀_cd.contDiffAt (isOpen_ball.mem_nhds hu₁_2r)
      exact (contDiffAt_const.add ι₀.toContinuousLinearMap.contDiff.contDiffAt).add
        (h1.smul contDiffAt_const)
    have hΨ₀_in_S : ∀ᶠ u in 𝓝 u₁, Ψ₀ u ∈ S ∧ Ψ₀ u ∈ U₁ := by
      have h1 : ∀ᶠ u in 𝓝 u₁, u ∈ Metric.ball 0 (2 * r₀) := isOpen_ball.mem_nhds hu₁_2r
      have h2 : ∀ᶠ u in 𝓝 u₁, Ψ₀ u ∈ U₁ :=
        hΨ₀_cd.continuousAt.preimage_mem_nhds (hU₁.mem_nhds hx₁U₁)
      have h3 : ∀ᶠ u in 𝓝 u₁, 0 < G₀ (Ψ₀ u) := by
        have hG₀_cont : ContinuousAt G₀ (Ψ₀ u₁) :=
          (hG₀.contDiffAt (hU₀.mem_nhds hx₁U₀)).continuousAt
        exact (hG₀_cont.comp hΨ₀_cd.continuousAt).eventually (Ioi_mem_nhds hG₀x₁)
      filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
      have hg := hφ₀_graph u hu1
      exact ⟨(hmem₀ (Ψ₀ u) hg.1).mpr ⟨hg.2, le_of_lt hu3⟩, hu2⟩
    have hΨ₀_fd1 : HasFDerivAt Ψ₀ (fderiv ℝ Ψ₀ u₁) u₁ :=
      (hΨ₀_cd.differentiableAt (by simp)).hasFDerivAt
    -- fderiv ℝ Ψ₀ u₁ is injective because π₀ (Ψ₀ u - x₀) = u
    have hΨ₀_inj : Function.Injective (fderiv ℝ Ψ₀ u₁) := by
      have hleft : ∀ u, π₀ (Ψ₀ u - x₀) = u := by
        intro u
        have h1 : Ψ₀ u - x₀ = ι₀ u + φ₀ u • ν₀ := by simp only [Ψ₀]; abel
        have hπ₀_ν : π₀ ν₀ = 0 := by
          have h2 := hdecomp₀ ν₀
          have h3 : ⟪ν₀, ν₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν₀, one_pow]
          rw [h3, one_smul] at h2
          have h4 : ι₀ (π₀ ν₀) = 0 := by
            have := add_right_cancel (b := ν₀) (by simpa using h2)
            exact this
          exact ι₀.injective (by rwa [map_zero])
        rw [h1, map_add, map_smul, hπ₀_ι, hπ₀_ν, smul_zero, add_zero]
      have hcomp : HasFDerivAt (fun u => π₀ (Ψ₀ u - x₀)) (π₀.comp (fderiv ℝ Ψ₀ u₁)) u₁ :=
        π₀.hasFDerivAt.comp u₁ (hΨ₀_fd1.sub_const x₀)
      have hid : HasFDerivAt (fun u => π₀ (Ψ₀ u - x₀)) (ContinuousLinearMap.id ℝ (Space (n - 1))) u₁ := by
        have heq : (fun u => π₀ (Ψ₀ u - x₀)) = id := funext hleft
        rw [heq]; exact hasFDerivAt_id u₁
      have hpi_comp := hcomp.unique hid
      intro a b hab
      have ha : π₀ (fderiv ℝ Ψ₀ u₁ a) = a :=
        congrArg (fun T : Space (n - 1) →L[ℝ] Space (n - 1) => T a) hpi_comp
      have hb : π₀ (fderiv ℝ Ψ₀ u₁ b) = b :=
        congrArg (fun T : Space (n - 1) →L[ℝ] Space (n - 1) => T b) hpi_comp
      rw [← ha, ← hb, hab]
    -- range (fderiv ℝ Ψ₀ u₁) ⊆ ker (fderiv ℝ F₁ x₁), hence equal by dimension
    have hrange_le : LinearMap.range (fderiv ℝ Ψ₀ u₁).toLinearMap ≤
        LinearMap.ker (fderiv ℝ F₁ x₁).toLinearMap := by
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      have hloc : (fun u => F₁ (Ψ₀ u)) =ᶠ[𝓝 u₁] (fun _ => (0 : ℝ)) := by
        filter_upwards [hΨ₀_in_S] with u hu
        exact ((hmem₁ (Ψ₀ u) hu.2).mp hu.1).1
      have hcomp : HasFDerivAt (fun u => F₁ (Ψ₀ u))
          ((fderiv ℝ F₁ x₁).comp (fderiv ℝ Ψ₀ u₁)) u₁ :=
        ((hF₁.contDiffAt (hU₁.mem_nhds hx₁U₁)).differentiableAt (by simp)).hasFDerivAt.comp u₁ hΨ₀_fd1
      have h0' := hcomp.unique ((hasFDerivAt_const (0 : ℝ) u₁).congr_of_eventuallyEq hloc)
      exact congrArg (fun T : Space (n - 1) →L[ℝ] ℝ => T z) h0'
    have hrange_eq : LinearMap.range (fderiv ℝ Ψ₀ u₁).toLinearMap =
        LinearMap.ker (fderiv ℝ F₁ x₁).toLinearMap := by
      apply Submodule.eq_of_le_of_finrank_eq hrange_le
      have h1 : Module.finrank ℝ (LinearMap.range (fderiv ℝ Ψ₀ u₁).toLinearMap) = n - 1 := by
        rw [LinearMap.finrank_range_of_inj hΨ₀_inj, finrank_euclideanSpace_fin]
      have h2 : Module.finrank ℝ (LinearMap.ker (fderiv ℝ F₁ x₁).toLinearMap) = n - 1 := by
        have hsurj : LinearMap.range (fderiv ℝ F₁ x₁).toLinearMap = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro r
          have hex : ∃ y : Space n, fderiv ℝ F₁ x₁ y ≠ 0 := by
            by_contra h
            push Not at h
            apply hcurv₁.1
            ext y
            exact h y
          obtain ⟨y, hy⟩ := hex
          refine ⟨(r / fderiv ℝ F₁ x₁ y) • y, ?_⟩
          simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy]
        have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F₁ x₁).toLinearMap
        rw [hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrk
        omega
      rw [h1, h2]
    -- G₁ ∘ Ψ₀ has a local minimum at u₁, so fderiv (G₁ ∘ Ψ₀) u₁ = 0
    have hmin : IsLocalMin (fun u => G₁ (Ψ₀ u)) u₁ := by
      filter_upwards [hΨ₀_in_S] with u hu
      have hnn := ((hmem₁ (Ψ₀ u) hu.2).mp hu.1).2
      change G₁ x₁ ≤ G₁ (Ψ₀ u)
      linarith
    have hG₁_fd : HasFDerivAt (fun u => G₁ (Ψ₀ u))
        ((fderiv ℝ G₁ x₁).comp (fderiv ℝ Ψ₀ u₁)) u₁ :=
      ((hG₁.contDiffAt (hU₁.mem_nhds hx₁U₁)).differentiableAt (by simp)).hasFDerivAt.comp u₁ hΨ₀_fd1
    have hG₁_zero_d : (fderiv ℝ G₁ x₁).comp (fderiv ℝ Ψ₀ u₁) = 0 :=
      hmin.hasFDerivAt_eq_zero hG₁_fd
    have hv₁_mem : v₁ ∈ LinearMap.range (fderiv ℝ Ψ₀ u₁).toLinearMap := by
      rw [hrange_eq, LinearMap.mem_ker]
      exact hv₁F
    obtain ⟨z, hz⟩ := hv₁_mem
    have h0 := congrArg (fun T : Space (n - 1) →L[ℝ] ℝ => T z) hG₁_zero_d
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
    have h0' : fderiv ℝ G₁ x₁ v₁ = 0 := by
      rw [← hz]; exact h0
    exact hv₁G h0'

end Helpers

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1.H2 := by
  intro n hn S hS
  have hd_cast : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  constructor
  · intro x hxS
    obtain ⟨U, F, G, hU, hxU, hF, _, hmem, hcurv, _⟩ := hS.2.2 x hxS
    have hFx : F x = 0 := ((hmem x hxU).mp hxS).1
    obtain ⟨ι, ν, π, φ, r, c, hr, hc, hν, hι_orth, hπ_norm, hπ_ι, hdecomp,
      hφ_cd, hφ0, hφ_fd0, hφ_grad, hφ_graph, hφ_sep, V, hV_open, hxV, hV_sub_U, hV_eq⟩ :=
      local_graph_at hn hU hxU hF hFx hcurv
    let d := n - 1
    let M : ℝ := (2 * Real.sqrt d) ^ d
    have hd_nat : 0 < d := by omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_nat
    have hM_pos : 0 < M := by positivity
    refine ⟨V, ι, ν, φ, r, c, M, hV_open, hxV, hr, hc, hM_pos, hν, hι_orth,
      hφ_cd, hφ0, hφ_fd0, hφ_sep, ?_⟩
    intro A _
    let Ψ : Space d → Space n := fun u => x + ι u + φ u • ν
    let E : Set (Space d) := {u ∈ Metric.ball 0 (r / 2) | Ψ u ∈ A}
    have hsub : S ∩ V ∩ A ⊆ Ψ '' E := by
      rintro y ⟨⟨hyS, hyV⟩, hyA⟩
      have hFy : F y = 0 := ((hmem y (hV_sub_U hyV)).mp hyS).1
      obtain ⟨hu_ball, hy_eq⟩ := hV_eq y hyV hFy
      refine ⟨π (y - x), ⟨hu_ball, ?_⟩, hy_eq.symm⟩
      have h : Ψ (π (y - x)) = y := hy_eq.symm
      rwa [h]
    have hφ_lip : LipschitzOnWith 1 φ (Metric.ball 0 (r / 2)) := by
      refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
        (fun u hu => (hφ_cd.contDiffAt (isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (by linarith) hu))).differentiableAt (by simp))
        (fun u hu => ?_)
        (convex_ball (0 : Space d) (r / 2))
      rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
      exact hφ_grad u (Metric.ball_subset_ball (by linarith) hu)
    have hΨ_lip : LipschitzOnWith 2 Ψ E := by
      refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
      have hu' : u ∈ Metric.ball 0 (r / 2) := hu.1
      have hv' : v ∈ Metric.ball 0 (r / 2) := hv.1
      have h1 : ‖φ u - φ v‖ ≤ ‖u - v‖ := by
        simpa [dist_eq_norm] using hφ_lip.dist_le_mul u hu' v hv'
      have hdiff : Ψ u - Ψ v = ι (u - v) + (φ u - φ v) • ν := by
        simp only [Ψ, map_sub, sub_smul]; abel
      rw [dist_eq_norm, dist_eq_norm, hdiff]
      calc ‖ι (u - v) + (φ u - φ v) • ν‖
          ≤ ‖ι (u - v)‖ + ‖(φ u - φ v) • ν‖ := norm_add_le _ _
        _ = ‖u - v‖ + ‖φ u - φ v‖ * ‖ν‖ := by rw [ι.norm_map, norm_smul]
        _ ≤ ‖u - v‖ + ‖u - v‖ * 1 := by rw [hν]; linarith
        _ = ((2 : ℝ≥0) : ℝ) * ‖u - v‖ := by norm_num; ring
    rw [hd_cast]
    have h1 := measure_mono (μ := Measure.hausdorffMeasure (d : ℝ)) hsub
    have h2 := hΨ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d)
    have h3 := (euclidean_hausdorff_bounds d E).2
    have hM_eq : ((2 : ℝ≥0) : ℝ≥0∞) ^ (d : ℝ) * ENNReal.ofReal ((Real.sqrt d) ^ d) =
        ENNReal.ofReal M := by
      rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [M, NNReal.coe_ofNat, mul_pow]
    calc Measure.hausdorffMeasure (d : ℝ) (S ∩ V ∩ A)
        ≤ Measure.hausdorffMeasure (d : ℝ) (Ψ '' E) := h1
      _ ≤ ((2 : ℝ≥0) : ℝ≥0∞) ^ (d : ℝ) * Measure.hausdorffMeasure (d : ℝ) E := h2
      _ ≤ ((2 : ℝ≥0) : ℝ≥0∞) ^ (d : ℝ) * (ENNReal.ofReal ((Real.sqrt d) ^ d) * volume E) := by
          gcongr
      _ = ENNReal.ofReal M * volume E := by rw [← mul_assoc, hM_eq]
  · obtain ⟨x, U, F, G, hxS, hU, hxU, hF, hG, hmem, hcurv, hGx_pos⟩ := exists_interior_point hn hS
    have hFx : F x = 0 := ((hmem x hxU).mp hxS).1
    obtain ⟨ι, ν, π, φ, r, c, hr, hc, hν, hι_orth, hπ_norm, hπ_ι, hdecomp,
      hφ_cd, hφ0, hφ_fd0, hφ_grad, hφ_graph, hφ_sep, _⟩ :=
      local_graph_at hn hU hxU hF hFx hcurv
    let d := n - 1
    let Ψ : Space d → Space n := fun u => x + ι u + φ u • ν
    have hΨ_cont0 : ContinuousAt Ψ 0 := by
      have h1 := (hφ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < 2 * r)))).continuousAt
      exact (continuousAt_const.add ι.continuous.continuousAt).add (h1.smul continuousAt_const)
    have hG_pos_nhds : ∀ᶠ u in 𝓝 (0 : Space d), 0 < G (Ψ u) := by
      have hΨ0 : Ψ 0 = x := by simp [Ψ, hφ0]
      have hG_cont : ContinuousAt G (Ψ 0) := by
        rw [hΨ0]
        exact (hG.contDiffAt (hU.mem_nhds hxU)).continuousAt
      have h1 : ContinuousAt (fun u => G (Ψ u)) 0 := hG_cont.comp hΨ_cont0
      exact h1.eventually (Ioi_mem_nhds (show 0 < G (Ψ 0) by rwa [hΨ0]))
    obtain ⟨rG, hrG_pos, hrG_sub⟩ := Metric.mem_nhds_iff.mp hG_pos_nhds
    let r' : ℝ := min r (rG / 2)
    have hr'_pos : 0 < r' := lt_min hr (by linarith)
    have hr'_le : 2 * r' ≤ 2 * r := by
      have : r' ≤ r := min_le_left _ _
      linarith
    refine ⟨x, ι, ν, φ, r', c, 1, hr'_pos, hc, zero_lt_one, hν, hι_orth,
      hφ_cd.mono (Metric.ball_subset_ball hr'_le), hφ0, hφ_fd0,
      fun u hu v hv => hφ_sep u (Metric.ball_subset_ball hr'_le hu) v (Metric.ball_subset_ball hr'_le hv), ?_⟩
    intro A _
    let E : Set (Space d) := {u ∈ Metric.ball 0 (r' / 2) | Ψ u ∈ A}
    have hproj_sub : E ⊆ (fun y => π (y - x)) '' (S ∩ A) := by
      intro u hu
      have hu_2r : u ∈ Metric.ball 0 (2 * r) :=
        Metric.ball_subset_ball (by linarith [min_le_left r (rG / 2)]) hu.1
      have hu_rG : u ∈ Metric.ball 0 rG :=
        Metric.ball_subset_ball (by linarith [min_le_right r (rG / 2)]) hu.1
      have hgraph := hφ_graph u hu_2r
      have hGu : 0 < G (Ψ u) := hrG_sub hu_rG
      have hΨS : Ψ u ∈ S := (hmem (Ψ u) hgraph.1).mpr ⟨hgraph.2, le_of_lt hGu⟩
      refine ⟨Ψ u, ⟨hΨS, hu.2⟩, ?_⟩
      have hπ_ν : π ν = 0 := by
        have h2 := hdecomp ν
        have h3 : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
        rw [h3, one_smul] at h2
        have h4 : ι (π ν) = 0 := add_right_cancel (b := ν) (by simpa using h2)
        exact ι.injective (by rwa [map_zero])
      have h1 : Ψ u - x = ι u + φ u • ν := by simp only [Ψ]; abel
      dsimp only
      rw [h1, map_add, map_smul, hπ_ι, hπ_ν, smul_zero, add_zero]
    have hproj_lip : LipschitzWith 1 (fun y : Space n => π (y - x)) := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have h1 : π (y₁ - x) - π (y₂ - x) = π (y₁ - y₂) := by
        rw [← map_sub]; congr 1; abel
      rw [h1]
      exact hπ_norm (y₁ - y₂)
    rw [hd_cast, ENNReal.ofReal_one, one_mul]
    calc volume E ≤ Measure.hausdorffMeasure (d : ℝ) E := (euclidean_hausdorff_bounds d E).1
      _ ≤ Measure.hausdorffMeasure (d : ℝ) ((fun y => π (y - x)) '' (S ∩ A)) :=
          measure_mono hproj_sub
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (d : ℝ) * Measure.hausdorffMeasure (d : ℝ) (S ∩ A) :=
          hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d) (S ∩ A)
      _ = Measure.hausdorffMeasure (d : ℝ) (S ∩ A) := by simp
