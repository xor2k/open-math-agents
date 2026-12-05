import OMAStatements.S_mo_372837
open OMA.S_mo_372837
open Set Filter MeasureTheory Topology
open scoped ENNReal ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : TopologicalSpace.Opens E}

lemma mo372_mul_smooth (a : E → ℝ) (ha : ContDiffOn ℝ (↑(⊤ : ENat)) a (B : Set E))
    (φ : TestFunction B ℝ ⊤) : ContDiff ℝ (↑(⊤ : ENat)) (fun x => a x * φ x) := by
  apply contDiffOn_univ.mp
  intro x _
  apply ContDiffAt.contDiffWithinAt
  by_cases hx : x ∈ (B : Set E)
  · exact (ha.contDiffAt (B.isOpen.mem_nhds hx)).mul φ.contDiff.contDiffAt
  · have hh : (tsupport φ)ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hx (φ.tsupport_subset h))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hh] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

lemma mo372_mul_support (a : E → ℝ) (φ : TestFunction B ℝ ⊤) :
    tsupport (fun x => a x * φ x) ⊆ tsupport φ := by
  apply closure_mono
  intro x hx
  exact fun h => hx (by simp [show φ x = 0 from h])

lemma mo372_bound {f : E → ℝ} (hf : ContDiff ℝ (↑(⊤ : ENat)) f)
    (hc : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hf.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ENat) ≤ ⊤))).bounded_above_of_compact_support
    (hc.iteratedFDeriv k)
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

lemma mo372_taylor {f : E → ℝ} {k : ℕ} (hf : ContDiff ℝ (↑(⊤ : ENat)) f)
    (hz : ∀ i < k, iteratedFDeriv ℝ i f 0 = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C)
    (l : ℕ) (hl : l ≤ k) :
    ∀ x, ‖iteratedFDeriv ℝ (k - l) f x‖ ≤ C * ‖x‖ ^ l := by
  induction l with
  | zero => simpa using hb
  | succ l ih =>
    have hlk : l ≤ k := by omega
    let j := k - (l + 1)
    have hj : j < k := by dsimp [j]; omega
    have hj' : j + 1 = k - l := by dsimp [j]; omega
    intro x
    have hd : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast (WithTop.coe_lt_top (a := j)))
    have hh := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y)
      (C := C * ‖x‖ ^ l) (x := 0) (y := x)
      (fun y hy => by
        rw [norm_fderiv_iteratedFDeriv, hj']
        exact (ih hlk y).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (by simpa [Metric.mem_closedBall, dist_zero_right] using hy) _) hC))
      (by simpa [Metric.mem_closedBall] using norm_nonneg x) (by simp [Metric.mem_closedBall, dist_zero_right])
    simpa [j, hz j hj, pow_succ, mul_assoc] using hh

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]

noncomputable def mo372_bump : ContDiffBump (0 : E) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def mo372_cut (c : ℝ) (x : E) : ℝ :=
  (mo372_bump : ContDiffBump (0 : E)) (c • x)

lemma mo372_cut_smooth (c : ℝ) :
    ContDiff ℝ (↑(⊤ : ENat)) (mo372_cut (E := E) c) := by
  exact mo372_bump.contDiff.comp (contDiff_const.smul contDiff_id)

lemma mo372_cut_support {c : ℝ} (hc : 0 < c) :
    tsupport (mo372_cut (E := E) c) ⊆ Metric.closedBall 0 c⁻¹ := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hh : c • x ∈ Function.support ((mo372_bump : ContDiffBump (0 : E)) : E → ℝ) := hx
  rw [ContDiffBump.support_eq] at hh
  have h : c * ‖x‖ < 1 := by
    simpa [mo372_bump, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc] using hh
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using h.le) |>.trans_eq (one_div c)

lemma mo372_cut_one {c : ℝ} (hc : 0 < c) :
    mo372_cut (E := E) c =ᶠ[𝓝 0] (fun _ => 1) := by
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos (by norm_num : 0 < (1:ℝ)/2) hc)]
    with x hx
  apply ContDiffBump.one_of_mem_closedBall
  change dist (c • x) 0 ≤ (1 : ℝ) / 2
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_comm]
  exact ((lt_div_iff₀ hc).1 (by simpa [Metric.mem_ball, dist_zero_right] using hx)).le

lemma mo372_cut_bound {f : E → ℝ} {k : ℕ} (hf : ContDiff ℝ (↑(⊤ : ENat)) f)
    (hs : HasCompactSupport f) (hz : ∀ i < k, iteratedFDeriv ℝ i f 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c > (0 : ℝ), ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => mo372_cut c y * f y) x‖ ≤ C := by
  classical
  obtain ⟨A, hA, hAb⟩ := mo372_bound hf hs k
  have hbc : HasCompactSupport ((mo372_bump : ContDiffBump (0 : E)) : E → ℝ) := by
    rw [HasCompactSupport, ContDiffBump.tsupport_eq]
    exact isCompact_closedBall _ _
  choose C hC hCb using fun i : ℕ => mo372_bound mo372_bump.contDiff hbc i
  refine ⟨∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * C i * A, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) hA
  intro c hc x
  by_cases hx : x ∈ Metric.closedBall (0 : E) c⁻¹
  · have hhx : ‖x‖ ≤ c⁻¹ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    refine (norm_iteratedFDeriv_mul_le (mo372_cut_smooth c) hf x (by exact_mod_cast (le_top : (k : ENat) ≤ ⊤))).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    have hik : i ≤ k := by simpa using hi
    have hcut : ‖iteratedFDeriv ℝ i (mo372_cut (E := E) c) x‖ ≤ c ^ i * C i := by
      unfold mo372_cut
      rw [iteratedFDeriv_comp_const_smul c (mo372_bump.contDiff.of_le
        (by exact_mod_cast (le_top : (i : ENat) ≤ ⊤))), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hc.le _)]
      exact mul_le_mul_of_nonneg_left (hCb i _) (pow_nonneg hc.le _)
    have hfb : ‖iteratedFDeriv ℝ (k - i) f x‖ ≤ A * (c⁻¹) ^ i :=
      (mo372_taylor hf hz hA hAb i hik x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hhx _) hA)
    calc
      _ ≤ (k.choose i : ℝ) * (c ^ i * C i) * (A * (c⁻¹) ^ i) := by
        have hiC := hC i
        gcongr
      _ = _ := by
        rw [inv_pow]
        have hne : c ^ i ≠ 0 := pow_ne_zero _ hc.ne'
        field_simp
  · have ha : x ∉ tsupport (fun y => mo372_cut c y * f y) := by
      apply mt (fun h => mo372_cut_support hc (closure_mono ?_ h)) hx
      exact fun y hy h => hy (by simp [show mo372_cut c y = 0 from h])
    rw [image_eq_zero_of_notMem_tsupport (fun h => ha (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) k h)), norm_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) hA

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : TopologicalSpace.Opens E}

lemma mo372_vanish {D : TestFunction B ℝ ⊤ → ℝ} {S : Set E}
    (h : Distribution.IsVanishingOn D S) (φ : TestFunction B ℝ ⊤)
    (hφ : tsupport φ ⊆ S) : D φ = 0 := by
  exact h φ hφ

lemma mo372_eval {k : ℕ} (v : Fin k → E) :
    Continuous (fun p : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ => p v) := by
  fun_prop

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} {u : E → ℝ} {B : TopologicalSpace.Opens E}

lemma mo372_pair_integrable {f : E → ℝ} (hf : ContDiff ℝ (↑(⊤ : ENat)) f)
    (hs : HasCompactSupport f) (hu : Integrable u μ) {k : ℕ} (v : Fin k → E) :
    Integrable (fun x => u x * iteratedFDeriv ℝ k f x v) μ := by
  obtain ⟨C, hC, hCb⟩ := mo372_bound hf hs k
  have hh := hf.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ENat) ≤ ⊤))
  apply hu.mul_bdd ((mo372_eval v).comp hh).aestronglyMeasurable
    (c := C * ∏ j, ‖v j‖)
  exact ae_of_all _ fun x => ((iteratedFDeriv ℝ k f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hCb x) (by positivity))

noncomputable def mo372_pairLM (hu : Integrable u μ) (a : E → ℝ)
    (ha : ContDiffOn ℝ (↑(⊤ : ENat)) a (B : Set E)) {k : ℕ} (v : Fin k → E) :
    TestFunction B ℝ ⊤ →ₗ[ℝ] ℝ where
  toFun := fun φ => ∫ x, u x * iteratedFDeriv ℝ k (fun y => a y * φ y) x v ∂μ
  map_add' φ ψ := by
    have hh : (fun y => a y * (φ + ψ) y) = (fun y => a y * φ y) + (fun y => a y * ψ y) := by
      funext y
      change a y * (φ y + ψ y) = a y * φ y + a y * ψ y
      ring
    change (∫ x, u x * iteratedFDeriv ℝ k (fun y => a y * (φ + ψ) y) x v ∂μ) = _
    rw [hh, iteratedFDeriv_add ((mo372_mul_smooth a ha φ).of_le
      (by exact_mod_cast (le_top : (k : ENat) ≤ ⊤))) ((mo372_mul_smooth a ha ψ).of_le
      (by exact_mod_cast (le_top : (k : ENat) ≤ ⊤)))]
    simp only [Pi.add_apply, ContinuousMultilinearMap.add_apply, mul_add]
    exact integral_add
      (mo372_pair_integrable (mo372_mul_smooth a ha φ) φ.hasCompactSupport.mul_left hu v)
      (mo372_pair_integrable (mo372_mul_smooth a ha ψ) ψ.hasCompactSupport.mul_left hu v)
  map_smul' c φ := by
    have hh : (fun y => a y * (c • φ) y) = c • (fun y => a y * φ y) := by
      funext y
      change a y * (c * φ y) = c * (a y * φ y)
      ring
    change (∫ x, u x * iteratedFDeriv ℝ k (fun y => a y * (c • φ) y) x v ∂μ) =
      c * ∫ x, u x * iteratedFDeriv ℝ k (fun y => a y * φ y) x v ∂μ
    rw [hh, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change u x * iteratedFDeriv ℝ k (c • (fun y => a y * φ y)) x v =
        c * (u x * iteratedFDeriv ℝ k (fun y => a y * φ y) x v)
      rw [iteratedFDeriv_const_smul_apply (a := c) (i := k) (x := x) ((mo372_mul_smooth a ha φ).of_le
        (by exact_mod_cast (le_top : (k : ENat) ≤ ⊤))).contDiffAt,
        ContinuousMultilinearMap.smul_apply, smul_eq_mul]
      ring

lemma mo372_mul_jet (a : E → ℝ) (ha : ContDiffOn ℝ (↑(⊤ : ENat)) a (B : Set E))
    (h0 : (0 : E) ∈ (B : Set E)) (φ : TestFunction B ℝ ⊤) {k : ℕ}
    (hz : ∀ i < k, iteratedFDeriv ℝ i φ 0 = 0) :
    ∀ i < k, iteratedFDeriv ℝ i (fun x => a x * φ x) 0 = 0 := by
  intro i hi
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  rw [← iteratedFDerivWithin_of_isOpen i B.isOpen h0]
  refine (norm_iteratedFDerivWithin_mul_le ha φ.contDiff.contDiffOn
    B.isOpen.uniqueDiffOn h0 (by exact_mod_cast (le_top : (i : ENat) ≤ ⊤))).trans ?_
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro j hj
  rw [iteratedFDerivWithin_of_isOpen (i-j) B.isOpen h0, hz _ (by omega), norm_zero, mul_zero]

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} {u : E → ℝ} {B : TopologicalSpace.Opens E}

set_option maxHeartbeats 1500000 in
lemma mo372_pair_limit (hu : Integrable u μ) (hμ : μ {0} = 0)
    {f : E → ℝ} (hf : ContDiff ℝ (↑(⊤ : ENat)) f) (hs : HasCompactSupport f)
    {k : ℕ} (hz : ∀ i < k, iteratedFDeriv ℝ i f 0 = 0) (v : Fin k → E) :
    Tendsto (fun n : ℕ => ∫ x, u x *
      iteratedFDeriv ℝ k (fun y => mo372_cut ((n : ℝ) + 2) y * f y) x v ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hCb⟩ := mo372_cut_bound hf hs hz
  let A := C * ∏ j, ‖v j‖
  let F (n : ℕ) (x : E) := u x *
    iteratedFDeriv ℝ k (fun y => mo372_cut ((n : ℝ) + 2) y * f y) x v
  have hint (n : ℕ) : Integrable (F n) μ :=
    mo372_pair_integrable ((mo372_cut_smooth _).mul hf) hs.mul_left hu v
  have hh : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : E, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => A * ‖u x‖)
      (fun n => (hint n).aestronglyMeasurable) (hu.norm.const_mul A) ?_ ?_
    · intro n
      apply ae_of_all
      intro x
      change ‖u x * iteratedFDeriv ℝ k (fun y => mo372_cut ((n : ℝ) + 2) y * f y) x v‖ ≤ A * ‖u x‖
      rw [norm_mul, mul_comm A]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((iteratedFDeriv ℝ k (fun y => mo372_cut ((n : ℝ) + 2) y * f y) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hCb _ (by positivity) x) (by positivity))
    · have hne : ∀ᵐ x ∂μ, x ≠ (0 : E) := by
        rw [ae_iff]
        simpa using hμ
      filter_upwards [hne] with x hx
      have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hc : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [(tendsto_atTop.1 hc) (‖x‖⁻¹ + 1)] with n hn
      have hpos : 0 < (n : ℝ) + 2 := by positivity
      have hfar : x ∉ Metric.closedBall (0 : E) ((n : ℝ) + 2)⁻¹ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le, ← one_div]
        apply (div_lt_iff₀ hpos).2
        have hprod := mul_lt_mul_of_pos_right (show ‖x‖⁻¹ < (n : ℝ) + 2 by linarith) hp
        rwa [inv_mul_cancel₀ hp.ne', mul_comm] at hprod
      have hsmall : x ∉ tsupport (fun y => mo372_cut ((n : ℝ) + 2) y * f y) := by
        apply mt (fun h => mo372_cut_support hpos (closure_mono ?_ h)) hfar
        exact fun y hy h => hy (by simp [show mo372_cut ((n : ℝ) + 2) y = 0 from h])
      unfold F
      rw [image_eq_zero_of_notMem_tsupport (fun h => hsmall
        (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) k h))]
      simp
  simpa [F] using hh

noncomputable def mo372_local (φ : TestFunction B ℝ ⊤) (c : ℝ) : TestFunction B ℝ ⊤ :=
  ⟨fun x => mo372_cut c x * φ x, (mo372_cut_smooth c).mul φ.contDiff,
    φ.hasCompactSupport.mul_left, (mo372_mul_support (mo372_cut c) φ).trans φ.tsupport_subset⟩

lemma mo372_local_eq (D : TestFunction B ℝ ⊤ →ₗ[ℝ] ℝ)
    (hD : Distribution.IsVanishingOn (fun φ => D φ) ((B : Set E) \ ({0} : Set E)))
    (φ : TestFunction B ℝ ⊤) {c : ℝ} (hc : 0 < c) : D (mo372_local φ c) = D φ := by
  have h0 : (0 : E) ∉ tsupport (φ - mo372_local φ c) := by
    have hh : ∀ᶠ x in 𝓝 (0 : E), (φ - mo372_local φ c) x = 0 := by
      filter_upwards [mo372_cut_one (E := E) hc] with x hx
      change φ x - mo372_cut c x * φ x = 0
      rw [show mo372_cut c x = 1 from hx, one_mul, sub_self]
    intro h
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 h _ hh
    exact hx' hx
  have h := mo372_vanish hD (φ - mo372_local φ c) (fun x hx =>
    ⟨(φ - mo372_local φ c).tsupport_subset hx, fun h => h0 ((Set.mem_singleton_iff.mp h) ▸ hx)⟩)
  change D (φ - mo372_local φ c) = 0 at h
  exact (sub_eq_zero.mp (by simpa only [map_sub] using h)).symm

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : TopologicalSpace.Opens E}

noncomputable def mo372_evalDeriv (m : ENat) (k : ℕ) (hk : k ≤ m) :
    TestFunction B ℝ m →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ :=
  TestFunction.limitCLM ℝ (fun φ => iteratedFDeriv ℝ k φ 0)
    (fun K _ => (BoundedContinuousFunction.evalCLM ℝ 0).comp
      (ContDiffMapSupportedIn.structureMapCLM ℝ m k)) (by
        intro K hK f
        simpa [ContDiffMapSupportedIn.structureMapCLM_apply, hk])

lemma mo372_evalDeriv_apply (m : ENat) (k : ℕ) (hk : k ≤ m) (φ : TestFunction B ℝ m) :
    mo372_evalDeriv m k hk φ = iteratedFDeriv ℝ k φ 0 := by
  rfl

lemma mo372_multilinear_fd (n k : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) ℝ →ₗ[ℝ]
      ((Fin k → Fin n) → ℝ) :=
    { toFun := fun f i => f (fun j => b (i j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective L
  intro f g h
  have he : f.toMultilinearMap = g.toMultilinearMap :=
    Module.Basis.ext_multilinear (fun _ => b) (fun i => congrFun h i)
  ext v
  exact congrArg (fun p : MultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) ℝ => p v) he

lemma mo372_extend {X Y V : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V]
    (D : X →ₗ[ℝ] ℝ) (J : X →ₗ[ℝ] V) (J' : Y →L[ℝ] V) (A : X → Y)
    (hJ : ∀ x, J' (A x) = J x) (hD : J.ker ≤ D.ker) :
    ∃ T : Y →L[ℝ] ℝ, ∀ x, T (A x) = D x := by
  let Q : J.range →ₗ[ℝ] ℝ :=
    (J.ker.liftQ D hD).comp J.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := Q.exists_extend
  let G : V →L[ℝ] ℝ := ⟨g, g.continuous_of_finiteDimensional⟩
  refine ⟨G.comp J', fun x => ?_⟩
  change g (J' (A x)) = D x
  rw [hJ]
  have h := LinearMap.congr_fun hg (J.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa [Q, LinearMap.quotKerEquivRange_apply_mk] using h

end

abbrev mo372_E (n : ℕ) := EuclideanSpace ℝ (Fin n)

section
variable {n N : ℕ} {B : TopologicalSpace.Opens (mo372_E n)}
variable {a : (k : Fin (N + 1)) → (Fin k.val → Fin n) → mo372_E n → ℝ}
variable {u : mo372_E n → ℝ}
variable {μ : Measure (mo372_E n)}
variable (ha : ∀ k i, ContDiffOn ℝ (↑(⊤ : ENat)) (a k i) (B : Set (mo372_E n)))
variable (hu : Integrable u μ)

noncomputable def mo372_operator : TestFunction B ℝ ⊤ →ₗ[ℝ] ℝ :=
  ∑ k : Fin (N + 1), ∑ i : Fin k.val → Fin n,
    (-1 : ℝ) ^ k.val • mo372_pairLM hu (a k i) (ha k i)
      (fun j => EuclideanSpace.single (i j) 1)

lemma mo372_operator_apply (φ : TestFunction B ℝ ⊤) :
    mo372_operator ha hu φ = ∑ k : Fin (N + 1), ∑ i : Fin k.val → Fin n,
      (-1 : ℝ) ^ k.val * ∫ x, u x * iteratedFDeriv ℝ k.val (fun y => a k i y * φ y) x
        (fun j => EuclideanSpace.single (i j) 1) ∂μ := by
  simp [mo372_operator, mo372_pairLM, LinearMap.sum_apply]

set_option maxHeartbeats 1200000 in
lemma mo372_operator_within (φ : TestFunction B ℝ ⊤)
    (hu' : Integrable u (volume.restrict (B : Set (mo372_E n)))) :
    mo372_operator ha hu' φ =
      ∫ x, u x * ∑ k : Fin (N + 1), ∑ i : Fin k.val → Fin n,
        (-1 : ℝ) ^ k.val * iteratedFDerivWithin ℝ k.val (fun y => a k i y * φ y)
          (B : Set (mo372_E n)) x (fun j => EuclideanSpace.single (i j) 1)
          ∂(volume.restrict (B : Set (mo372_E n))) := by
  classical
  let μ' := volume.restrict (B : Set (mo372_E n))
  let F (k : Fin (N + 1)) (i : Fin k.val → Fin n) (x : mo372_E n) :=
    (-1 : ℝ) ^ k.val * (u x * iteratedFDeriv ℝ k.val (fun y => a k i y * φ y) x
      (fun j => EuclideanSpace.single (i j) 1))
  have hFi (k i) : Integrable (F k i) μ' :=
    (mo372_pair_integrable (mo372_mul_smooth _ (ha k i) φ) φ.hasCompactSupport.mul_left
      hu' _).const_mul _
  calc
    _ = ∑ k : Fin (N + 1), ∑ i : Fin k.val → Fin n, ∫ x, F k i x ∂μ' := by
      rw [mo372_operator_apply]
      simp only [F, integral_const_mul]
      rfl
    _ = ∫ x, ∑ k : Fin (N + 1), ∑ i : Fin k.val → Fin n, F k i x ∂μ' := by
      rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ => hFi k i))]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (integral_finsetSum _ (fun i _ => hFi k i)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem B.isOpen.measurableSet (μ := (volume : Measure (mo372_E n)))] with x hx
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedFDerivWithin_of_isOpen k.val B.isOpen hx]
      dsimp [F]
      ring

set_option maxHeartbeats 1500000 in
lemma mo372_operator_zero
    (hμ : μ {0} = 0) (h0 : (0 : mo372_E n) ∈ (B : Set (mo372_E n)))
    (hD : Distribution.IsVanishingOn (fun φ => mo372_operator ha hu φ)
      ((B : Set (mo372_E n)) \ ({0} : Set (mo372_E n))))
    (φ : TestFunction B ℝ ⊤) (hz : ∀ i < N, iteratedFDeriv ℝ i φ 0 = 0) :
    mo372_operator ha hu φ = 0 := by
  have heq (k : Fin (N + 1)) (i : Fin k.val → Fin n) (c : ℝ) :
      (fun y => a k i y * mo372_local φ c y) =
      (fun y => mo372_cut c y * (a k i y * φ y)) := by
    funext y
    change a k i y * (mo372_cut c y * φ y) = mo372_cut c y * (a k i y * φ y)
    ring
  have hlim : Tendsto (fun j : ℕ => mo372_operator ha hu (mo372_local φ ((j : ℝ) + 2))) atTop (𝓝 0) := by
    simp only [mo372_operator_apply, heq]
    have hl := tendsto_finsetSum (Finset.univ : Finset (Fin (N + 1)))
      (a := fun _ => (0 : ℝ)) (fun k _ => by
        have hkl := tendsto_finsetSum (Finset.univ : Finset (Fin k.val → Fin n))
          (a := fun _ => (0 : ℝ)) (fun i _ => by
            have hz' : ∀ j < k.val, iteratedFDeriv ℝ j φ 0 = 0 :=
              fun j hj => hz j (by have := k.isLt; omega)
            have h := (mo372_pair_limit hu hμ (mo372_mul_smooth _ (ha k i) φ)
              φ.hasCompactSupport.mul_left (mo372_mul_jet _ (ha k i) h0 φ hz')
              (fun j => EuclideanSpace.single (i j) 1)).const_mul ((-1 : ℝ) ^ k.val)
            simpa only [mul_zero] using h)
        simpa only [Finset.sum_const_zero] using hkl)
    simpa only [Finset.sum_const_zero] using hl
  apply (tendsto_const_nhds_iff (l := (atTop : Filter ℕ))).mp
  apply hlim.congr' (Eventually.of_forall fun j => ?_)
  exact mo372_local_eq (mo372_operator ha hu) hD φ (by positivity)

end

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_372837.main := by
  intro n N hn
  dsimp only
  intro a u ha _ hu hD
  let B : TopologicalSpace.Opens (mo372_E n) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let D : TestFunction B ℝ ⊤ →ₗ[ℝ] ℝ := mo372_operator ha hu
  have h0 : (0 : mo372_E n) ∈ (B : Set (mo372_E n)) := by
    change (0 : mo372_E n) ∈ Metric.ball 0 1
    simp
  have hμ : (volume.restrict (B : Set (mo372_E n))) {0} = 0 := measure_singleton _
  have hD' : Distribution.IsVanishingOn (fun φ => D φ)
      ((B : Set (mo372_E n)) \ ({0} : Set (mo372_E n))) := by
    simpa only [D, mo372_operator_within] using hD
  have hz (φ : TestFunction B ℝ ⊤) (hφ : ∀ i < N, iteratedFDeriv ℝ i φ 0 = 0) : D φ = 0 :=
    mo372_operator_zero ha hu hμ h0 hD' φ hφ
  cases N with
  | zero =>
    left
    intro φ
    rw [← mo372_operator_within ha φ hu]
    exact hz φ (fun i hi => (Nat.not_lt_zero i hi).elim)
  | succ m =>
    right
    let V := (i : Fin (m + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i.val => mo372_E n) ℝ
    letI : ∀ i : Fin (m + 1), FiniteDimensional ℝ
        (ContinuousMultilinearMap ℝ (fun _ : Fin i.val => mo372_E n) ℝ) :=
      fun i => mo372_multilinear_fd n i.val
    let J : TestFunction B ℝ ⊤ →L[ℝ] V :=
      ContinuousLinearMap.pi (fun i => mo372_evalDeriv ⊤ i.val le_top)
    let J' : TestFunction B ℝ (m : ENat) →L[ℝ] V :=
      ContinuousLinearMap.pi (fun i => mo372_evalDeriv (m : ENat) i.val (by
        exact_mod_cast (Nat.le_of_lt_succ i.isLt)))
    let A : TestFunction B ℝ ⊤ →L[ℝ] TestFunction B ℝ (m : ENat) := TestFunction.monoCLM ℝ
    have hJ (φ : TestFunction B ℝ ⊤) : J' (A φ) = J.toLinearMap φ := by
      funext i
      change mo372_evalDeriv (m : ENat) i.val (by exact_mod_cast (Nat.le_of_lt_succ i.isLt))
        (A φ) = mo372_evalDeriv ⊤ i.val le_top φ
      simp only [mo372_evalDeriv_apply]
      simp [A, TestFunction.monoCLM_apply]
    have hker : J.toLinearMap.ker ≤ D.ker := by
      intro φ hφ
      apply LinearMap.mem_ker.mpr
      apply hz
      intro i hi
      have hh := congrFun (LinearMap.mem_ker.mp hφ) (⟨i, hi⟩ : Fin (m + 1))
      change mo372_evalDeriv ⊤ i le_top φ = 0 at hh
      simpa only [mo372_evalDeriv_apply] using hh
    obtain ⟨T, hT⟩ := mo372_extend D J.toLinearMap J' A hJ hker
    refine ⟨m, Nat.lt_succ_self m, T, fun φ => ?_⟩
    rw [← mo372_operator_within ha φ hu]
    exact hT φ
