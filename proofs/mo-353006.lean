import OMAStatements.S_mo_353006
open OMA.S_mo_353006
open MeasureTheory Filter Topology Set Metric

namespace Perforated
noncomputable def base : ContDiffBump (0 : R2) := ⟨1/2, 1, by norm_num, by norm_num⟩
noncomputable def scale (p : R2) (r : ℝ) (z : R2) : ℝ := base (r⁻¹ • (z-p))
noncomputable def energy (f : R2 → ℝ) (z : R2) : ℝ :=
  (f z)^2 + ‖fderiv ℝ f z‖^2

lemma diff_scale (p : R2) (r : ℝ) : ContDiff ℝ 1 (scale p r) :=
  by
  unfold scale
  exact base.contDiff.comp ((contDiff_id.sub (contDiff_const (c := p))).const_smul r⁻¹)

lemma scale_one {p z : R2} {r : ℝ} (hr : 0 < r) (hz : dist z p ≤ r/2) :
    scale p r z = 1 := by
  apply base.one_of_mem_closedBall
  change dist (r⁻¹ • (z - p)) 0 ≤ 1/2
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm, inv_mul_le_iff₀ hr]
  linarith

lemma scale_zero {p z : R2} {r : ℝ} (hr : 0 < r) (hz : r ≤ dist z p) :
    scale p r z = 0 := by
  apply base.zero_of_le_dist
  change 1 ≤ dist (r⁻¹ • (z - p)) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), le_inv_mul_iff₀ hr]
  simpa [dist_eq_norm] using hz

lemma deriv_const_near {f : R2 → ℝ} {z : R2} {c : ℝ}
    (h : f =ᶠ[𝓝 z] fun _ => c) : fderiv ℝ f z = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply _

lemma scale_deriv_zero {p z : R2} {r : ℝ} (hr : 0 < r)
    (hz : dist z p < r/2 ∨ r < dist z p) : fderiv ℝ (scale p r) z = 0 := by
  rcases hz with h | h
  · apply deriv_const_near (c := 1)
    filter_upwards [(isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds h] with w hw
    exact scale_one hr (le_of_lt hw)
  · apply deriv_const_near (c := 0)
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds h] with w hw
    exact scale_zero hr (le_of_lt hw)

lemma compact_of_ball {f : R2 → ℝ} {p : R2} {r : ℝ}
    (h : ∀ z, r < dist z p → f z = 0) : HasCompactSupport f := by
  apply (isCompact_closedBall p r).of_isClosed_subset (isClosed_closure)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  exact le_of_not_gt (fun hz' => hz (h z hz'))

lemma energy_integrable {f : R2 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (energy f) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hf.continuous.pow 2).add ((hf.continuous_fderiv (by norm_num)).norm.pow 2)
  · unfold energy
    simp only [pow_two]
    exact (hc.mul_left (f := f)).add ((hc.fderiv ℝ).norm.mul_left (f := fun z => ‖fderiv ℝ f z‖))

lemma base_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖fderiv ℝ (base : R2 → ℝ) z‖ ≤ K := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : R2) 1).exists_bound_of_continuousOn
    (base.contDiff.continuous_fderiv (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).continuousOn
  refine ⟨max C 0, le_max_right .., fun z => ?_⟩
  by_cases hz : z ∈ closedBall (0 : R2) 1
  · exact (hC z hz).trans (le_max_left ..)
  · have hh : (base : R2 → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      exact base.zero_of_le_dist (le_of_not_ge hw)
    rw [deriv_const_near hh, norm_zero]
    exact le_max_right .. 

lemma scale_deriv_bound {K : ℝ} (hK : ∀ z, ‖fderiv ℝ (base : R2 → ℝ) z‖ ≤ K)
    (p z : R2) {r : ℝ} (hr : 0 < r) : ‖fderiv ℝ (scale p r) z‖ ≤ K * r⁻¹ := by
  let L : R2 →L[ℝ] R2 := r⁻¹ • ContinuousLinearMap.id ℝ R2
  have hd : HasFDerivAt (fun w : R2 => r⁻¹ • (w-p)) L z := by
    exact (((hasFDerivAt_id z).sub_const p).const_smul r⁻¹)
  have he := ((base.contDiff.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    (r⁻¹ • (z-p))).hasFDerivAt.comp z hd).fderiv
  change fderiv ℝ (scale p r) z = _ at he
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa [L, norm_smul, Real.norm_eq_abs, abs_of_pos hr] using
    (mul_le_mul_of_nonneg_right (hK (r⁻¹ • (z-p))) (inv_nonneg.mpr hr.le))

noncomputable def ballFactor : ℝ := √Real.pi ^ 2 / Real.Gamma 2
lemma ballFactor_nonneg : 0 ≤ ballFactor := by
  unfold ballFactor
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one]
  positivity

lemma ball_real (p : R2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall p r) = r^2 * ballFactor := by
  rw [Measure.real, EuclideanSpace.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  norm_num [ballFactor, ENNReal.toReal_ofReal ballFactor_nonneg]

lemma scale_energy_deriv {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ z, ‖fderiv ℝ (base : R2 → ℝ) z‖ ≤ K)
    (p : R2) {r : ℝ} (hr : 0 < r) :
    (∫ z, ‖fderiv ℝ (scale p r) z‖^2) ≤ K^2 * ballFactor := by
  let f := fun z => ‖fderiv ℝ (scale p r) z‖^2
  have hc : HasCompactSupport (fderiv ℝ (scale p r)) :=
    (compact_of_ball (p := p) (fun z hz => scale_zero hr (le_of_lt hz))).fderiv ℝ
  have hf : Integrable f := ((diff_scale p r).continuous_fderiv (by norm_num)).norm.pow 2
    |>.integrable_of_hasCompactSupport (by simpa [f, pow_two] using hc.norm.mul_left (f := fun z => ‖fderiv ℝ (scale p r) z‖))
  have hi : f = (closedBall p r).indicator f := by
    funext z
    by_cases hz : z ∈ closedBall p r
    · simp [hz]
    · simp [hz, f, scale_deriv_zero hr (Or.inr (lt_of_not_ge hz))]
  calc
    (∫ z, f z) = ∫ z in closedBall p r, f z := by
      rw [← integral_indicator measurableSet_closedBall, ← hi]
    _ ≤ ∫ _ in closedBall p r, (K * r⁻¹)^2 := by
      apply setIntegral_mono_on hf.integrableOn (integrableOn_const (measure_closedBall_lt_top.ne)) measurableSet_closedBall
      intro z _
      exact pow_le_pow_left₀ (norm_nonneg _) (scale_deriv_bound hK p z hr) 2
    _ = K^2 * ballFactor := by
      rw [setIntegral_const, ball_real p hr.le, smul_eq_mul]
      field_simp
      <;> ring

lemma norm_sum_sq {A : Type*} [SeminormedAddCommGroup A] (s : Finset ℕ) (f : ℕ → A)
    (h : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    ‖∑ i ∈ s, f i‖^2 ≤ ∑ i ∈ s, ‖f i‖^2 := by
  classical
  by_cases hh : ∃ k ∈ s, f k ≠ 0
  · obtain ⟨k,hks,hk⟩ := hh
    rw [Finset.sum_eq_single k (fun j _ hj => by by_contra hn; exact hj (h j k hn hk))
      (fun hn => (hn hks).elim)]
    exact Finset.single_le_sum (f := fun i => ‖f i‖^2) (fun i _ => sq_nonneg _) hks
  · have hz : (∑ i ∈ s, f i) = 0 := Finset.sum_eq_zero (fun k hk => by
      by_contra hn; exact hh ⟨k,hk,hn⟩)
    simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma small_bump (p : R2) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ (r : ℝ) (f : R2 → ℝ), 0 < r ∧ r < R ∧ ContDiff ℝ 1 f ∧
      (∀ z, dist z p < r → f z = 1) ∧ (∀ z, R < dist z p → f z = 0) ∧
      (∫ z, energy f z) ≤ ε := by
  obtain ⟨K,hK₀,hK⟩ := base_bound
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * (K^2 * ballFactor) / ε))
  have hN₀ : (0 : ℝ) < N := lt_trans zero_lt_one ((le_max_left ..).trans_lt hN)
  have hNB : K^2 * ballFactor / N < ε / 2 := by
    have hh := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hN)
    apply (div_lt_iff₀ hN₀).mpr
    nlinarith
  obtain ⟨δ,hδ,hδR,hδE⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ δ^2 * ballFactor < ε/2 := by
    have ho : IsOpen {d : ℝ | d < R ∧ d^2 * ballFactor < ε/2} :=
      (isOpen_lt continuous_id continuous_const).inter
        (isOpen_lt ((continuous_id.pow 2).mul continuous_const) continuous_const)
    have hz : (0 : ℝ) ∈ {d : ℝ | d < R ∧ d^2 * ballFactor < ε/2} := by
      simpa using And.intro hR (show 0 < ε/2 by positivity)
    obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
    have hm : a/2 ∈ ball (0 : ℝ) a := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    exact ⟨a/2, by positivity, hs hm⟩
  let ρ := fun i : ℕ => δ * (1/4 : ℝ)^i
  have hp (i : ℕ) : 0 < ρ i := by dsimp [ρ]; positivity
  have hstep {i j : ℕ} (h : i < j) : ρ j ≤ ρ i / 4 := by
    have hh := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/4 by norm_num)
      (show (1:ℝ)/4 ≤ 1 by norm_num) (show i+1 ≤ j by omega)
    dsimp [ρ]
    rw [pow_succ] at hh
    linarith [mul_le_mul_of_nonneg_left hh hδ.le]
  have hρ (i : ℕ) : ρ i ≤ δ := by
    dsimp [ρ]
    exact mul_le_of_le_one_right hδ.le (pow_le_one₀ (by norm_num) (by norm_num))
  let F := fun i : ℕ => scale p (ρ i)
  let f := fun z : R2 => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F i z
  have hdF (i : ℕ) : ContDiff ℝ 1 (F i) := diff_scale .. 
  have hf : ContDiff ℝ 1 f := contDiff_const.mul (ContDiff.sum (fun i _ => hdF i))
  have hc : HasCompactSupport f := compact_of_ball (p := p) (r := δ) (fun z hz => by
    change (N : ℝ)⁻¹ * (∑ i ∈ Finset.range N, F i z) = 0
    rw [Finset.sum_eq_zero (fun i _ => scale_zero (hp i) ((hρ i).trans hz.le)), mul_zero])
  have hfc (z : R2) : 0 ≤ f z ∧ f z ≤ 1 := by
    change 0 ≤ (N : ℝ)⁻¹ * _ ∧ (N : ℝ)⁻¹ * _ ≤ 1
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hN₀.le) (Finset.sum_nonneg (fun _ _ => base.nonneg))
    · rw [inv_mul_le_iff₀ hN₀, mul_one]
      calc
        _ ≤ ∑ _ ∈ Finset.range N, (1:ℝ) := Finset.sum_le_sum (fun _ _ => base.le_one)
        _ = _ := by simp
  have hfval : (∫ z, (f z)^2) ≤ δ^2 * ballFactor := by
    have hi : (fun z => (f z)^2) = (closedBall p δ).indicator (fun z => (f z)^2) := by
      funext z
      by_cases hz : z ∈ closedBall p δ
      · simp [hz]
      · have hh : f z = 0 := by
          change (N : ℝ)⁻¹ * (∑ i ∈ Finset.range N, F i z) = 0
          rw [Finset.sum_eq_zero (fun i _ => scale_zero (hp i) ((hρ i).trans (lt_of_not_ge hz).le)), mul_zero]
        simp [hz, hh]
    calc
      _ = ∫ z in closedBall p δ, (f z)^2 := by rw [← integral_indicator measurableSet_closedBall, ← hi]
      _ ≤ ∫ _ in closedBall p δ, (1:ℝ) := by
        apply setIntegral_mono_on ((hf.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall ..))
          (integrableOn_const (measure_closedBall_lt_top.ne)) measurableSet_closedBall
        intro z _
        change (f z)^2 ≤ 1
        nlinarith [(hfc z).1, (hfc z).2, mul_nonneg (hfc z).1 (sub_nonneg.mpr (hfc z).2)]
      _ = _ := by rw [setIntegral_const, ball_real p hδ.le, smul_eq_mul, mul_one]
  have hder (z : R2) : fderiv ℝ f z = (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, fderiv ℝ (F i) z := by
    exact ((HasFDerivAt.fun_sum (fun i (_ : i ∈ Finset.range N) =>
      ((hdF i).differentiable (by norm_num) z).hasFDerivAt)).const_smul ((N : ℝ)⁻¹)).fderiv
  have hex (z : R2) (i j : ℕ) (hi : fderiv ℝ (F i) z ≠ 0)
      (hj : fderiv ℝ (F j) z ≠ 0) : i = j := by
    have H (k) (hk : fderiv ℝ (F k) z ≠ 0) :
        ρ k / 2 ≤ dist z p ∧ dist z p ≤ ρ k :=
      ⟨le_of_not_gt (fun h => hk (scale_deriv_zero (hp k) (Or.inl h))),
       le_of_not_gt (fun h => hk (scale_deriv_zero (hp k) (Or.inr h)))⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · linarith [(H i hi).1, (H j hj).2, hstep hij, hp i]
    · exact hij
    · linarith [(H j hj).1, (H i hi).2, hstep hij, hp j]
  have hInt (i : ℕ) : Integrable (fun z => ‖fderiv ℝ (F i) z‖^2) := by
    have hh := (compact_of_ball (f := F i) (p := p) (fun z hz => scale_zero (hp i) hz.le)).fderiv ℝ
    apply ((hdF i).continuous_fderiv (by norm_num)).norm.pow 2 |>.integrable_of_hasCompactSupport
    simpa [pow_two] using hh.norm.mul_left (f := fun z => ‖fderiv ℝ (F i) z‖)
  have hfdint : Integrable (fun z => ‖fderiv ℝ f z‖^2) := by
    apply (hf.continuous_fderiv (by norm_num)).norm.pow 2 |>.integrable_of_hasCompactSupport
    simpa [pow_two] using (hc.fderiv ℝ).norm.mul_left (f := fun z => ‖fderiv ℝ f z‖)
  have hfd : (∫ z, ‖fderiv ℝ f z‖^2) ≤ K^2 * ballFactor / N := by
    calc
      _ ≤ ∫ z, ((N : ℝ)⁻¹)^2 * ∑ i ∈ Finset.range N, ‖fderiv ℝ (F i) z‖^2 := by
        apply integral_mono hfdint ((integrable_finset_sum _ (fun i _ => hInt i)).const_mul _) 
        intro z
        dsimp only
        rw [hder, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN₀), mul_pow]
        exact mul_le_mul_of_nonneg_left (norm_sum_sq _ _ (hex z)) (sq_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul, integral_finset_sum _ (fun i _ => hInt i)]
        calc
          _ ≤ ((N : ℝ)⁻¹)^2 * ∑ _ ∈ Finset.range N, (K^2 * ballFactor) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun i _ => scale_energy_deriv hK₀ hK p (hp i))) (sq_nonneg _)
          _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  refine ⟨ρ N / 2, f, by positivity, by linarith [hρ N, hp N], hf, ?_, ?_, ?_⟩
  · intro z hz
    change (N : ℝ)⁻¹ * (∑ i ∈ Finset.range N, F i z) = 1
    have hh (i : ℕ) (hi : i ∈ Finset.range N) : F i z = 1 := by
      apply scale_one (hp i)
      have := hstep (Finset.mem_range.mp hi)
      linarith [hp i]
    rw [Finset.sum_congr rfl hh]
    simp [hN₀.ne']
  · intro z hz
    change (N : ℝ)⁻¹ * (∑ i ∈ Finset.range N, F i z) = 0
    rw [Finset.sum_eq_zero (fun i _ => scale_zero (hp i) ((hρ i).trans (hδR.trans hz).le)), mul_zero]
  · have hfvint : Integrable (fun z => (f z)^2) := by
      apply (hf.continuous.pow 2).integrable_of_hasCompactSupport
      simpa [pow_two] using hc.mul_left (f := f)
    change (∫ z, (f z)^2 + ‖fderiv ℝ f z‖^2) ≤ ε
    rw [integral_add hfvint hfdint]
    linarith

noncomputable def pt (x y : ℝ) : R2 := EuclideanSpace.single 0 x + EuclideanSpace.single 1 y
noncomputable def coord : R2 ≃ᵐ ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))

lemma coord_fst (z : R2) : (coord z).1 = z.ofLp 0 := rfl
lemma coord_snd (z : R2) : (coord z).2 = z.ofLp 1 := rfl
@[simp] lemma pt_fst (x y : ℝ) : (coord (pt x y)).1 = x := by
  simp [coord_fst, pt]
@[simp] lemma pt_snd (x y : ℝ) : (coord (pt x y)).2 = y := by
  simp [coord_snd, pt]
lemma coord_inverse (x y : ℝ) : coord.symm (x,y) = pt x y := by
  apply coord.injective
  simp [Prod.ext_iff]

lemma coord_mp : MeasurePreserving coord volume ((volume : Measure ℝ).prod volume) := by
  have hh := measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))
  rw [← volume_pi] at hh
  exact hh.comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma coord_dist (a b : R2) : |(coord a).2 - (coord b).2| ≤ dist a b := by
  simpa [coord_snd, Real.norm_eq_abs, dist_eq_norm] using (PiLp.norm_apply_le (a-b) (1 : Fin 2))

lemma pt_dist (x y x' y' : ℝ) : dist (pt x y) (pt x' y') ≤ |x-x'| + |y-y'| := by
  rw [dist_eq_norm]
  have h : pt x y - pt x' y' = pt (x-x') (y-y') := by
    apply coord.injective
    apply Prod.ext
    · change (pt x y).ofLp 0 - (pt x' y').ofLp 0 = _
      simp [pt, coord_fst]
    · change (pt x y).ofLp 1 - (pt x' y').ofLp 1 = _
      simp [pt, coord_snd]
  rw [h]
  simpa [pt, PiLp.norm_single, Real.norm_eq_abs] using
    (norm_add_le (EuclideanSpace.single (0 : Fin 2) (x-x')) (EuclideanSpace.single 1 (y-y')))

lemma pt_norm (x y : ℝ) : ‖pt x y‖ ≤ |x| + |y| := by
  simpa [pt, PiLp.norm_single, Real.norm_eq_abs] using
    (norm_add_le (EuclideanSpace.single (0 : Fin 2) x) (EuclideanSpace.single 1 y))

noncomputable def xs (n : ℕ) : ℝ :=
  max 0 (min 1 (((Encodable.decode (α := ℚ) n.unpair.1).getD 0 : ℚ) : ℝ))
noncomputable def height (n : ℕ) : ℝ := (1/2)^n
noncomputable def radius (n : ℕ) : ℝ := height n / 4
noncomputable def center (n : ℕ) : R2 := pt (xs n) (height n)
lemma height_pos (n : ℕ) : 0 < height n := by unfold height; positivity
lemma height_le (n : ℕ) : height n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma height_lim : Tendsto height atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity [height_pos n]
lemma xs_bounds (n : ℕ) : 0 ≤ xs n ∧ xs n ≤ 1 :=
  ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

lemma in_disk_coord {z : R2} {n : ℕ} (hz : z ∈ closedBall (center n) (radius n)) :
    3 * height n / 4 ≤ (coord z).2 ∧ (coord z).2 ≤ 5 * height n / 4 := by
  have hh := (coord_dist z (center n)).trans hz
  simp only [center, pt_snd, radius] at hh
  have := abs_le.mp hh
  constructor <;> linarith

lemma disks_disjoint {z : R2} {i j : ℕ}
    (hi : z ∈ closedBall (center i) (radius i)) (hj : z ∈ closedBall (center j) (radius j)) : i = j := by
  have H (a b : ℕ) (hab : a < b) : height b ≤ height a / 2 := by
    have hh := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 ≤ 1 by norm_num)
      (show a+1 ≤ b by omega)
    simpa [height, pow_succ, div_eq_mul_inv, one_div] using hh
  rcases lt_trichotomy i j with h | h | h
  · linarith [(in_disk_coord hi).1, (in_disk_coord hj).2, H i j h, height_pos i]
  · exact h
  · linarith [(in_disk_coord hj).1, (in_disk_coord hi).2, H j i h, height_pos j]

lemma disk_inside {z : R2} {n : ℕ} (hz : z ∈ closedBall (center n) (radius n)) :
    ‖z‖ ≤ 3 := by
  have hb := pt_norm (xs n) (height n)
  rw [abs_of_nonneg (xs_bounds n).1, abs_of_pos (height_pos n)] at hb
  have h := dist_triangle z (center n) (0 : R2)
  rw [dist_zero_right, dist_zero_right] at h
  have hh : dist z (center n) ≤ radius n := hz
  unfold radius at hh
  change ‖center n‖ ≤ xs n + height n at hb
  linarith [(xs_bounds n).2, height_le n]

noncomputable def region (r : ℕ → ℝ) : Set R2 :=
  closedBall 0 4 \ ⋃ n, ball (center n) (r n)

lemma region_closed (r : ℕ → ℝ) : IsClosed (region r) :=
  isClosed_closedBall.sdiff (isOpen_iUnion (fun _ => isOpen_ball))

lemma line_excluded {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : pt x 0 ∉ interior (region r) := by
  intro hi
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp isOpen_interior _ hi
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show x-ε/2 < x+ε/2 by linarith)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (height_lim (Iio_mem_nhds (show (0:ℝ) < ε/2 by positivity)))
  let n := Nat.pair (Encodable.encode q) m
  have hhn : height n < ε/2 := hm n (Nat.right_le_pair ..)
  have he : xs n = max 0 (min 1 (q : ℝ)) := by
    simp [xs,n,Nat.unpair_pair,Encodable.encodek]
  have hxx : |xs n - x| < ε/2 := by
    rw [abs_lt, he]
    rcases hx with ⟨hx₀,hx₁⟩
    constructor
    · have h := le_max_right (0:ℝ) (min 1 (q:ℝ))
      by_cases hh : (q:ℝ) ≤ 1
      · rw [min_eq_right hh] at h ⊢
        linarith
      · rw [min_eq_left (le_of_not_ge hh)] at h ⊢
        linarith
    · apply sub_lt_iff_lt_add.mpr
      rw [max_lt_iff]
      constructor
      · linarith
      · linarith [min_le_right (1:ℝ) (q:ℝ)]
  have hd : center n ∈ ball (pt x 0) ε := by
    have hb := pt_dist (xs n) (height n) x 0
    rw [sub_zero, abs_of_pos (height_pos n)] at hb
    exact hb.trans_lt (by linarith)
  have hb := (interior_subset (hs hd)).2
  exact hb (mem_iUnion.mpr ⟨n, by simpa using hr n⟩)

lemma region_null {r : ℕ → ℝ} (hr : ∀ n, r n < radius n) :
    volume (frontier (region r)) = 0 := by
  have hl : volume {z : R2 | (coord z).2 = 0} = 0 := by
    have he : {z : R2 | (coord z).2 = 0} = coord ⁻¹' (univ ×ˢ ({0} : Set ℝ)) := by
      ext z; simp
    rw [he]
    rw [coord_mp.measure_preimage ((MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet),
      Measure.prod_prod, measure_singleton, mul_zero]
  let S := sphere (0 : R2) 4 ∪ ({z : R2 | (coord z).2 = 0} ∪ ⋃ n, sphere (center n) (r n))
  have hs : volume S = 0 :=
    measure_union_null (volume.addHaar_sphere ..)
      (measure_union_null hl (measure_iUnion_null (fun _ => volume.addHaar_sphere ..)))
  apply measure_mono_null _ hs
  intro z hz
  by_contra hn
  have hzE : z ∈ region r := by
    have hh := hz.1
    rwa [(region_closed r).closure_eq] at hh
  have hdist : dist z 0 < 4 := lt_of_le_of_ne hzE.1 (fun h => hn (Or.inl h))
  have hy : (coord z).2 ≠ 0 := fun h => hn (Or.inr (Or.inl h))
  have hh (n : ℕ) : r n < dist z (center n) := by
    apply lt_of_le_of_ne
    · exact le_of_not_gt (fun h => hzE.2 (mem_iUnion.mpr ⟨n,h⟩))
    · exact fun h => hn (Or.inr (Or.inr (mem_iUnion.mpr ⟨n,h.symm⟩)))
  have ht := height_lim (Iio_mem_nhds (show (0:ℝ) < |(coord z).2| / 4 by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  let U := ball (0 : R2) 4 ∩ ball z (|(coord z).2| / 4) ∩
    ⋂ i : Fin N, (closedBall (center i) (r i))ᶜ
  have hU : IsOpen U := (isOpen_ball.inter isOpen_ball).inter
    (isOpen_iInter_of_finite (fun _ => isClosed_closedBall.isOpen_compl))
  have hzU : z ∈ U := ⟨⟨hdist, mem_ball_self (by positivity)⟩,
    mem_iInter.mpr (fun i => not_le.mpr (hh i))⟩
  apply hz.2
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (hU.mem_nhds hzU)
  intro w hw
  refine ⟨mem_closedBall.mpr (le_of_lt (mem_ball.mp hw.1.1)), ?_⟩
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  by_cases hiN : i < N
  · exact (mem_iInter.mp hw.2 ⟨i,hiN⟩) (mem_closedBall.mpr (mem_ball.mp hi).le)
  · have hmem : w ∈ closedBall (center i) (radius i) := (mem_ball.mp hi).le.trans (hr i).le
    have ha := (in_disk_coord hmem).1
    have hb := (in_disk_coord hmem).2
    have hc := hN i (le_of_not_gt hiN)
    change height i < |(coord z).2| / 4 at hc
    have hd := (coord_dist w z).trans_lt hw.1.2
    have he := abs_lt.mp hd
    by_cases hz₀ : 0 ≤ (coord z).2
    · rw [abs_of_nonneg hz₀] at hc he
      linarith
    · rw [abs_of_neg (lt_of_not_ge hz₀)] at hc he
      linarith [height_pos i]

noncomputable def cutoff : ContDiffBump (0 : R2) := ⟨3, 4, by norm_num, by norm_num⟩
lemma cutoff_one {z : R2} (hz : ‖z‖ ≤ 3) : cutoff z = 1 :=
by
  apply cutoff.one_of_mem_closedBall
  change dist z 0 ≤ (3:ℝ)
  rwa [dist_zero_right]
lemma cutoff_deriv {z : R2} (hz : ‖z‖ < 3) : fderiv ℝ (cutoff : R2 → ℝ) z = 0 := by
  apply deriv_const_near (c := 1)
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
  exact cutoff_one (le_of_lt hw)

noncomputable def vertical : ℝ →L[ℝ] R2 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
lemma vertical_apply (t : ℝ) : vertical t = EuclideanSpace.single 1 t := by
  apply coord.injective
  apply Prod.ext
  · change (vertical t).ofLp 0 = (EuclideanSpace.single 1 t).ofLp 0
    simp [vertical]
  · change (vertical t).ofLp 1 = (EuclideanSpace.single 1 t).ofLp 1
    simp [vertical]

lemma slice_bound {φ : R2 → ℝ} (hφ : ContDiff ℝ 1 φ) (x : ℝ) (hx : φ (pt x 0) = 0) :
    (1:ℝ)/2 ≤ ∫ t in Icc (-1:ℝ) 0, (1 - φ (pt x t))^2 + ‖fderiv ℝ φ (pt x t)‖^2 := by
  let a := fun t => 1 - φ (pt x t)
  let d := fun t => -(fderiv ℝ φ (pt x t)) (EuclideanSpace.single 1 1)
  let w := fun t : ℝ => (t+1) * a t
  let D := fun t : ℝ => a t + (t+1) * d t
  let H := fun t : ℝ => (a t)^2 + ‖fderiv ℝ φ (pt x t)‖^2
  have hp (t : ℝ) : HasDerivAt (pt x) (EuclideanSpace.single 1 1) t := by
    have hh := (vertical.hasFDerivAt (x := t)).const_add (EuclideanSpace.single 0 x)
    have he : (fun y => EuclideanSpace.single (0 : Fin 2) x + vertical y) = pt x := by
      funext y
      rw [vertical_apply]
      rfl
    rw [he] at hh
    simpa [vertical_apply] using hh.hasDerivAt
  have hw (t : ℝ) : HasDerivAt w (D t) t := by
    have hh := (((hφ.differentiable (by norm_num) (pt x t)).hasFDerivAt.comp_hasDerivAt t (hp t))).const_sub 1
    convert ((hasDerivAt_id t).add_const 1).mul hh using 1 <;>
      first | rfl | simp [w, D, a, d, Function.comp_def]
  have hD : Continuous D := by
    have hpt : Continuous (pt x) := continuous_iff_continuousAt.mpr (fun t => (hp t).continuousAt)
    have ha : Continuous a := continuous_const.sub (hφ.continuous.comp hpt)
    have hd : Continuous d := (((hφ.continuous_fderiv (by norm_num)).comp hpt).clm_apply continuous_const).neg
    exact ha.add ((continuous_id.add continuous_const).mul hd)
  have hH : Continuous H := by
    have hpt : Continuous (pt x) := continuous_iff_continuousAt.mpr (fun t => (hp t).continuousAt)
    exact ((continuous_const.sub (hφ.continuous.comp hpt)).pow 2).add
      (((hφ.continuous_fderiv (by norm_num)).comp hpt).norm.pow 2)
  have hFTC : (∫ t in Icc (-1:ℝ) 0, D t) = 1 := by
    have hh := intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (hw t).differentiableAt)
      (show IntervalIntegrable (deriv w) volume (-1) 0 by
        simpa only [funext (fun t => (hw t).deriv)] using hD.intervalIntegrable (-1) 0)
    rw [funext (fun t => (hw t).deriv), intervalIntegral.integral_of_le (by norm_num),
      ← integral_Icc_eq_integral_Ioc] at hh
    simpa [w,a,hx] using hh
  have hm : (∫ t in Icc (-1:ℝ) 0, D t) ≤ ∫ t in Icc (-1:ℝ) 0, H t + 1/2 := by
    apply setIntegral_mono_on hD.continuousOn.integrableOn_Icc
      (hH.add continuous_const).continuousOn.integrableOn_Icc measurableSet_Icc
    intro t ht
    let B := ‖fderiv ℝ φ (pt x t)‖
    have hd : d t ≤ B := by
      have hh := (fderiv ℝ φ (pt x t)).le_opNorm (EuclideanSpace.single 1 1)
      have hh' : |(fderiv ℝ φ (pt x t)) (EuclideanSpace.single 1 1)| ≤ B := by
        simpa [B, PiLp.norm_single, Real.norm_eq_abs] using hh
      exact (neg_le_abs _).trans hh'
    have htd : (t+1)*d t ≤ B := calc
      _ ≤ (t+1)*B := mul_le_mul_of_nonneg_left hd (by linarith [ht.1])
      _ ≤ B := mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.2])
    change a t + (t+1)*d t ≤ (a t)^2 + B^2 + 1/2
    nlinarith [sq_nonneg (a t - 1/2), sq_nonneg (B - 1/2)]
  rw [hFTC, integral_add hH.continuousOn.integrableOn_Icc
    (continuous_const.continuousOn.integrableOn_Icc), setIntegral_const] at hm
  have hv : (volume : Measure ℝ).real (Icc (-1) 0) = 1 := by norm_num [Measure.real, Real.volume_Icc]
  rw [hv, one_smul] at hm
  linarith

lemma trace_bound {φ : R2 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hz : ∀ x ∈ Icc (0:ℝ) 1, φ (pt x 0) = 0)
    {A : R2 → ℝ} (hA : Integrable A) (hnn : ∀ z, 0 ≤ A z)
    (he : ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (-1:ℝ) 0,
      A (pt x t) = (1-φ (pt x t))^2 + ‖fderiv ℝ φ (pt x t)‖^2) :
    (1:ℝ)/2 ≤ ∫ z, A z := by
  let B := A ∘ coord.symm
  have hp := coord_mp.symm coord
  have hB : Integrable B ((volume : Measure ℝ).prod volume) := hp.integrable_comp_of_integrable hA
  have hBi : IntegrableOn B (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 0) ((volume : Measure ℝ).prod volume) :=
    hB.integrableOn
  have hprod := setIntegral_prod B hBi
  have hslice (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      (1:ℝ)/2 ≤ ∫ t in Icc (-1:ℝ) 0, B (x,t) := by
    have hh : (∫ t in Icc (-1:ℝ) 0, B (x,t)) =
        ∫ t in Icc (-1:ℝ) 0, (1 - φ (pt x t))^2 + ‖fderiv ℝ φ (pt x t)‖^2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      simpa only [B, Function.comp_def, coord_inverse] using he x hx t ht
    rw [hh]
    exact slice_bound hφ x (hz x hx)
  calc
    _ = ∫ _ in Icc (0:ℝ) 1, (1:ℝ)/2 := by norm_num [setIntegral_const, Measure.real, Real.volume_Icc]
    _ ≤ ∫ x in Icc (0:ℝ) 1, ∫ t in Icc (-1:ℝ) 0, B (x,t) :=
      setIntegral_mono_on (integrableOn_const (μ := volume) (s := Icc (0:ℝ) 1) (C := (1:ℝ)/2)
        (by simp [Real.volume_Icc]))
        (by
          rw [IntegrableOn, ← Measure.prod_restrict] at hBi
          exact hBi.integral_prod_left) measurableSet_Icc hslice
    _ = ∫ z in Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 0, B z ∂(volume : Measure ℝ).prod volume := hprod.symm
    _ ≤ ∫ z, B z ∂(volume : Measure ℝ).prod volume :=
      integral_mono_measure Measure.restrict_le_self (.of_forall (fun z => hnn _)) hB
    _ = _ := hp.integral_comp coord.symm.measurableEmbedding A

lemma sparse_sum {A : Type*} [AddCommMonoid A] (s : Finset ℕ) (f : ℕ → A)
    (k : ℕ) (h : ∀ i, i ≠ k → f i = 0) :
    (∑ i ∈ s, f i) = if k ∈ s then f k else 0 := by
  classical
  split_ifs with hk
  · exact Finset.sum_eq_single k (fun i _ hi => h i hi) (fun hn => (hn hk).elim)
  · exact Finset.sum_eq_zero (fun i hi => h i (fun he => hk (he ▸ hi)))

lemma sq_sub_bound {A : Type*} [SeminormedAddCommGroup A] (a b : A) :
    ‖a-b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  calc
    _ ≤ (‖a‖+‖b‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖-‖b‖)]

lemma pair_bound (a b : ℝ) (A B : R2 →L[ℝ] ℝ) :
    (a-b)^2 + ‖A-B‖^2 ≤ 2*(a^2+‖A‖^2 + (b^2+‖B‖^2)) := by
  have hh := sq_sub_bound a b
  simp only [Real.norm_eq_abs, sq_abs] at hh
  linarith [sq_sub_bound A B]

lemma sum_energy_integrable {f : ℕ → R2 → ℝ}
    (hd : ∀ i, ContDiff ℝ 1 (f i)) (hc : ∀ i, HasCompactSupport (f i))
    (hs : ∀ z i j, energy (f i) z ≠ 0 → energy (f j) z ≠ 0 → i = j)
    (hI : ∀ i, (∫ z, energy (f i) z) ≤ height i) :
    Integrable (fun z => ∑' i, energy (f i) z) := by
  have hme (i) : Measurable (energy (f i)) :=
    (((hd i).continuous.pow 2).add (((hd i).continuous_fderiv (by norm_num)).norm.pow 2)).measurable
  have hnn (i) (z) : 0 ≤ energy (f i) z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he (z) : ENNReal.ofReal (∑' i, energy (f i) z) = ∑' i, ENNReal.ofReal (energy (f i) z) := by
    classical
    by_cases hz : ∃ k, energy (f k) z ≠ 0
    · obtain ⟨k,hk⟩ := hz
      have hh (i : ℕ) (hi : i ≠ k) : energy (f i) z = 0 := by
        by_contra hn
        exact hi (hs z i k hn hk)
      rw [tsum_eq_single k hh, tsum_eq_single k (fun i hi => by rw [hh i hi, ENNReal.ofReal_zero])]
    · have hh (i : ℕ) : energy (f i) z = 0 := by by_contra hn; exact hz ⟨i,hn⟩
      simp [hh]
  refine ⟨(Measurable.tsum hme).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (fun z => tsum_nonneg (fun i => hnn i z)))]
  simp_rw [he]
  rw [lintegral_tsum (fun i => ((hme i).ennreal_ofReal).aemeasurable)]
  have heq (i) : (∫⁻ z, ENNReal.ofReal (energy (f i) z)) =
      ENNReal.ofReal (∫ z, energy (f i) z) := by
    have hh := energy_integrable (hd i) (hc i)
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (hnn i)) hh.aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    exact ((hasFiniteIntegral_iff_ofReal (.of_forall (hnn i))).mp hh.2).ne
  simp_rw [heq]
  calc
    _ ≤ ∑' i, ENNReal.ofReal (height i) := ENNReal.tsum_le_tsum (fun i => ENNReal.ofReal_le_ofReal (hI i))
    _ < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (height_pos i).le) summable_geometric_two]
      exact ENNReal.ofReal_lt_top

end Perforated

open Perforated

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_353006.main := by
  classical
  choose r f hr hrr hdf hf1 hf0 hfI using
    fun n => small_bump (center n) (radius_pos n) (height_pos n)
  let D := fun n => closedBall (center n) (radius n)
  let F := fun n => fderiv ℝ (f n)
  have hc (i) : HasCompactSupport (f i) := compact_of_ball (hf0 i)
  have hzero (i) (z) (hz : z ∉ D i) : f i z = 0 ∧ F i z = 0 := by
    refine ⟨hf0 i z (lt_of_not_ge hz), ?_⟩
    apply deriv_const_near (c := 0)
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    exact hf0 i w (lt_of_not_ge hw)
  have hother (z) (k) (hz : z ∈ D k) (i) (hi : i ≠ k) : z ∉ D i :=
    fun h => hi (disks_disjoint h hz)
  let v := fun z => ∑' i, f i z
  let G := fun z => ∑' i, F i z
  let W := fun z => ∑' i, energy (f i) z
  have hW : Integrable W := by
    apply sum_energy_integrable hdf hc _ hfI
    intro z i j hi hj
    have hmem (k) (hk : energy (f k) z ≠ 0) : z ∈ D k := by
      by_contra hn
      obtain ⟨h₁,h₂⟩ := hzero k z hn
      change fderiv ℝ (f k) z = 0 at h₂
      exact hk (by simp [energy, h₁, h₂])
    exact disks_disjoint (hmem i hi) (hmem j hj)
  have hW₀ (z) : 0 ≤ W z := tsum_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hats (z) (k) (hz : z ∈ D k) :
      v z = f k z ∧ G z = F k z ∧ W z = energy (f k) z := by
    have hh (i : ℕ) (hi : i ≠ k) := hzero i z (hother z k hz i hi)
    refine ⟨tsum_eq_single k (fun i hi => (hh i hi).1),
      tsum_eq_single k (fun i hi => (hh i hi).2), tsum_eq_single k (fun i hi => ?_)⟩
    have h₁ := (hh i hi).1
    have h₂ : fderiv ℝ (f i) z = 0 := (hh i hi).2
    simp [energy,h₁,h₂]
  have hnone (z) (hz : ∀ i, z ∉ D i) : v z = 0 ∧ G z = 0 := by
    have h₁ (i) := (hzero i z (hz i)).1
    have h₂ (i) := (hzero i z (hz i)).2
    simp [v,G,h₁,h₂]
  have hvme : Measurable v := Measurable.tsum (fun i => (hdf i).continuous.measurable)
  have hGme : Measurable G :=
    Measurable.tsum (fun i => ((hdf i).continuous_fderiv (by norm_num)).measurable)
  let u := fun z => cutoff z - v z
  let g := fun z => fderiv ℝ (cutoff : R2 → ℝ) z - G z
  have hcut : ContDiff ℝ 1 (cutoff : R2 → ℝ) := cutoff.contDiff
  have hcut' := hcut.continuous_fderiv (by norm_num)
  have hume : Measurable u := hcut.continuous.measurable.sub hvme
  have hgme : Measurable g := hcut'.measurable.sub hGme
  have huv : Integrable (fun z => (u z)^2 + ‖g z‖^2) := by
    apply (((energy_integrable hcut cutoff.hasCompactSupport).add hW).const_mul 2).mono'
      ((hume.pow_const 2).add (hgme.norm.pow_const 2)).aestronglyMeasurable
    filter_upwards [] with z
    change ‖(u z)^2 + ‖g z‖^2‖ ≤ 2 * (energy cutoff z + W z)
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg (u z)) (sq_nonneg ‖g z‖))]
    refine (pair_bound _ _ _ _).trans ?_
    change 2 * (energy cutoff z + ((v z)^2 + ‖G z‖^2)) ≤ 2 * (energy cutoff z + W z)
    apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
    by_cases hh : ∃ i, z ∈ D i
    · obtain ⟨i,hi⟩ := hh
      obtain ⟨h₁,h₂,h₃⟩ := hats z i hi
      rw [h₁,h₂,h₃]
      exact le_rfl
    · have hh' (i) : z ∉ D i := fun hi => hh ⟨i,hi⟩
      obtain ⟨h₁,h₂⟩ := hnone z hh'
      simpa [h₁,h₂] using hW₀ z
  let s := fun n z => cutoff z - ∑ i ∈ Finset.range n, f i z
  have hsd (n) : ContDiff ℝ 1 (s n) :=
    hcut.sub (ContDiff.sum (fun i _ => hdf i))
  have hsc (n) : HasCompactSupport (s n) := by
    have he : s n = (cutoff : R2 → ℝ) - ∑ i ∈ Finset.range n, f i := by
      funext z
      simp only [s, Pi.sub_apply, Finset.sum_apply]
    rw [he]
    exact cutoff.hasCompactSupport.sub (HasCompactSupport.finset_sum (fun i (_ : i ∈ Finset.range n) => hc i))
  have hsF (n) (z) : fderiv ℝ (s n) z =
      fderiv ℝ (cutoff : R2 → ℝ) z - ∑ i ∈ Finset.range n, F i z := by
    exact (((hcut.differentiable (by norm_num) z).hasFDerivAt).sub
      (HasFDerivAt.fun_sum (fun i (_ : i ∈ Finset.range n) =>
        ((hdf i).differentiable (by norm_num) z).hasFDerivAt))).fderiv
  let H := fun n z => (s n z - u z)^2 + ‖fderiv ℝ (s n) z - g z‖^2
  have hH (n) : Measurable (H n) :=
    (((hsd n).continuous.measurable.sub hume).pow_const 2).add
      ((((hsd n).continuous_fderiv (by norm_num)).measurable.sub hgme).norm.pow_const 2)
  have hpoint (z) : (∀ n, ‖H n z‖ ≤ W z) ∧ Tendsto (fun n => H n z) atTop (𝓝 0) := by
    have haux (n) : H n z = (v z - (∑ i ∈ Finset.range n, f i z))^2 +
        ‖G z - (∑ i ∈ Finset.range n, F i z)‖^2 := by
      unfold H u g
      rw [hsF]
      congr 2 <;> (try dsimp [s]) <;> abel
    by_cases hh : ∃ i, z ∈ D i
    · obtain ⟨k,hk⟩ := hh
      obtain ⟨h₁,h₂,h₃⟩ := hats z k hk
      have hs₁ (n) := sparse_sum (Finset.range n) (fun i => f i z) k
        (fun i hi => (hzero i z (hother z k hk i hi)).1)
      have hs₂ (n) := sparse_sum (Finset.range n) (fun i => F i z) k
        (fun i hi => (hzero i z (hother z k hk i hi)).2)
      have he (n) : H n z = if k < n then 0 else W z := by
        rw [haux,h₁,h₂,hs₁,hs₂,h₃]
        simp only [Finset.mem_range]
        split_ifs <;> simp [energy,F]
      refine ⟨fun n => ?_, tendsto_atTop_of_eventually_const (i₀ := k+1) (fun n hn => ?_)⟩
      · rw [he]
        split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hW₀ z), hW₀ z]
      · rw [he, if_pos (by omega)]
    · have hh' (i) : z ∉ D i := fun hi => hh ⟨i,hi⟩
      obtain ⟨h₁,h₂⟩ := hnone z hh'
      have he (n) : H n z = 0 := by
        rw [haux,h₁,h₂,Finset.sum_eq_zero (fun i _ => (hzero i z (hh' i)).1),
          Finset.sum_eq_zero (fun i _ => (hzero i z (hh' i)).2)]
        simp
      exact ⟨fun n => by simp [he, hW₀ z], by simp only [he]; exact tendsto_const_nhds⟩
  refine ⟨region r,u,g,1/2, (isCompact_closedBall (0:R2) 4).of_isClosed_subset
    (region_closed r) (fun _ hz => hz.1), region_null hrr, by norm_num, huv, ?_,
    ⟨s,fun n => ⟨hsd n,hsc n⟩,?_⟩,?_⟩
  · intro z hz
    by_cases hh : z ∈ ⋃ i, ball (center i) (r i)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      have hi' : z ∈ D i := (mem_ball.mp hi).le.trans (hrr i).le
      change cutoff z - v z = 0
      rw [cutoff_one (disk_inside hi'), (hats z i hi').1, hf1 i z hi, sub_self]
    · have hb : 4 < dist z 0 := lt_of_not_ge (fun h => hz ⟨h,hh⟩)
      have hh' (i) : z ∉ D i := fun hi => by
        have := disk_inside hi
        rw [dist_zero_right] at hb
        linarith
      change cutoff z - v z = 0
      rw [cutoff.zero_of_le_dist hb.le, (hnone z hh').1, sub_self]
  · have hh := tendsto_integral_of_dominated_convergence W (fun n => (hH n).aestronglyMeasurable)
      hW (fun n => .of_forall (fun z => (hpoint z).1 n))
      (.of_forall (fun z => (hpoint z).2))
    simpa only [h1SqDiff, integral_zero] using hh
  · intro φ hφ hcφ hφE
    let A := fun z => (u z - φ z)^2 + ‖g z - fderiv ℝ φ z‖^2
    have hA : Integrable A := by
      apply ((huv.add (energy_integrable hφ hcφ)).const_mul 2).mono'
        ((((hume.sub hφ.continuous.measurable).pow_const 2).add
          ((hgme.sub (hφ.continuous_fderiv (by norm_num)).measurable).norm.pow_const 2)).aestronglyMeasurable)
      filter_upwards [] with z
      exact (abs_of_nonneg (show 0 ≤ A z by positivity)).le.trans (pair_bound ..)
    have hline (x) (hx : x ∈ Icc (0:ℝ) 1) : φ (pt x 0) = 0 := by
      by_contra hn
      exact line_excluded hr hx (hφE (subset_closure hn))
    unfold h1SqDiff
    apply trace_bound hφ hline hA (fun z => by dsimp [A]; positivity)
    · intro x hx t ht
      have hh (i) : pt x t ∉ D i := by
        intro hi
        have hp := (in_disk_coord hi).1
        rw [pt_snd] at hp
        linarith [height_pos i, ht.2]
      have hp : ‖pt x t‖ < 3 := by
        have hb := pt_norm x t
        rw [abs_of_nonneg hx.1, abs_of_nonpos ht.2] at hb
        linarith [hx.2, ht.1]
      obtain ⟨h₁,h₂⟩ := hnone _ hh
      simp [A,u,g,h₁,h₂,cutoff_one hp.le,cutoff_deriv hp,norm_neg]
