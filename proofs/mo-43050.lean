import OMAStatements.S_mo_43050

open Function MeasureTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal InnerProductSpace

namespace OMA.S_mo_43050

variable {μ : Measure Circle} {d : ℕ} (D : Covering μ d)

private abbrev weight := signedWeight D.circleMap D.derivative

private theorem iterate_coe (n : ℕ) (x : ℝ) :
    (D.circleMap^[n]) (x : Circle) = ((D.lift^[n]) x : Circle) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, D.map_lift]

private theorem iterate_branch (n : ℕ) (i : Fin (d ^ n)) (y : Circle) :
    (D.circleMap^[n]) (branch D n i y) = y := by
  obtain ⟨k, hk⟩ := D.branchShift n i
  have hzero : ((k : ℝ) : Circle) = 0 := by
    rw [show (k : ℝ) = k • (1 : ℝ) by simp [zsmul_eq_mul],
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [branch, iterate_coe, hk _ (D.coordinate_range y), AddCircle.coe_add,
    D.coordinate_coe, hzero, add_zero]

private theorem weight_pos (n : ℕ) (x : Circle) : 0 < |weight D n x| := by
  rw [weight, signedWeight, Finset.abs_prod]
  exact Finset.prod_pos fun _ _ => abs_pos.mpr (D.derivative_nonzero _)

private theorem sum_pos (hd : 2 ≤ d) (n : ℕ) (y : Circle) :
    0 < derivativeSum D n y := by
  have hn : 0 < d ^ n := pow_pos (by omega) _
  let : Nonempty (Fin (d ^ n)) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun i _ => weight_pos D n (branch D n i y)) Finset.univ_nonempty

private theorem log_weight (n : ℕ) (x : ℝ) :
    Real.log |weight D n (x : Circle)| =
      ∑ j ∈ Finset.range n, Real.log |deriv D.lift ((D.lift^[j]) x)| := by
  rw [weight, signedWeight, Finset.abs_prod, Real.log_prod]
  · simp only [iterate_coe, D.derivative_lift]
  · exact fun _ _ => abs_ne_zero.mpr (D.derivative_nonzero _)

private theorem geometric_bound {q : ℝ} (hq : 0 < q) (hq' : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ (n - j) ≤ 1 / (1 - q) := by
  have hle : (∑ j ∈ Finset.range n, q ^ (n - j)) ≤
      ∑ j ∈ Finset.range n, q ^ (n - 1 - j) := by
    apply Finset.sum_le_sum
    intro j _
    exact pow_le_pow_of_le_one hq.le hq'.le (by omega)
  refine hle.trans ?_
  rw [Finset.sum_range_reflect (fun j => q ^ j), geom_sum_eq hq'.ne]
  rw [show ((q ^ n - 1) / (q - 1)) = (1 - q ^ n) / (1 - q) by
    rw [← neg_div_neg_eq]
    ring_nf]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq.le n]) (by linarith)

-- Backward contraction makes the differences of the logarithmic weights summable.
private theorem distortion :
    ∃ B : ℝ, 0 < B ∧ ∀ n i y z,
      |weight D n (branch D n i y)| ≤ B * |weight D n (branch D n i z)| := by
  obtain ⟨C, q, hC, hq, hq', hcontract⟩ := D.contraction
  obtain ⟨K, hK⟩ := D.log_lipschitz
  let L : ℝ := K * C * (1 / (1 - q))
  refine ⟨Real.exp L, Real.exp_pos _, ?_⟩
  intro n i y z
  obtain ⟨k, hk⟩ := D.branchShift n i
  let x := D.branchLift n i (D.coordinate y)
  let t := D.branchLift n i (D.coordinate z)
  have hy := D.coordinate_range y
  have hz := D.coordinate_range z
  have hcoord : |D.coordinate y - D.coordinate z| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
  have hdist (j : ℕ) (hj : j < n) :
      |(D.lift^[j]) x - (D.lift^[j]) t| ≤ C * q ^ (n - j) := by
    have h := hcontract (n - j) ((D.lift^[j]) x) ((D.lift^[j]) t)
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel hj.le] at h
    change _ ≤ _ * |(D.lift^[n]) (D.branchLift n i (D.coordinate y)) -
      (D.lift^[n]) (D.branchLift n i (D.coordinate z))| at h
    rw [hk _ hy, hk _ hz, add_sub_add_right_eq_sub] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hcoord)
  have hlog : Real.log |weight D n (x : Circle)| - Real.log |weight D n (t : Circle)| ≤ L := by
    rw [log_weight, log_weight, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range n, (K : ℝ) * C * q ^ (n - j) := by
        apply Finset.sum_le_sum
        intro j hj
        have h := hK.dist_le_mul ((D.lift^[j]) x) ((D.lift^[j]) t)
        rw [Real.dist_eq, Real.dist_eq] at h
        exact (le_abs_self _).trans (h.trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hdist j (Finset.mem_range.mp hj)) K.coe_nonneg))
      _ ≤ L := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geometric_bound hq hq' n) (by positivity)
  change |weight D n (x : Circle)| ≤ Real.exp L * |weight D n (t : Circle)|
  rw [← Real.exp_log (weight_pos D n (x : Circle)),
    ← Real.exp_log (weight_pos D n (t : Circle)), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

variable {mean : SquareSpace μ →L[ℂ] ℂ}
variable {T : MeanZero mean →L[ℂ] MeanZero mean}

private theorem power_apply
    (hT : ∀ u : MeanZero mean, ∀ᵐ x ∂μ,
      ((T u : MeanZero mean) : SquareSpace μ) x =
        (D.derivative x : ℂ) * (u : SquareSpace μ) (D.circleMap x))
    (n : ℕ) (u : MeanZero mean) :
    ∀ᵐ x ∂μ, (((T ^ n) u : MeanZero mean) : SquareSpace μ) x =
      (weight D n x : ℂ) * (u : SquareSpace μ) ((D.circleMap^[n]) x) := by
  induction n with
  | zero =>
    simp [one_apply_eq_self, weight, signedWeight]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    filter_upwards [hT ((T ^ n) u), D.invariant.quasiMeasurePreserving.ae ih] with x hx hx'
    rw [hx, hx', iterate_succ_apply]
    simp only [weight, signedWeight, Finset.prod_range_succ', iterate_succ_apply,
      Function.iterate_zero_apply, Complex.ofReal_mul]
    ring

private theorem sq_integrable (f : SquareSpace μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private theorem sq_norm_eq (f : SquareSpace μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]

private noncomputable def transferWeight (n : ℕ) (y : Circle) : ℝ :=
  ∑ i : Fin (d ^ n), D.density (branch D n i y) / D.density y *
    |weight D n (branch D n i y)|

-- The squared chain-rule weight cancels one factor of the inverse Jacobian.
private theorem norm_transfer
    (hT : ∀ u : MeanZero mean, ∀ᵐ x ∂μ,
      ((T u : MeanZero mean) : SquareSpace μ) x =
        (D.derivative x : ℂ) * (u : SquareSpace μ) (D.circleMap x))
    (hpos : ∀ y, 0 < D.density y) (n : ℕ) (u : MeanZero mean) :
    Integrable (fun y => ‖(u : SquareSpace μ) y‖ ^ 2 * transferWeight D n y) μ ∧
    ‖(T ^ n) u‖ ^ 2 =
      ∫ y, ‖(u : SquareSpace μ) y‖ ^ 2 * transferWeight D n y ∂μ := by
  let F (x : Circle) := ‖(((T ^ n) u : MeanZero mean) : SquareSpace μ) x‖ ^ 2
  let J (i : Fin (d ^ n)) (y : Circle) :=
    F (branch D n i y) * (D.density (branch D n i y) /
      (D.density y * |weight D n (branch D n i y)|))
  let G (i : Fin (d ^ n)) (y : Circle) :=
    ‖(u : SquareSpace μ) y‖ ^ 2 *
      (D.density (branch D n i y) / D.density y * |weight D n (branch D n i y)|)
  have hF : Integrable F μ := sq_integrable _
  have hJG (i : Fin (d ^ n)) : J i =ᵐ[μ] G i := by
    filter_upwards [(D.branch_ac n i).ae (power_apply D hT n u)] with y hy
    change F (branch D n i y) * _ = _
    change (((T ^ n) u : MeanZero mean) : SquareSpace μ) (branch D n i y) =
      (weight D n (branch D n i y) : ℂ) * (u : SquareSpace μ) ((D.circleMap^[n]) (branch D n i y)) at hy
    simp only [F, hy, iterate_branch, norm_mul, Complex.norm_real, Real.norm_eq_abs, G]
    field_simp [ne_of_gt (weight_pos D n (branch D n i y)), ne_of_gt (hpos y)]
  have hG (i : Fin (d ^ n)) : Integrable (G i) μ :=
    (D.branch_subst_integrable n i F hF).congr (hJG i)
  have hsum : (fun y => ∑ i, G i y) =
      (fun y => ‖(u : SquareSpace μ) y‖ ^ 2 * transferWeight D n y) := by
    funext y
    simp only [G, transferWeight, Finset.mul_sum]
  constructor
  · rw [← hsum]
    exact integrable_finsetSum _ fun i _ => hG i
  · change ‖(((T ^ n) u : MeanZero mean) : SquareSpace μ)‖ ^ 2 = _
    rw [sq_norm_eq, ← hsum, integral_finsetSum _ (fun i _ => hG i)]
    have hsplit := integral_iUnion_fintype (μ := μ) (D.region_measurable n)
      (D.region_disjoint n) (fun i => hF.integrableOn (s := D.region n i))
    rw [D.region_cover n, setIntegral_univ] at hsplit
    refine hsplit.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact (D.branch_subst n i F hF).trans (integral_congr_ae (hJG i))

private theorem norm_comparison
    (hT : ∀ u : MeanZero mean, ∀ᵐ x ∂μ,
      ((T u : MeanZero mean) : SquareSpace μ) x =
        (D.derivative x : ℂ) * (u : SquareSpace μ) (D.circleMap x)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n y (u : MeanZero mean),
      c * Real.sqrt (derivativeSum D n y) * ‖u‖ ≤ ‖(T ^ n) u‖ ∧
      ‖(T ^ n) u‖ ≤ C * Real.sqrt (derivativeSum D n y) * ‖u‖ := by
  obtain ⟨a, b, ha, hab, hden⟩ := D.density_bounds
  obtain ⟨B, hB, hdist⟩ := distortion D
  have hb : 0 < b := ha.trans_le hab
  have hpos (y : Circle) : 0 < D.density y := ha.trans_le (hden y).1
  let c := (a / b) / B
  let C := (b / a) * B
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨Real.sqrt c, Real.sqrt C, Real.sqrt_pos.2 hc, Real.sqrt_pos.2 hC, ?_⟩
  intro n y u
  have hsum : 0 ≤ derivativeSum D n y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbounds (z : Circle) :
      c * derivativeSum D n y ≤ transferWeight D n z ∧
        transferWeight D n z ≤ C * derivativeSum D n y := by
    simp only [transferWeight, derivativeSum, Finset.mul_sum]
    constructor <;> apply Finset.sum_le_sum <;> intro i _
    · have hratio : a / b ≤ D.density (branch D n i z) / D.density z :=
        div_le_div₀ (hpos _).le (hden _).1 (hpos z) (hden z).2
      have hw : |weight D n (branch D n i y)| / B ≤ |weight D n (branch D n i z)| :=
        (div_le_iff₀ hB).2 (by simpa only [mul_comm] using hdist n i y z)
      calc
        c * |weight D n (branch D n i y)| = (a / b) * (|weight D n (branch D n i y)| / B) := by
          simp only [c, div_eq_mul_inv]
          ring
        _ ≤ _ := mul_le_mul hratio hw (by positivity) (div_nonneg (hpos _).le (hpos _).le)
    · have hratio : D.density (branch D n i z) / D.density z ≤ b / a :=
        div_le_div₀ hb.le (hden _).2 ha (hden _).1
      calc
        _ ≤ (b / a) * (B * |weight D n (branch D n i y)|) :=
          mul_le_mul hratio (hdist n i z y) (abs_nonneg _) (by positivity)
        _ = _ := by simp only [C, mul_assoc]
  obtain ⟨hint, hnorm⟩ := norm_transfer D hT hpos n u
  have hU := sq_integrable (u : SquareSpace μ)
  have hlo := integral_mono_ae (hU.mul_const (c * derivativeSum D n y)) hint
    (ae_of_all μ fun z => mul_le_mul_of_nonneg_left (hbounds z).1 (sq_nonneg _))
  have hhi := integral_mono_ae hint (hU.mul_const (C * derivativeSum D n y))
    (ae_of_all μ fun z => mul_le_mul_of_nonneg_left (hbounds z).2 (sq_nonneg _))
  rw [← hnorm, integral_mul_const, ← sq_norm_eq] at hlo hhi
  change _ ≤ ‖(T ^ n) u‖ ^ 2 at hlo
  change ‖(T ^ n) u‖ ^ 2 ≤ _ at hhi
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hsum, mul_comm]
    exact hlo
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hsum, mul_comm]
    exact hhi

-- The image has zero Lebesgue integral on each first-level region.
private theorem not_surjective [IsProbabilityMeasure μ] (hd : 2 ≤ d)
    (hmean : ∀ f : SquareSpace μ, Integrable f (volume : Measure Circle) ∧ mean f = ∫ x, f x)
    (hT : ∀ u : MeanZero mean, ∀ᵐ x ∂μ,
      ((T u : MeanZero mean) : SquareSpace μ) x =
        (D.derivative x : ℂ) * (u : SquareSpace μ) (D.circleMap x)) :
    ¬ Surjective T := by
  classical
  have hdeg : (D.degree : ℝ) ≠ 0 := by
    exact_mod_cast (show D.degree ≠ 0 by
      intro h
      have h' := D.degree_abs
      rw [h, Int.natAbs_zero] at h'
      omega)
  have hsign : (SignType.sign (D.degree : ℝ) : ℂ) ≠ 0 := by
    rcases lt_or_gt_of_ne hdeg with h | h
    · rw [sign_neg h]
      simp
    · rw [sign_pos h]
      simp
  let ν : Measure Circle := volume
  have hvol : (volume : Measure Circle).real univ = 1 := by
    simp [measureReal_def, AddCircle.measure_univ]
  have hreg (i : Fin (d ^ 1)) : 0 < ν.real (D.region 1 i) := by
    have h := D.branch_mean i (fun _ => (1 : ℂ)) (integrable_const 1)
    have h' : (∫ x in D.region 1 i, (D.derivative x : ℂ) * (fun _ => (1 : ℂ)) (D.circleMap x) ∂ν) =
        (SignType.sign (D.degree : ℝ) : ℂ) := by
      simpa only [integral_const, hvol, one_smul, mul_one] using h
    have hn : ν (D.region 1 i) ≠ 0 := by
      intro he
      rw [Measure.restrict_eq_zero.mpr he, integral_zero_measure] at h'
      exact hsign h'.symm
    exact ENNReal.toReal_pos hn (measure_ne_top _ _)
  let i : Fin (d ^ 1) := ⟨0, by simpa using (show 0 < d by omega)⟩
  let j : Fin (d ^ 1) := ⟨1, by simpa using (show 1 < d by omega)⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [i, j] at this
  have hdis : Disjoint (D.region 1 i) (D.region 1 j) := D.region_disjoint 1 hij
  let a : ℂ := (ν.real (D.region 1 i) : ℂ)
  let b : ℂ := (ν.real (D.region 1 j) : ℂ)
  let F : Circle → ℂ :=
    (D.region 1 i).indicator (fun _ => b) - (D.region 1 j).indicator (fun _ => a)
  have hF : MemLp F 2 μ :=
    ((memLp_const b).indicator (D.region_measurable 1 i)).sub
      ((memLp_const a).indicator (D.region_measurable 1 j))
  have hfp : (hF.toLp F : SquareSpace μ) =ᵐ[ν] F :=
    hF.coeFn_toLp.filter_mono D.haar_ac.ae_le
  have hfmean : mean (hF.toLp F) = 0 := by
    rw [(hmean _).2, integral_congr_ae hfp]
    change (∫ x, (D.region 1 i).indicator (fun _ => b) x -
      (D.region 1 j).indicator (fun _ => a) x ∂ν) = 0
    rw [integral_sub ((integrable_const b).indicator (D.region_measurable 1 i))
      ((integrable_const a).indicator (D.region_measurable 1 j)),
      integral_indicator (D.region_measurable 1 i), integral_indicator (D.region_measurable 1 j),
      setIntegral_const, setIntegral_const]
    change a * b - b * a = 0
    ring
  let u : MeanZero mean := ⟨hF.toLp F, hfmean⟩
  intro hs
  obtain ⟨v, hv⟩ := hs u
  have hzero : (∫ x in D.region 1 i, ((T v : MeanZero mean) : SquareSpace μ) x ∂ν) = 0 := by
    have ht := (hT v).filter_mono D.haar_ac.ae_le
    rw [integral_congr_ae (ae_restrict_of_ae ht), D.branch_mean i _ (hmean _).1,
      ← (hmean (v : SquareSpace μ)).2,
      show mean (v : SquareSpace μ) = 0 from v.property, mul_zero]
  have hconst : (∫ x in D.region 1 i, F x ∂ν) = a * b := by
    rw [setIntegral_congr_fun (D.region_measurable 1 i) (g := fun _ => b) (fun x hx => ?_),
      setIntegral_const]
    · rfl
    · simp [F, Pi.sub_apply, indicator_of_mem hx, indicator_of_notMem (hdis.notMem_of_mem_left hx)]
  rw [hv, integral_congr_ae (ae_restrict_of_ae hfp), hconst] at hzero
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hreg i).ne')
    (Complex.ofReal_ne_zero.mpr (hreg j).ne')) hzero

end OMA.S_mo_43050

namespace OMA.Mo43050Proof

section Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
private abbrev End (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

private theorem bounded_below_shift (A : End E) (z : ℂ) (n : ℕ) {b : ℝ}
    (hb : ‖z‖ ^ n < b) (hpow : ∀ u, b * ‖u‖ ≤ ‖(A ^ n) u‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ≤ ‖(algebraMap ℂ (End E) z - A) u‖ := by
  let G : End E := ∑ i ∈ Finset.range n, (algebraMap ℂ (End E) z) ^ i * A ^ (n - 1 - i)
  have hfactor : G * (algebraMap ℂ (End E) z - A) = (algebraMap ℂ (End E) z) ^ n - A ^ n :=
    Commute.geom_sum₂_mul (show Commute (algebraMap ℂ (End E) z) A from Algebra.commutes z A) n
  have hG : 0 < ‖G‖ + 1 := by positivity
  refine ⟨(b - ‖z‖ ^ n) / (‖G‖ + 1), div_pos (sub_pos.mpr hb) hG, fun u => ?_⟩
  have hnorm := G.le_opNorm ((algebraMap ℂ (End E) z - A) u)
  rw [← mul_apply_eq_comp, hfactor] at hnorm
  change ‖((algebraMap ℂ (End E) z) ^ n) u - (A ^ n) u‖ ≤ _ at hnorm
  rw [← map_pow, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    norm_sub_rev] at hnorm
  have htri := norm_sub_norm_le ((A ^ n) u) (z ^ n • u)
  rw [norm_smul, norm_pow] at htri
  rw [div_mul_eq_mul_div, div_le_iff₀ hG]
  calc
    _ ≤ ‖(algebraMap ℂ (End E) z - A) u‖ * ‖G‖ := by
      rw [mul_comm _ ‖G‖]
      linarith only [hpow u, htri, hnorm]
    _ ≤ _ := by
      gcongr
      linarith

variable [CompleteSpace E] [Nontrivial E]

-- A lower bound controls the inverses of all nearby invertible shifts.
private theorem mem_interior_spectrum (A : End E) {z : ℂ} (hz : z ∈ spectrum ℂ A)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ u, c * ‖u‖ ≤ ‖(algebraMap ℂ (End E) z - A) u‖) :
    z ∈ interior (spectrum ℂ A) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨c / 2, by positivity, ?_⟩
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hdiff : ‖(algebraMap ℂ (End E) w - A) - (algebraMap ℂ (End E) z - A)‖ < c / 2 := by
    rw [sub_sub_sub_cancel_right, ← map_sub, Algebra.algebraMap_eq_smul_one,
      norm_smul, norm_one, mul_one]
    exact hw
  have hwbound (u : E) : c / 2 * ‖u‖ ≤ ‖(algebraMap ℂ (End E) w - A) u‖ := by
    have hdiffu := ((algebraMap ℂ (End E) w - A) - (algebraMap ℂ (End E) z - A)).le_opNorm u
    change ‖(algebraMap ℂ (End E) w - A) u - (algebraMap ℂ (End E) z - A) u‖ ≤ _ at hdiffu
    have htri := norm_sub_norm_le ((algebraMap ℂ (End E) z - A) u) ((algebraMap ℂ (End E) w - A) u)
    rw [norm_sub_rev] at htri
    have hmul := mul_le_mul_of_nonneg_right hdiff.le (norm_nonneg u)
    linarith only [hbound u, htri, hdiffu, hmul]
  rw [spectrum.mem_iff] at hz ⊢
  rintro ⟨U, hU⟩
  have hc' : 0 < c / 2 := by positivity
  have hinv : ‖(↑U⁻¹ : End E)‖ ≤ (c / 2)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc'.le) fun v => ?_
    apply (le_inv_mul_iff₀ hc').2
    have h := hwbound ((↑U⁻¹ : End E) v)
    rwa [← hU, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self] at h
  have hnear : ‖(algebraMap ℂ (End E) z - A) - (U : End E)‖ < ‖(↑U⁻¹ : End E)‖⁻¹ := by
    rw [hU, norm_sub_rev]
    refine hdiff.trans_le ?_
    simpa only [inv_inv] using inv_anti₀ (Units.norm_pos U⁻¹) hinv
  exact hz (by simpa only [Units.val_ofNearby] using (U.ofNearby _ hnear).isUnit)

private theorem spectrum_disk (A : End E) (R : ℝ) (hR : 0 < R)
    (houter : spectrum ℂ A ⊆ Metric.closedBall 0 R) (hzero : 0 ∈ spectrum ℂ A)
    (hlower : ∀ z ∈ Metric.ball (0 : ℂ) R,
      ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ≤ ‖(algebraMap ℂ (End E) z - A) u‖) :
    spectrum ℂ A = Metric.closedBall 0 R := by
  let B := Metric.ball (0 : ℂ) R
  let S : Set B := Subtype.val ⁻¹' spectrum ℂ A
  have hS : S = Subtype.val ⁻¹' interior (spectrum ℂ A) := by
    refine subset_antisymm (fun z hz => ?_) (preimage_mono interior_subset)
    obtain ⟨c, hc, h⟩ := hlower z z.property
    exact mem_interior_spectrum A hz hc h
  have hclopen : IsClopen S := ⟨(spectrum.isClosed A).preimage continuous_subtype_val,
    hS ▸ isOpen_interior.preimage continuous_subtype_val⟩
  let : PreconnectedSpace B :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) R).isPreconnected
  have h0 : (⟨0, by simpa [B] using hR⟩ : B) ∈ S := hzero
  have hSuniv : S = univ := (isClopen_iff.mp hclopen).resolve_left (fun h => by simp [h] at h0)
  have hball : B ⊆ spectrum ℂ A := fun z hz => by
    have h : (⟨z, hz⟩ : B) ∈ S := hSuniv ▸ mem_univ _
    exact h
  refine subset_antisymm houter ?_
  rw [← closure_ball (0 : ℂ) hR.ne']
  exact (spectrum.isClosed A).closure_subset_iff.mpr hball

end Spectrum

private theorem scaled_root_limit {a R : ℝ} {f : ℕ → ℝ} (ha : 0 < a) (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun n => f n ^ (1 / (n : ℝ))) atTop (𝓝 R)) :
    Tendsto (fun n => (a * f n) ^ (1 / (n : ℝ))) atTop (𝓝 R) := by
  have hc : Tendsto (fun n : ℕ => a ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      ((Real.continuous_const_rpow ha.ne').continuousAt (x := 0)).tendsto.comp
        tendsto_one_div_atTop_nhds_zero_nat
  have hm := hc.mul h
  simp only [one_mul] at hm
  convert hm using 1
  funext n
  exact Real.mul_rpow ha.le (hf n)

private theorem nat_pow_root {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    (r ^ n) ^ (1 / (n : ℝ)) = r := by
  rw [← Real.rpow_natCast_mul hr, show (n : ℝ) * (1 / (n : ℝ)) = 1 by
    field_simp [Nat.cast_ne_zero.mpr hn.ne'], Real.rpow_one]

set_option maxHeartbeats 600000 in
private theorem spectrum_of_power_bounds {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    (T : End E) (y₀ : Y) (s : ℕ → Y → ℝ) (hs : ∀ n y, 0 < s n y)
    (hnonsurj : ¬ Surjective T) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hcomp : ∀ n y u, c * s n y * ‖u‖ ≤ ‖(T ^ n) u‖ ∧ ‖(T ^ n) u‖ ≤ C * s n y * ‖u‖) :
    ∃ R : ℝ, 0 < R ∧ spectrum ℂ T = Metric.closedBall 0 R ∧
      ∀ y, Tendsto (fun n => s n y ^ (1 / (n : ℝ))) atTop (𝓝 R) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm (n : ℕ) (y : Y) : c * s n y ≤ ‖T ^ n‖ ∧ ‖T ^ n‖ ≤ C * s n y := by
    exact ⟨le_of_mul_le_mul_right ((hcomp n y v).1.trans ((T ^ n).le_opNorm v)) hv',
      (T ^ n).opNorm_le_bound (mul_nonneg hC.le (hs n y).le) (fun u => (hcomp n y u).2)⟩
  let R := (spectralRadius ℂ T).toReal
  have hfinite : spectralRadius ℂ T ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm T)
  have hlim : Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 R) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using
      (ENNReal.tendsto_toReal hfinite).comp
        (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T)
  have hroot (y : Y) : Tendsto (fun n => s n y ^ (1 / (n : ℝ))) atTop (𝓝 R) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (scaled_root_limit (inv_pos.mpr hC) (fun n => norm_nonneg (T ^ n)) hlim)
      (scaled_root_limit (inv_pos.mpr hc) (fun n => norm_nonneg (T ^ n)) hlim) ?_ ?_
    · intro n
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [inv_mul_eq_div, div_le_iff₀ hC, mul_comm]
      exact (hnorm n y).2
    · intro n
      refine Real.rpow_le_rpow (hs n y).le ?_ (by positivity)
      exact (le_inv_mul_iff₀ hc).2 (hnorm n y).1
  let k := c * s 1 y₀
  have hk : 0 < k := mul_pos hc (hs 1 y₀)
  have hlowpow (n : ℕ) (u : E) : k ^ n * ‖u‖ ≤ ‖(T ^ n) u‖ := by
    induction n with
    | zero => simp [one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ' k n, pow_succ' T n, mul_assoc, mul_apply_eq_comp]
      exact (mul_le_mul_of_nonneg_left ih hk.le).trans (by simpa only [pow_one] using
        (hcomp 1 y₀ ((T ^ n) u)).1)
  have hkR : k ≤ R := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h := le_of_mul_le_mul_right ((hlowpow n v).trans ((T ^ n).le_opNorm v)) hv'
    calc
      k = (k ^ n) ^ (1 / (n : ℝ)) := (nat_pow_root hk.le hn).symm
      _ ≤ ‖T ^ n‖ ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (by positivity) h (by positivity)
  have hR : 0 < R := hk.trans_le hkR
  have houter : spectrum ℂ T ⊆ Metric.closedBall 0 R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖z‖ = (↑‖z‖₊ : ℝ≥0∞).toReal := by simp
      _ ≤ R := ENNReal.toReal_mono hfinite
        (le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ T) => (‖w‖₊ : ℝ≥0∞)) z hz)
  have hzero : (0 : ℂ) ∈ spectrum ℂ T :=
    spectrum.zero_mem ℂ fun h =>
      hnonsurj (ContinuousLinearMap.isUnit_iff_bijective.mp h).2
  have hscaled := scaled_root_limit hc (fun n => (hs n y₀).le) (hroot y₀)
  refine ⟨R, hR, spectrum_disk T R hR houter hzero ?_, hroot⟩
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hevent := (hscaled.eventually_const_lt hz).and (eventually_gt_atTop (0 : ℕ))
    obtain ⟨n, hn, hnpos⟩ := hevent.exists
    have hp : ‖z‖ ^ n < c * s n y₀ := by
      have hexp : 0 < 1 / (n : ℝ) := by positivity
      have hcs : 0 ≤ c * s n y₀ := mul_nonneg hc.le (hs n y₀).le
      by_contra! h
      exact hn.not_ge ((nat_pow_root (norm_nonneg z) hnpos) ▸ Real.rpow_le_rpow hcs h hexp.le)
    exact bounded_below_shift T z n hp (fun u => (hcomp n y₀ u).1)

end OMA.Mo43050Proof

open OMA.S_mo_43050 OMA.Mo43050Proof in
theorem OMA.solution : type_of% @OMA.S_mo_43050.main := by
  intro μ hprob d hd D mean hmean hnon T hT
  let : Nontrivial (MeanZero mean) := hnon
  obtain ⟨c, C, hc, hC, hcomp⟩ := norm_comparison D hT
  obtain ⟨R, hR, hspec, hroot⟩ := spectrum_of_power_bounds T (0 : S_mo_43050.Circle)
    (fun n y => Real.sqrt (derivativeSum D n y))
    (fun n y => Real.sqrt_pos.mpr (sum_pos D hd n y))
    (not_surjective D hd hmean hT) hc hC hcomp
  refine ⟨R, hR, hspec, fun y => ?_⟩
  convert hroot y using 1
  funext n
  rw [show (1 / (2 * (n : ℝ))) = (1 / (n : ℝ)) / 2 by rw [div_div, mul_comm (n : ℝ)],
    Real.rpow_div_two_eq_sqrt _ (sum_pos D hd n y).le]
