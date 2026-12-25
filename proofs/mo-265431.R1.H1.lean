import OMAReductions.R_mo_265431_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_265431_R1_H1

open OMA.S_mo_265431 MeasureTheory Filter Topology
open scoped ENNReal

private lemma rotateAbout_self (c : ℂ) (θ : ℝ) : rotateAbout c θ c = c := by
  simp [rotateAbout]

private lemma rotateAbout_neg_rotateAbout (c : ℂ) (θ : ℝ) (z : ℂ) :
    rotateAbout c (-θ) (rotateAbout c θ z) = z := by
  simp only [rotateAbout, add_sub_cancel_left]
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 : ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by
    push_cast; ring
  rw [h0, Complex.exp_zero, one_mul, add_sub_cancel]

private lemma rotateAbout_add_two_pi_mul_int (c : ℂ) (θ : ℝ) (k : ℤ) (z : ℂ) :
    rotateAbout c (θ + (k : ℝ) * (2 * Real.pi)) z = rotateAbout c θ z := by
  simp only [rotateAbout]
  congr 2
  have h1 : ((θ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I + (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private noncomputable def rotateAboutHomeomorph (c : ℂ) (θ : ℝ) : ℂ ≃ₜ ℂ where
  toFun := rotateAbout c θ
  invFun := rotateAbout c (-θ)
  left_inv z := rotateAbout_neg_rotateAbout c θ z
  right_inv z := by
    have h := rotateAbout_neg_rotateAbout c (-θ) z
    simpa only [neg_neg] using h
  continuous_toFun := by
    unfold rotateAbout
    fun_prop
  continuous_invFun := by
    unfold rotateAbout
    fun_prop

private lemma rotateAbout_convex (c : ℂ) (θ : ℝ) {S : Set ℂ} (hS : Convex ℝ S) :
    Convex ℝ (rotateAbout c θ '' S) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  refine ⟨a • x₀ + b • y₀, hS hx₀ hy₀ ha hb hab, ?_⟩
  simp only [rotateAbout, Complex.real_smul]
  have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  linear_combination (c - Complex.exp ((θ : ℂ) * Complex.I) * c) * h1.symm

private lemma rotateAbout_compact (c : ℂ) (θ : ℝ) {S : Set ℂ} (hS : IsCompact S) :
    IsCompact (rotateAbout c θ '' S) :=
  hS.image (rotateAboutHomeomorph c θ).continuous

private lemma rotateAbout_mem_interior (c : ℂ) (θ : ℝ) {S : Set ℂ} (hc : c ∈ interior S) :
    c ∈ interior (rotateAbout c θ '' S) := by
  have hEq : rotateAbout c θ '' S = (rotateAboutHomeomorph c θ) '' S := rfl
  rw [hEq, ← (rotateAboutHomeomorph c θ).image_interior]
  exact ⟨c, hc, rotateAbout_self c θ⟩

private lemma centroid_eq_average {S : Set ℂ} :
    centroid S = ⨍ z, z ∂(volume.restrict S) := by
  simp only [centroid, MeasureTheory.average, Measure.restrict_apply_univ]
  rw [integral_smul_measure]
  simp only [ENNReal.toReal_inv]

private lemma centroid_mem_interior {S : Set ℂ} (hK : IsCompact S) (hC : Convex ℝ S)
    (hI : (interior S).Nonempty) : centroid S ∈ interior S := by
  obtain ⟨x₀, hx₀⟩ := hI
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hcb_sub_int : Metric.closedBall x₀ (ε / 2) ⊆ interior S :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hcb_sub_S : Metric.closedBall x₀ (ε / 2) ⊆ S := hcb_sub_int.trans interior_subset
  let μ : Measure ℂ := volume.restrict S
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top⟩
  have hμt_ne : μ (Metric.closedBall x₀ (ε / 2)) ≠ 0 := by
    have hpos : 0 < volume (Metric.ball x₀ (ε / 2)) :=
      Metric.measure_ball_pos volume x₀ (by linarith)
    have hle : volume (Metric.ball x₀ (ε / 2)) ≤ μ (Metric.closedBall x₀ (ε / 2)) := by
      rw [Measure.restrict_apply measurableSet_closedBall,
        Set.inter_eq_left.mpr hcb_sub_S]
      exact measure_mono Metric.ball_subset_closedBall
    exact ne_of_gt (lt_of_lt_of_le hpos hle)
  have hfs : ∀ᵐ z ∂μ, z ∈ S := ae_restrict_mem hK.isClosed.measurableSet
  have hfi : Integrable (fun z : ℂ => z) μ :=
    continuous_id.continuousOn.integrableOn_compact hK
  have ht_mem : (⨍ z in Metric.closedBall x₀ (ε / 2), z ∂μ) ∈ interior S := by
    apply hcb_sub_int
    have : NeZero (μ.restrict (Metric.closedBall x₀ (ε / 2))) :=
      ⟨by simpa [Measure.restrict_eq_zero] using hμt_ne⟩
    have h_avg := Convex.average_mem (μ := μ.restrict (Metric.closedBall x₀ (ε / 2)))
      (convex_closedBall x₀ (ε / 2)) Metric.isClosed_closedBall
      (ae_restrict_mem measurableSet_closedBall)
      (hfi.restrict)
    exact h_avg
  rw [centroid_eq_average]
  exact Convex.average_mem_interior_of_set hC hμt_ne hfs hfi ht_mem

private lemma region_invariants {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (θ : ℕ → ℝ) :
    ∀ n : ℕ, IsCompact (region R θ n) ∧ Convex ℝ (region R θ n) ∧
      (interior (region R θ n)).Nonempty := by
  intro n
  induction n with
  | zero => exact ⟨hK, hC, hI⟩
  | succ n ih =>
    obtain ⟨hKn, hCn, hIn⟩ := ih
    have hvol_pos : 0 < volume (region R θ n) := by
      obtain ⟨x, hx⟩ := hIn
      exact lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨x, hx⟩)
        (measure_mono interior_subset)
    have hvol_lt : volume (region R θ n) < ∞ := hKn.measure_lt_top
    have hstep : region R θ (n + 1) =
        region R θ n ∩ rotateAbout (centroid (region R θ n)) (θ n) '' region R θ n := by
      simp [region, hvol_pos, hvol_lt]
    rw [hstep]
    refine ⟨?_, ?_, ?_⟩
    · exact hKn.inter_right (rotateAbout_compact _ _ hKn).isClosed
    · exact hCn.inter (rotateAbout_convex _ _ hCn)
    · have hc : centroid (region R θ n) ∈ interior (region R θ n) :=
        centroid_mem_interior hKn hCn hIn
      rw [interior_inter]
      exact ⟨centroid (region R θ n), hc, rotateAbout_mem_interior _ _ hc⟩

private lemma region_succ_eq {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (θ : ℕ → ℝ) (n : ℕ) :
    region R θ (n + 1) =
      region R θ n ∩ rotateAbout (centroid (region R θ n)) (θ n) '' region R θ n := by
  obtain ⟨hKn, _, hIn⟩ := region_invariants hK hC hI θ n
  have hvol_pos : 0 < volume (region R θ n) := by
    obtain ⟨x, hx⟩ := hIn
    exact lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨x, hx⟩)
      (measure_mono interior_subset)
  have hvol_lt : volume (region R θ n) < ∞ := hKn.measure_lt_top
  simp [region, hvol_pos, hvol_lt]

private lemma region_antitone {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (θ : ℕ → ℝ) : Antitone (region R θ) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [region_succ_eq hK hC hI θ n]
  exact Set.inter_subset_left

private lemma angleLaw_Ioo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * Real.pi) :
    0 < angleLaw (Set.Ioo a b) := by
  have hsub : Set.Ioo a b ⊆ Set.Ico 0 (2 * Real.pi) :=
    fun x hx => ⟨le_trans ha (le_of_lt hx.1), lt_of_lt_of_le hx.2 hb⟩
  rw [angleLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr hsub,
    Real.volume_Ioo, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_pos.mpr
  have hpi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (inv_pos.mpr hpi) (sub_pos.mpr hab)

private lemma ae_hit_Ioo (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * Real.pi) :
    ∀ᵐ θ ∂angleStream, ∃ n, N ≤ n ∧ θ n ∈ Set.Ioo a b := by
  rw [ae_iff]
  have hset : {θ : ℕ → ℝ | ¬ ∃ n, N ≤ n ∧ θ n ∈ Set.Ioo a b} =
      {θ : ℕ → ℝ | ∀ n, N ≤ n → θ n ∉ Set.Ioo a b} := by
    ext θ; simp
  rw [hset]
  let S : Set (ℕ → ℝ) := {θ | ∀ n, N ≤ n → θ n ∉ Set.Ioo a b}
  have hlt1 : angleLaw (Set.Ioo a b)ᶜ < 1 := by
    rw [prob_compl_eq_one_sub measurableSet_Ioo]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ne_of_gt (angleLaw_Ioo_pos ha hab hb))
  have hle : ∀ M : ℕ, angleStream S ≤ (angleLaw (Set.Ioo a b)ᶜ) ^ M := by
    intro M
    have hsub : S ⊆ Set.pi (Finset.Ico N (N + M) : Set ℕ) (fun _ => (Set.Ioo a b)ᶜ) := by
      intro θ hθ n hn
      simp only [Finset.mem_coe, Finset.mem_Ico] at hn
      exact hθ n hn.1
    calc angleStream S
        ≤ angleStream (Set.pi (Finset.Ico N (N + M) : Set ℕ) (fun _ => (Set.Ioo a b)ᶜ)) :=
          measure_mono hsub
      _ = ∏ _ ∈ Finset.Ico N (N + M), angleLaw (Set.Ioo a b)ᶜ := by
          exact Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioo.compl)
      _ = (angleLaw (Set.Ioo a b)ᶜ) ^ M := by
          simp [Finset.prod_const, Nat.card_Ico]
  have htend : Tendsto (fun M : ℕ => (angleLaw (Set.Ioo a b)ᶜ) ^ M) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le

private lemma ae_tail_dense :
    ∀ᵐ θ ∂angleStream, ∀ (N : ℕ) (a b : ℝ), 0 ≤ a → a < b → b ≤ 2 * Real.pi →
      ∃ n, N ≤ n ∧ θ n ∈ Set.Ioo a b := by
  have hrat : ∀ᵐ θ ∂angleStream, ∀ (N : ℕ) (p q : ℚ),
      (0 : ℝ) ≤ (p : ℝ) → (p : ℝ) < (q : ℝ) → (q : ℝ) ≤ 2 * Real.pi →
        ∃ n, N ≤ n ∧ θ n ∈ Set.Ioo (p : ℝ) (q : ℝ) := by
    rw [ae_all_iff]
    intro N
    rw [ae_all_iff]
    intro p
    rw [ae_all_iff]
    intro q
    by_cases h : (0 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Real.pi
    · filter_upwards [ae_hit_Ioo N h.1 h.2.1 h.2.2] with θ hθ _ _ _ using hθ
    · filter_upwards with θ hp hpq hq
      exact absurd ⟨hp, hpq, hq⟩ h
  filter_upwards [hrat] with θ hθ N a b ha hab hb
  obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
  obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
  obtain ⟨n, hn, hmem⟩ := hθ N p q (le_trans ha (le_of_lt hap)) hpq (le_trans (le_of_lt hqb) hb)
  exact ⟨n, hn, lt_trans hap hmem.1, lt_trans hmem.2 hqb⟩

private lemma disk_of_pos_vol_of_dense {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) {θ : ℕ → ℝ}
    (hdense : ∀ (N : ℕ) (a b : ℝ), 0 ≤ a → a < b → b ≤ 2 * Real.pi →
      ∃ n, N ≤ n ∧ θ n ∈ Set.Ioo a b)
    (hpos : 0 < volume (⋂ n : ℕ, region R θ n)) :
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (⋂ n : ℕ, region R θ n) = Metric.closedBall c r := by
  let L : Set ℂ := ⋂ n : ℕ, region R θ n
  have hanti : Antitone (region R θ) := region_antitone hK hC hI θ
  have hKall : ∀ n, IsCompact (region R θ n) := fun n => (region_invariants hK hC hI θ n).1
  have hCall : ∀ n, Convex ℝ (region R θ n) := fun n => (region_invariants hK hC hI θ n).2.1
  have hL_compact : IsCompact L :=
    (hKall 0).of_isClosed_subset (isClosed_iInter fun n => (hKall n).isClosed) (Set.iInter_subset _ 0)
  have hL_convex : Convex ℝ L := convex_iInter hCall
  have hL_lt_top : volume L < ∞ := hL_compact.measure_lt_top
  have hvol_tendsto : Tendsto (fun n => volume (region R θ n)) atTop (𝓝 (volume L)) := by
    exact tendsto_measure_iInter_atTop
      (fun n => (hKall n).isClosed.measurableSet.nullMeasurableSet)
      hanti ⟨0, ne_of_lt hK.measure_lt_top⟩
  have hvol_toReal : Tendsto (fun n => (volume (region R θ n)).toReal) atTop (𝓝 (volume L).toReal) :=
    (ENNReal.tendsto_toReal (ne_of_lt hL_lt_top)).comp hvol_tendsto
  have hint_tendsto :
      Tendsto (fun n => ∫ z in region R θ n, z ∂volume) atTop (𝓝 (∫ z in L, z ∂volume)) :=
    hanti.tendsto_setIntegral (fun n => (hKall n).isClosed.measurableSet)
      (continuous_id.continuousOn.integrableOn_compact hK)
  have hL_toReal_pos : 0 < (volume L).toReal :=
    ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hL_lt_top)
  have hc_tendsto : Tendsto (fun n => centroid (region R θ n)) atTop (𝓝 (centroid L)) := by
    unfold centroid
    exact (hvol_toReal.inv₀ (ne_of_gt hL_toReal_pos)).smul hint_tendsto
  let c : ℂ := centroid L
  have hrot_inv : ∀ (α : ℝ) (z : ℂ), z ∈ L → rotateAbout c α z ∈ L := by
    intro α z hz
    -- Reduce -α modulo 2*pi to [0, 2*pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let k : ℤ := ⌊(-α) / (2 * Real.pi)⌋
    let α' : ℝ := (-α) - (k : ℝ) * (2 * Real.pi)
    have hα'_nonneg : 0 ≤ α' := by
      dsimp [α', k]
      have h1 : (⌊(-α) / (2 * Real.pi)⌋ : ℝ) ≤ (-α) / (2 * Real.pi) := Int.floor_le _
      have h2 := (le_div_iff₀ h2pi).mp h1
      linarith
    have hα'_lt : α' < 2 * Real.pi := by
      dsimp [α', k]
      have h1 : (-α) / (2 * Real.pi) < (⌊(-α) / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 := (div_lt_iff₀ h2pi).mp h1
      linarith
    have hα_eq : rotateAbout c α z = rotateAbout c (-α') z := by
      have hneg : α = -α' + (-k : ℤ) * (2 * Real.pi) := by
        dsimp [α']; push_cast; ring
      rw [hneg, rotateAbout_add_two_pi_mul_int]
    rw [hα_eq]
    have hseq : ∀ j : ℕ, ∃ n, j ≤ n ∧
        θ n ∈ Set.Ioo α' (min (α' + 1 / ((j : ℝ) + 1)) (2 * Real.pi)) := by
      intro j
      apply hdense j α' (min (α' + 1 / ((j : ℝ) + 1)) (2 * Real.pi)) hα'_nonneg
      · exact lt_min (by linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]) hα'_lt
      · exact min_le_right _ _
    choose n hn_ge hn_mem using hseq
    have hn_tendsto : Tendsto n atTop atTop :=
      tendsto_atTop_mono hn_ge tendsto_id
    have hθ_tendsto : Tendsto (fun j => θ (n j)) atTop (𝓝 α') := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
      refine ⟨J, fun j hj => ?_⟩
      have hmem := hn_mem j
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hmem.1)]
      have hlt : θ (n j) < α' + 1 / ((j : ℝ) + 1) := lt_of_lt_of_le hmem.2 (min_le_left _ _)
      have hinv : 1 / ((j : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hj 1
      linarith
    have hw_tendsto :
        Tendsto (fun j => rotateAbout (centroid (region R θ (n j))) (-(θ (n j))) z)
          atTop (𝓝 (rotateAbout c (-α') z)) := by
      have hcont : Continuous (fun p : ℂ × ℝ => rotateAbout p.1 (-p.2) z) := by
        unfold rotateAbout; fun_prop
      exact (hcont.tendsto (c, α')).comp ((hc_tendsto.comp hn_tendsto).prodMk_nhds hθ_tendsto)
    refine Set.mem_iInter.mpr fun m => ?_
    refine (hKall m).isClosed.mem_of_tendsto hw_tendsto ?_
    filter_upwards [Filter.eventually_ge_atTop m] with j hj
    have hz_succ : z ∈ region R θ (n j + 1) := Set.mem_iInter.mp hz (n j + 1)
    rw [region_succ_eq hK hC hI θ (n j)] at hz_succ
    obtain ⟨w, hw_mem, hw_eq⟩ := hz_succ.2
    have hback : rotateAbout (centroid (region R θ (n j))) (-(θ (n j))) z = w := by
      rw [← hw_eq, rotateAbout_neg_rotateAbout]
    rw [hback]
    exact hanti (le_trans hj (hn_ge j)) hw_mem
  have hL_nonempty : L.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [L, hemp] at hpos
  have hcont_dist : ContinuousOn (fun z : ℂ => ‖z - c‖) L := by fun_prop
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hL_compact.exists_isMaxOn hL_nonempty hcont_dist
  let r : ℝ := ‖z₀ - c‖
  have hc_mem_L : c ∈ L := by
    have hrot_pi : rotateAbout c Real.pi z₀ ∈ L := hrot_inv Real.pi z₀ hz₀_mem
    have hpi_eq : rotateAbout c Real.pi z₀ = c - (z₀ - c) := by
      simp [rotateAbout, Complex.exp_pi_mul_I]
      ring
    rw [hpi_eq] at hrot_pi
    have hmid := hL_convex hz₀_mem hrot_pi (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hcalc : (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • (c - (z₀ - c)) = c := by
      simp only [Complex.real_smul]
      push_cast; ring
    rwa [hcalc] at hmid
  have hL_eq : L = Metric.closedBall c r := by
    apply Set.Subset.antisymm
    · intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hz₀_max hz
    · intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      by_cases hwc : w = c
      · rwa [hwc]
      · have hwnorm_pos : 0 < ‖w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
        have hr_pos : 0 < r := lt_of_lt_of_le hwnorm_pos hw
        have hz₀_ne : z₀ - c ≠ 0 := norm_pos_iff.mp hr_pos
        let u : ℂ := (w - c) / (z₀ - c)
        have hu_ne : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hwc) hz₀_ne
        let α : ℝ := Complex.arg u
        let z₁ : ℂ := rotateAbout c α z₀
        have hz₁_mem : z₁ ∈ L := hrot_inv α z₀ hz₀_mem
        have hpolar : Complex.exp ((α : ℂ) * Complex.I) = u / (‖u‖ : ℂ) := by
          have h := Complex.norm_mul_exp_arg_mul_I u
          have hunorm_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne)
          field_simp [hunorm_ne]
          simpa [α, mul_comm] using h
        have hunorm : ‖u‖ = ‖w - c‖ / r := by
          dsimp [u, r]; rw [norm_div]
        have hz₁_sub : z₁ - c = ((r / ‖w - c‖ : ℝ) : ℂ) * (w - c) := by
          dsimp [z₁, rotateAbout]
          rw [add_sub_cancel_left, hpolar, hunorm]
          dsimp [u]
          have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
          have hw_ne : (‖w - c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hwnorm_pos)
          push_cast
          field_simp [hz₀_ne, hr_ne, hw_ne]
        let t : ℝ := ‖w - c‖ / r
        have ht0 : 0 ≤ t := div_nonneg (le_of_lt hwnorm_pos) (le_of_lt hr_pos)
        have ht1 : t ≤ 1 := (div_le_one hr_pos).mpr hw
        have hcombo := hL_convex hc_mem_L hz₁_mem (a := 1 - t) (b := t)
          (sub_nonneg.mpr ht1) ht0 (by ring)
        have hEq_w : (1 - t) • c + t • z₁ = w := by
          have hz₁_eq : z₁ = c + ((r / ‖w - c‖ : ℝ) : ℂ) * (w - c) := by
            rw [← hz₁_sub]; ring
          rw [hz₁_eq]
          simp only [Complex.real_smul]
          dsimp [t]
          have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
          have hw_ne : (‖w - c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hwnorm_pos)
          push_cast
          field_simp [hr_ne, hw_ne]
          ring
        rwa [hEq_w] at hcombo
  have hr_pos : 0 < r := by
    by_contra hle
    have hr0 : r = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hvol0 : volume L = 0 := by
      rw [hL_eq, hr0, Metric.closedBall_zero]
      exact measure_singleton c
    exact (ne_of_gt hpos) hvol0
  exact ⟨c, r, hr_pos, hL_eq⟩

theorem main : OMA.R_mo_265431_R1.H1 := by
  intro R hK hC hI
  filter_upwards [ae_tail_dense] with θ hdense hpos
  exact disk_of_pos_vol_of_dense hK hC hI hdense hpos

end OMA.P_mo_265431_R1_H1

theorem OMA.solution : OMA.R_mo_265431_R1.H1 := OMA.P_mo_265431_R1_H1.main
