import OMAStatements.S_mo_306460
import Mathlib

/-!
Exact reduced integral representation and unit sum for Gaussian argmax probabilities under a
diagonal-plus-low-rank covariance structure.

Conditioning on the common latent factors `z` and the winning coordinate `e_i`, the remaining
coordinates are independent standard Gaussians, so the conditional winning probability factors
via Fubini's theorem into a product of `n - 1` scalar standard Gaussian CDFs (with strict and
weak inequalities agreeing because `gaussianReal 0 1` has no atoms). Ties have measure zero for
the same reason, so the winning probabilities sum to `1`.
-/

namespace MO306460Proof

open MeasureTheory ProbabilityTheory OMA.S_mo_306460

instance instIsProbabilityMeasureStdLaw (n : ℕ) : IsProbabilityMeasure (stdLaw n) := by
  unfold stdLaw
  infer_instance

lemma nullSingleton_std : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal (by norm_num)

lemma gaussianReal_Iio_eq_Iic (x : ℝ) :
    gaussianReal 0 1 (Set.Iio x) = gaussianReal 0 1 (Set.Iic x) := by
  have hIic : Set.Iic x = Set.Iio x ∪ {x} := by
    ext y
    simp [le_iff_lt_or_eq]
  have hdisj : Disjoint (Set.Iio x) {x} := Set.disjoint_singleton_right.mpr (by simp)
  have := nullSingleton_std
  rw [hIic, measure_union hdisj (measurableSet_singleton x), measure_singleton, add_zero]

lemma cdf_nonneg (x : ℝ) : 0 ≤ OMA.S_mo_306460.cdf x :=
  ENNReal.toReal_nonneg

lemma cdf_le_one (x : ℝ) : OMA.S_mo_306460.cdf x ≤ 1 := by
  unfold OMA.S_mo_306460.cdf
  have hle : gaussianReal 0 1 (Set.Iic x) ≤ gaussianReal 0 1 Set.univ := measure_mono (Set.subset_univ _)
  rw [measure_univ] at hle
  have h := ENNReal.toReal_mono (by simp) hle
  simpa using h

lemma ofReal_cdf (x : ℝ) : ENNReal.ofReal (OMA.S_mo_306460.cdf x) = gaussianReal 0 1 (Set.Iic x) := by
  unfold OMA.S_mo_306460.cdf
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

lemma cdf_monotone : Monotone OMA.S_mo_306460.cdf := by
  intro a b hab
  unfold OMA.S_mo_306460.cdf
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.mpr hab))

lemma measurable_cdf : Measurable OMA.S_mo_306460.cdf :=
  cdf_monotone.measurable

/-- Winning event for coordinate `i`: `coord ... j < coord ... i` for all `j ≠ i`. -/
def winSet (n r : ℕ) (mu s : Fin n → ℝ) (B : Fin n → Fin r → ℝ) (i : Fin n) :
    Set ((Fin r → ℝ) × (Fin n → ℝ)) :=
  {x | ∀ j : Fin n, j ≠ i → coord n r mu s B x.1 x.2 j < coord n r mu s B x.1 x.2 i}

/-- Tie event between coordinates `i` and `j`. -/
def tieSet (n r : ℕ) (mu s : Fin n → ℝ) (B : Fin n → Fin r → ℝ) (i j : Fin n) :
    Set ((Fin r → ℝ) × (Fin n → ℝ)) :=
  {x | coord n r mu s B x.1 x.2 j = coord n r mu s B x.1 x.2 i}

lemma continuous_meanAt (n r : ℕ) (mu : Fin n → ℝ) (B : Fin n → Fin r → ℝ) (i : Fin n) :
    Continuous (fun z : Fin r → ℝ => meanAt n r mu B z i) := by
  unfold meanAt
  exact continuous_const.add (continuous_finsetSum _ fun l _ =>
    continuous_const.mul (continuous_apply l))

lemma continuous_coord (n r : ℕ) (mu s : Fin n → ℝ) (B : Fin n → Fin r → ℝ) (i : Fin n) :
    Continuous (fun x : (Fin r → ℝ) × (Fin n → ℝ) => coord n r mu s B x.1 x.2 i) := by
  unfold coord
  exact ((continuous_meanAt n r mu B i).comp continuous_fst).add
    (continuous_const.mul ((continuous_apply i).comp continuous_snd))

lemma measurableSet_winSet (n r : ℕ) (mu s : Fin n → ℝ) (B : Fin n → Fin r → ℝ) (i : Fin n) :
    MeasurableSet (winSet n r mu s B i) := by
  have heq : winSet n r mu s B i =
      ⋂ j : Fin n, ⋂ (_ : j ≠ i),
        {x : (Fin r → ℝ) × (Fin n → ℝ) |
          coord n r mu s B x.1 x.2 j < coord n r mu s B x.1 x.2 i} := by
    ext x
    simp [winSet]
  rw [heq]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (continuous_coord n r mu s B j).measurable
    (continuous_coord n r mu s B i).measurable

lemma measurableSet_tieSet (n r : ℕ) (mu s : Fin n → ℝ) (B : Fin n → Fin r → ℝ) (i j : Fin n) :
    MeasurableSet (tieSet n r mu s B i j) := by
  exact (isClosed_eq (continuous_coord n r mu s B j) (continuous_coord n r mu s B i)).measurableSet

lemma prod_succAbove_eq_prod_erase {α : Type*} [CommMonoid α] {m : ℕ}
    (i : Fin (m + 1)) (F : Fin (m + 1) → α) :
    (∏ k : Fin m, F (i.succAbove k)) = ∏ j ∈ Finset.univ.erase i, F j := by
  refine Finset.prod_bij (fun k _ => i.succAbove k) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩
  · intro k₁ _ k₂ _ h
    exact Fin.succAbove_right_injective h
  · intro j hj
    rw [Finset.mem_erase] at hj
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj.1
    exact ⟨k, Finset.mem_univ _, hk⟩
  · intro k _
    rfl

/-- Threshold for coordinate `j` given `z` and `e_i = t`. -/
noncomputable def thresh (m r : ℕ) (mu s : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin r → ℝ)
    (i : Fin (m + 1)) (z : Fin r → ℝ) (t : ℝ) (j : Fin (m + 1)) : ℝ :=
  (meanAt (m + 1) r mu B z i + s i * t - meanAt (m + 1) r mu B z j) / s j

/-- Product of conditional CDFs for coordinate `i` given `z` and `e_i = t`. -/
noncomputable def condWinCDF (m r : ℕ) (mu s : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin r → ℝ)
    (i : Fin (m + 1)) (z : Fin r → ℝ) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, OMA.S_mo_306460.cdf (thresh m r mu s B i z t j)

lemma measurable_condWinCDF (m r : ℕ) (mu s : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin r → ℝ)
    (i : Fin (m + 1)) (z : Fin r → ℝ) :
    Measurable (condWinCDF m r mu s B i z) := by
  unfold condWinCDF
  refine Finset.measurable_prod _ fun j _ => ?_
  refine measurable_cdf.comp ?_
  unfold thresh
  exact (((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const).div_const
    (s j)).measurable

lemma condWinCDF_nonneg (m r : ℕ) (mu s : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin r → ℝ)
    (i : Fin (m + 1)) (z : Fin r → ℝ) (t : ℝ) :
    0 ≤ condWinCDF m r mu s B i z t :=
  Finset.prod_nonneg fun _ _ => cdf_nonneg _

lemma condWinCDF_le_one (m r : ℕ) (mu s : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin r → ℝ)
    (i : Fin (m + 1)) (z : Fin r → ℝ) (t : ℝ) :
    condWinCDF m r mu s B i z t ≤ 1 :=
  Finset.prod_le_one (fun _ _ => cdf_nonneg _) (fun _ _ => cdf_le_one _)

lemma slice_winSet_measure (m r : ℕ) (mu s : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin r → ℝ)
    (hs : ∀ j, 0 < s j) (i : Fin (m + 1)) (z : Fin r → ℝ) :
    stdLaw (m + 1) (Prod.mk z ⁻¹' winSet (m + 1) r mu s B i) =
      ENNReal.ofReal (∫ t, condWinCDF m r mu s B i z t ∂(gaussianReal 0 1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hmp : MeasurePreserving e (stdLaw (m + 1)) ((gaussianReal 0 1).prod (stdLaw m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) i
  let S : Set (Fin (m + 1) → ℝ) := Prod.mk z ⁻¹' winSet (m + 1) r mu s B i
  have hS_meas : MeasurableSet S := measurable_prodMk_left (measurableSet_winSet (m + 1) r mu s B i)
  let T : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' S
  have hT_meas : MeasurableSet T := e.symm.measurable hS_meas
  have heq_meas : stdLaw (m + 1) S = ((gaussianReal 0 1).prod (stdLaw m)) T := by
    rw [← hmp.map_eq, MeasurableEquiv.map_apply]
    congr 1
    ext x
    simp [T, e]
  rw [heq_meas, Measure.prod_apply hT_meas]
  have hinner : ∀ t : ℝ,
      stdLaw m (Prod.mk t ⁻¹' T) = ENNReal.ofReal (condWinCDF m r mu s B i z t) := by
    intro t
    have hpre : Prod.mk t ⁻¹' T =
        Set.univ.pi (fun k : Fin m => Set.Iio (thresh m r mu s B i z t (i.succAbove k))) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Iio, forall_true_left,
        Set.mem_ofPred_eq, T, S, winSet, coord, thresh, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      have hiff : (∀ j : Fin (m + 1), j ≠ i →
            meanAt (m + 1) r mu B z j + s j * Fin.insertNth (α := fun _ => ℝ) i t f j <
              meanAt (m + 1) r mu B z i + s i * Fin.insertNth (α := fun _ => ℝ) i t f i) ↔
          ∀ k : Fin m,
            meanAt (m + 1) r mu B z (i.succAbove k) +
                s (i.succAbove k) * Fin.insertNth (α := fun _ => ℝ) i t f (i.succAbove k) <
              meanAt (m + 1) r mu B z i + s i * Fin.insertNth (α := fun _ => ℝ) i t f i := by
        constructor
        · intro h k; exact h (i.succAbove k) (Fin.succAbove_ne i k)
        · intro h j hj; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; exact h k
      rw [hiff]
      refine forall_congr' fun k => ?_
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [lt_div_iff₀ (hs (i.succAbove k))]
      constructor <;> intro h <;> linarith
    rw [hpre, stdLaw, Measure.pi_pi]
    simp_rw [gaussianReal_Iio_eq_Iic, ← ofReal_cdf]
    rw [prod_succAbove_eq_prod_erase i
      (fun j => ENNReal.ofReal (OMA.S_mo_306460.cdf (thresh m r mu s B i z t j)))]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => cdf_nonneg _)]
    rfl
  simp_rw [hinner]
  have hint : Integrable (condWinCDF m r mu s B i z) (gaussianReal 0 1) := by
    refine Integrable.of_bound (measurable_condWinCDF m r mu s B i z).aestronglyMeasurable 1 ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (condWinCDF_nonneg m r mu s B i z t)]
    exact condWinCDF_le_one m r mu s B i z t
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (condWinCDF_nonneg m r mu s B i z))).symm

lemma win_eq_reduced_succ (m r : ℕ) (mu s : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin r → ℝ)
    (hs : ∀ j, 0 < s j) (i : Fin (m + 1)) :
    win (m + 1) r mu s B i = reduced (m + 1) r mu s B i := by
  let H : (Fin r → ℝ) → ℝ := fun z => ∫ t, condWinCDF m r mu s B i z t ∂(gaussianReal 0 1)
  have hH_nn : ∀ z, 0 ≤ H z := fun z =>
    integral_nonneg (condWinCDF_nonneg m r mu s B i z)
  have hH_eq : ∀ z, H z = (stdLaw (m + 1) (Prod.mk z ⁻¹' winSet (m + 1) r mu s B i)).toReal := by
    intro z
    rw [slice_winSet_measure m r mu s B hs i z, ENNReal.toReal_ofReal (hH_nn z)]
  have hH_meas : Measurable H := by
    have hfun : H = fun z => (stdLaw (m + 1) (Prod.mk z ⁻¹' winSet (m + 1) r mu s B i)).toReal :=
      funext hH_eq
    rw [hfun]
    exact (measurable_measure_prodMk_left (measurableSet_winSet (m + 1) r mu s B i)).ennreal_toReal
  have hH_le : ∀ z, H z ≤ 1 := by
    intro z
    rw [hH_eq z]
    have hle : stdLaw (m + 1) (Prod.mk z ⁻¹' winSet (m + 1) r mu s B i) ≤ stdLaw (m + 1) Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [measure_univ] at hle
    simpa using ENNReal.toReal_mono (by simp) hle
  have hH_int : Integrable H (stdLaw r) := by
    refine Integrable.of_bound hH_meas.aestronglyMeasurable 1 ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (hH_nn z)]
    exact hH_le z
  have hmeas_win : ((stdLaw r).prod (stdLaw (m + 1))) (winSet (m + 1) r mu s B i) =
      ENNReal.ofReal (∫ z, H z ∂(stdLaw r)) := by
    rw [Measure.prod_apply (measurableSet_winSet (m + 1) r mu s B i)]
    simp_rw [slice_winSet_measure m r mu s B hs i]
    exact (ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ hH_nn)).symm
  have hwin_eq : win (m + 1) r mu s B i =
      (((stdLaw r).prod (stdLaw (m + 1))) (winSet (m + 1) r mu s B i)).toReal := rfl
  rw [hwin_eq, hmeas_win, ENNReal.toReal_ofReal (integral_nonneg hH_nn)]
  rfl

lemma tieSet_measure_zero (m r : ℕ) (mu s : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin r → ℝ)
    (hs : ∀ j, 0 < s j) {i j : Fin (m + 1)} (hij : j ≠ i) :
    ((stdLaw r).prod (stdLaw (m + 1))) (tieSet (m + 1) r mu s B i j) = 0 := by
  rw [Measure.prod_apply (measurableSet_tieSet (m + 1) r mu s B i j)]
  have hzero : ∀ z : Fin r → ℝ,
      stdLaw (m + 1) (Prod.mk z ⁻¹' tieSet (m + 1) r mu s B i j) = 0 := by
    intro z
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp : MeasurePreserving e (stdLaw (m + 1)) ((gaussianReal 0 1).prod (stdLaw m)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) i
    let S : Set (Fin (m + 1) → ℝ) := Prod.mk z ⁻¹' tieSet (m + 1) r mu s B i j
    have hS_meas : MeasurableSet S := measurable_prodMk_left (measurableSet_tieSet (m + 1) r mu s B i j)
    let E : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' S
    have hE_meas : MeasurableSet E := e.symm.measurable hS_meas
    have heq_meas : stdLaw (m + 1) S = ((gaussianReal 0 1).prod (stdLaw m)) E := by
      rw [← hmp.map_eq, MeasurableEquiv.map_apply]
      congr 1
      ext x
      simp [E, e]
    rw [heq_meas, Measure.prod_apply_symm hE_meas]
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
    have hinner : ∀ f : Fin m → ℝ, gaussianReal 0 1 ((fun t => (t, f)) ⁻¹' E) = 0 := by
      intro f
      let t₀ : ℝ := (meanAt (m + 1) r mu B z j + s j * f k - meanAt (m + 1) r mu B z i) / s i
      have hpre : (fun t => (t, f)) ⁻¹' E = {t₀} := by
        ext t
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, E, S, tieSet,
          coord, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, t₀]
        rw [← hk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have hsi : s i ≠ 0 := (hs i).ne'
        rw [eq_div_iff hsi]
        constructor <;> intro h <;> linarith
      have := nullSingleton_std
      rw [hpre, measure_singleton]
    simp [hinner]
  simp [hzero]

lemma sum_win_eq_one (m r : ℕ) (mu s : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin r → ℝ)
    (hs : ∀ j, 0 < s j) :
    ∑ i : Fin (m + 1), win (m + 1) r mu s B i = 1 := by
  let μ := (stdLaw r).prod (stdLaw (m + 1))
  have : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hcompl : μ (⋃ i : Fin (m + 1), winSet (m + 1) r mu s B i)ᶜ = 0 := by
    have hsub : (⋃ i : Fin (m + 1), winSet (m + 1) r mu s B i)ᶜ ⊆
        ⋃ i : Fin (m + 1), ⋃ j : Fin (m + 1), ⋃ (_ : j ≠ i), tieSet (m + 1) r mu s B i j := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hx
      obtain ⟨i₀, _, hi₀_max⟩ :=
        Finset.exists_max_image Finset.univ (fun i => coord (m + 1) r mu s B x.1 x.2 i) Finset.univ_nonempty
      have hx_i₀ := hx i₀
      simp only [winSet, Set.mem_ofPred_eq, not_forall, not_lt] at hx_i₀
      obtain ⟨j, hji₀, hle⟩ := hx_i₀
      have hge := hi₀_max j (Finset.mem_univ j)
      have heq : coord (m + 1) r mu s B x.1 x.2 j = coord (m + 1) r mu s B x.1 x.2 i₀ :=
        le_antisymm hge hle
      exact Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji₀, heq⟩⟩⟩
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    exact tieSet_measure_zero m r mu s B hs hij
  have huniv : μ (⋃ i : Fin (m + 1), winSet (m + 1) r mu s B i) = 1 := by
    have hmeas : MeasurableSet (⋃ i : Fin (m + 1), winSet (m + 1) r mu s B i) :=
      MeasurableSet.iUnion (measurableSet_winSet (m + 1) r mu s B)
    have hadd := measure_add_measure_compl hmeas (μ := μ)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have hdisj : Pairwise fun i j : Fin (m + 1) =>
      Disjoint (winSet (m + 1) r mu s B i) (winSet (m + 1) r mu s B j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 := hxi j hij.symm
    have h2 := hxj i hij
    exact lt_asymm h1 h2
  have hbi : μ (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), winSet (m + 1) r mu s B i) =
      ∑ i : Fin (m + 1), μ (winSet (m + 1) r mu s B i) :=
    measure_biUnion_finset (fun i _ j _ hij => hdisj hij)
      (fun i _ => measurableSet_winSet (m + 1) r mu s B i)
  have hsum_enn : ∑ i : Fin (m + 1), μ (winSet (m + 1) r mu s B i) = 1 := by
    rw [← hbi]
    convert huniv using 2
    ext x
    simp
  have hwin_sum : ∑ i : Fin (m + 1), win (m + 1) r mu s B i =
      (∑ i : Fin (m + 1), μ (winSet (m + 1) r mu s B i)).toReal := by
    symm
    exact ENNReal.toReal_sum fun i _ => measure_ne_top μ _
  rw [hwin_sum, hsum_enn, ENNReal.toReal_one]

end MO306460Proof

open OMA.S_mo_306460 MO306460Proof

theorem OMA.solution : type_of% @OMA.S_mo_306460.main := by
  intro n r mu s B hn hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 : ∀ i : Fin (m + 1), win (m + 1) r mu s B i = reduced (m + 1) r mu s B i :=
    win_eq_reduced_succ m r mu s B hs
  refine ⟨h1, ?_, ?_⟩
  · simp_rw [← h1]
    exact sum_win_eq_one m r mu s B hs
  · intro k
    simp_rw [h1]
