import OMAStatements.S_mo_283979
import Mathlib

/-!
# Proof of MO 283979: Midpoint approximation for expected largest piece

We compute the exact areas of `triangleCap` (`u * v / 2`) and `stripCap` (`(u + v) / 2`)
on `[0, 1] × [0, 1]` by Tonelli's theorem, use monotonicity and measure-preserving involutions
to bound `volume (symmDiff (cap k u v) (cap k u' v')) ≤ ENNReal.ofReal ((|u - u'| + |v - v'|) / 2)`,
deduce coordinatewise `1/2`-Lipschitz continuity of `largest s` on `[0, 1]^n × [0, 1]^n`,
and partition `cubeLaw n` into `m^(2n)` subcubes of side `1 / m` to obtain the `n / (2 * m)` bound.
-/

namespace MO283979Proof

open Set MeasureTheory Filter OMA.S_mo_283979
open scoped Topology

noncomputable section

section Step1

lemma measurableSet_box : MeasurableSet box :=
  measurableSet_Icc.prod measurableSet_Icc

lemma volume_box : volume box = 1 := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

lemma measurableSet_stripCap (u v : ℝ) : MeasurableSet (stripCap u v) := by
  have hEq : stripCap u v = box ∩ {z : Plane | z.2 ≤ (1 - z.1) * u + z.1 * v} := by
    ext z
    rfl
  rw [hEq]
  refine measurableSet_box.inter ?_
  exact (isClosed_le continuous_snd (by fun_prop)).measurableSet

lemma measurableSet_triangleCap (u v : ℝ) : MeasurableSet (triangleCap u v) := by
  by_cases huv : 0 < u ∧ 0 < v
  · have hEq : triangleCap u v = box ∩ {z : Plane | v * z.1 + u * z.2 ≤ u * v} := by
      ext z
      simp [triangleCap, huv]
    rw [hEq]
    refine measurableSet_box.inter ?_
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  · have hEq : triangleCap u v = ∅ := by
      ext z
      simp only [triangleCap, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨_, hu, hv, _⟩
      exact huv ⟨hu, hv⟩
    rw [hEq]
    exact MeasurableSet.empty

lemma volume_stripCap {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    volume (stripCap u v) = ENNReal.ofReal ((u + v) / 2) := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (measurableSet_stripCap u v)]
  have hfiber : ∀ x : ℝ, volume (Prod.mk x ⁻¹' stripCap u v) =
      (Icc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal ((1 - t) * u + t * v)) x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      have h1 : (1 - x) * u + x * v ≤ 1 := by nlinarith [hx.1, hx.2, hu.2, hv.2]
      have hset : Prod.mk x ⁻¹' stripCap u v = Icc (0 : ℝ) ((1 - x) * u + x * v) := by
        ext y
        simp only [mem_preimage, stripCap, box, mem_prod, mem_Icc, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨_, hy0, _⟩, hy⟩
          exact ⟨hy0, hy⟩
        · rintro ⟨hy0, hy⟩
          exact ⟨⟨hx, hy0, le_trans hy h1⟩, hy⟩
      rw [hset, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' stripCap u v = ∅ := by
        ext y
        simp only [mem_preimage, stripCap, box, mem_prod, mem_ofPred_eq, mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨hx', _⟩, _⟩
        exact hx hx'
      rw [hset, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun t : ℝ => (1 - t) * u + t * v) (Icc (0 : ℝ) 1) volume :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t) * u + t * v).integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t : ℝ => (1 - t) * u + t * v := by
    refine ae_restrict_of_forall_mem measurableSet_Icc ?_
    intro t ht
    dsimp only [Pi.zero_apply]
    nlinarith [ht.1, ht.2, hu.1, hv.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by norm_num)]
  have hi1 : IntervalIntegrable (fun t : ℝ => (1 - t) * u) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t) * u).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ => t * v) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => t * v).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi1 hi2]
  simp only [intervalIntegral.integral_mul_const]
  have hi3 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hi4 : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hi3 hi4, intervalIntegral.integral_const, integral_id]
  norm_num
  ring

lemma volume_triangleCap {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    volume (triangleCap u v) = ENNReal.ofReal (u * v / 2) := by
  by_cases huv : u = 0 ∨ v = 0
  · have hzero : u * v / 2 = 0 := by rcases huv with rfl | rfl <;> simp
    have hset : triangleCap u v = ∅ := by
      ext z
      simp only [triangleCap, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨_, hu0, hv0, _⟩
      rcases huv with rfl | rfl <;> linarith
    rw [hset, hzero, measure_empty, ENNReal.ofReal_zero]
  · push Not at huv
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm huv.1)
    have hv0 : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm huv.2)
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (measurableSet_triangleCap u v)]
    have hfiber : ∀ x : ℝ, volume (Prod.mk x ⁻¹' triangleCap u v) =
        (Icc (0 : ℝ) u).indicator (fun t => ENNReal.ofReal (v - v / u * t)) x := by
      intro x
      by_cases hx : x ∈ Icc (0 : ℝ) u
      · rw [indicator_of_mem hx]
        have h1 : v - v / u * x ≤ 1 := by
          have : 0 ≤ v / u * x := mul_nonneg (div_nonneg hv0.le hu0.le) hx.1
          linarith [hv.2]
        have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, le_trans hx.2 hu.2⟩
        have hset : Prod.mk x ⁻¹' triangleCap u v = Icc (0 : ℝ) (v - v / u * x) := by
          ext y
          simp only [mem_preimage, triangleCap, box, mem_prod, mem_Icc, mem_ofPred_eq]
          constructor
          · rintro ⟨⟨_, hy0, _⟩, _, _, hle⟩
            refine ⟨hy0, ?_⟩
            have : u * y ≤ u * (v - v / u * x) := by
              have hvu : u * (v - v / u * x) = u * v - v * x := by
                field_simp [hu0.ne']
              linarith
            exact (mul_le_mul_iff_right₀ hu0).mp this
          · rintro ⟨hy0, hy⟩
            refine ⟨⟨hx1, hy0, le_trans hy h1⟩, hu0, hv0, ?_⟩
            have : u * y ≤ u * (v - v / u * x) := (mul_le_mul_iff_right₀ hu0).mpr hy
            have hvu : u * (v - v / u * x) = u * v - v * x := by
              field_simp [hu0.ne']
            linarith
        rw [hset, Real.volume_Icc, sub_zero]
      · rw [indicator_of_notMem hx]
        have hset : Prod.mk x ⁻¹' triangleCap u v = ∅ := by
          ext y
          simp only [mem_preimage, triangleCap, box, mem_prod, mem_Icc, mem_ofPred_eq,
            mem_empty_iff_false, iff_false]
          rintro ⟨⟨hx', hy0, _⟩, _, _, hle⟩
          have hxgt : u < x := by
            by_contra hle_xu
            exact hx ⟨hx'.1, not_lt.mp hle_xu⟩
          have : u * v < v * x := by nlinarith
          have : 0 ≤ u * y := mul_nonneg hu0.le hy0
          linarith
        rw [hset, measure_empty]
    simp_rw [hfiber]
    rw [lintegral_indicator measurableSet_Icc]
    have hint : IntegrableOn (fun t : ℝ => v - v / u * t) (Icc (0 : ℝ) u) volume :=
      (by fun_prop : Continuous fun t : ℝ => v - v / u * t).integrableOn_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) u)] fun t : ℝ => v - v / u * t := by
      refine ae_restrict_of_forall_mem measurableSet_Icc ?_
      intro t ht
      dsimp only [Pi.zero_apply]
      have : v / u * t ≤ v / u * u := by
        gcongr
        exact ht.2
      have hvu : v / u * u = v := div_mul_cancel₀ v hu0.ne'
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hu0.le]
    have hi1 : IntervalIntegrable (fun _ : ℝ => v) volume 0 u := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun t : ℝ => v / u * t) volume 0 u :=
      (by fun_prop : Continuous fun t : ℝ => v / u * t).intervalIntegrable 0 u
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp [hu0.ne']
    ring

end Step1

section Step2

lemma triangleCap_mono_left {u u' v : ℝ} (huu' : u ≤ u') :
    triangleCap u v ⊆ triangleCap u' v := by
  intro z hz
  rcases hz with ⟨hzb, hu0, hv0, hle⟩
  refine ⟨hzb, lt_of_lt_of_le hu0 huu', hv0, ?_⟩
  have hx0 : 0 ≤ z.1 := hzb.1.1
  have hy_le_v : u * z.2 ≤ u * v := by nlinarith
  have hz2 : z.2 ≤ v := (mul_le_mul_iff_right₀ hu0).mp hy_le_v
  nlinarith

lemma triangleCap_mono_right {u v v' : ℝ} (hvv' : v ≤ v') :
    triangleCap u v ⊆ triangleCap u v' := by
  intro z hz
  rcases hz with ⟨hzb, hu0, hv0, hle⟩
  refine ⟨hzb, hu0, lt_of_lt_of_le hv0 hvv', ?_⟩
  have hy0 : 0 ≤ z.2 := hzb.2.1
  have hx_le_u : v * z.1 ≤ v * u := by nlinarith
  have hz1 : z.1 ≤ u := (mul_le_mul_iff_right₀ hv0).mp hx_le_u
  nlinarith

lemma stripCap_mono_left {u u' v : ℝ} (huu' : u ≤ u') :
    stripCap u v ⊆ stripCap u' v := by
  intro z hz
  rcases hz with ⟨hzb, hle⟩
  refine ⟨hzb, ?_⟩
  have hx0 : 0 ≤ 1 - z.1 := sub_nonneg.mpr hzb.1.2
  nlinarith

lemma stripCap_mono_right {u v v' : ℝ} (hvv' : v ≤ v') :
    stripCap u v ⊆ stripCap u v' := by
  intro z hz
  rcases hz with ⟨hzb, hle⟩
  refine ⟨hzb, ?_⟩
  have hx0 : 0 ≤ z.1 := hzb.1.1
  nlinarith

lemma measurePreserving_reflectX : MeasurePreserving reflectX volume volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).prod (MeasurePreserving.id volume)

lemma measurePreserving_reflectY : MeasurePreserving reflectY volume volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume (1 : ℝ))

lemma measurePreserving_reflectXY : MeasurePreserving reflectXY volume volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).prod
    (Measure.measurePreserving_sub_left volume (1 : ℝ))

lemma measurePreserving_swap : MeasurePreserving (Prod.swap : Plane → Plane) volume volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact Measure.measurePreserving_swap

lemma involutive_reflectX : Function.Involutive reflectX := by
  intro z
  ext <;> simp [reflectX]

lemma involutive_reflectY : Function.Involutive reflectY := by
  intro z
  ext <;> simp [reflectY]

lemma involutive_reflectXY : Function.Involutive reflectXY := by
  intro z
  ext <;> simp [reflectXY]

lemma volume_image_involution {f : Plane → Plane} (hmp : MeasurePreserving f volume volume)
    (hinv : Function.Involutive f) {S : Set Plane} (hS : MeasurableSet S) :
    volume (f '' S) = volume S := by
  rw [Set.image_eq_preimage_of_inverse hinv hinv]
  exact hmp.measure_preimage hS.nullMeasurableSet

lemma image_symmDiff_of_injective {f : Plane → Plane} (hf : Function.Injective f)
    (A B : Set Plane) : f '' (symmDiff A B) = symmDiff (f '' A) (f '' B) := by
  ext z
  simp only [Set.mem_image, Set.mem_symmDiff]
  constructor
  · rintro ⟨w, ⟨hwA, hwB⟩ | ⟨hwB, hwA⟩, rfl⟩
    · left
      exact ⟨⟨w, hwA, rfl⟩, fun ⟨w', hw'B, hEq⟩ => hwB (hf hEq ▸ hw'B)⟩
    · right
      exact ⟨⟨w, hwB, rfl⟩, fun ⟨w', hw'A, hEq⟩ => hwA (hf hEq ▸ hw'A)⟩
  · rintro (⟨⟨w, hwA, rfl⟩, hnot⟩ | ⟨⟨w, hwB, rfl⟩, hnot⟩)
    · exact ⟨w, Or.inl ⟨hwA, fun hwB => hnot ⟨w, hwB, rfl⟩⟩, rfl⟩
    · exact ⟨w, Or.inr ⟨hwB, fun hwA => hnot ⟨w, hwA, rfl⟩⟩, rfl⟩

lemma volume_symmDiff_triangleCap_left {u u' v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    volume (symmDiff (triangleCap u v) (triangleCap u' v)) ≤ ENNReal.ofReal (|u - u'| / 2) := by
  wlog hle : u ≤ u' generalizing u u'
  · rw [symmDiff_comm, abs_sub_comm]
    exact this hu' hu (le_of_not_ge hle)
  have hsub : triangleCap u v ⊆ triangleCap u' v := triangleCap_mono_left hle
  rw [symmDiff_of_le hsub, measure_sdiff hsub (measurableSet_triangleCap u v).nullMeasurableSet]
  · rw [volume_triangleCap hu' hv, volume_triangleCap hu hv,
      ← ENNReal.ofReal_sub _ (by nlinarith [hu.1, hv.1])]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    nlinarith [hv.1, hv.2, sub_nonneg.mpr hle]
  · rw [volume_triangleCap hu hv]
    exact ENNReal.ofReal_lt_top.ne

lemma volume_symmDiff_triangleCap_right {u v v' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) :
    volume (symmDiff (triangleCap u v) (triangleCap u v')) ≤ ENNReal.ofReal (|v - v'| / 2) := by
  wlog hle : v ≤ v' generalizing v v'
  · rw [symmDiff_comm, abs_sub_comm]
    exact this hv' hv (le_of_not_ge hle)
  have hsub : triangleCap u v ⊆ triangleCap u v' := triangleCap_mono_right hle
  rw [symmDiff_of_le hsub, measure_sdiff hsub (measurableSet_triangleCap u v).nullMeasurableSet]
  · rw [volume_triangleCap hu hv', volume_triangleCap hu hv,
      ← ENNReal.ofReal_sub _ (by nlinarith [hu.1, hv.1])]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    nlinarith [hu.1, hu.2, sub_nonneg.mpr hle]
  · rw [volume_triangleCap hu hv]
    exact ENNReal.ofReal_lt_top.ne

lemma volume_symmDiff_stripCap_left {u u' v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    volume (symmDiff (stripCap u v) (stripCap u' v)) ≤ ENNReal.ofReal (|u - u'| / 2) := by
  wlog hle : u ≤ u' generalizing u u'
  · rw [symmDiff_comm, abs_sub_comm]
    exact this hu' hu (le_of_not_ge hle)
  have hsub : stripCap u v ⊆ stripCap u' v := stripCap_mono_left hle
  rw [symmDiff_of_le hsub, measure_sdiff hsub (measurableSet_stripCap u v).nullMeasurableSet]
  · rw [volume_stripCap hu' hv, volume_stripCap hu hv,
      ← ENNReal.ofReal_sub _ (by linarith [hu.1, hv.1])]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · rw [volume_stripCap hu hv]
    exact ENNReal.ofReal_lt_top.ne

lemma volume_symmDiff_stripCap_right {u v v' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) :
    volume (symmDiff (stripCap u v) (stripCap u v')) ≤ ENNReal.ofReal (|v - v'| / 2) := by
  wlog hle : v ≤ v' generalizing v v'
  · rw [symmDiff_comm, abs_sub_comm]
    exact this hv' hv (le_of_not_ge hle)
  have hsub : stripCap u v ⊆ stripCap u v' := stripCap_mono_right hle
  rw [symmDiff_of_le hsub, measure_sdiff hsub (measurableSet_stripCap u v).nullMeasurableSet]
  · rw [volume_stripCap hu hv', volume_stripCap hu hv,
      ← ENNReal.ofReal_sub _ (by linarith [hu.1, hv.1])]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · rw [volume_stripCap hu hv]
    exact ENNReal.ofReal_lt_top.ne

lemma volume_symmDiff_triangleCap {u u' v v' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) :
    volume (symmDiff (triangleCap u v) (triangleCap u' v')) ≤
      ENNReal.ofReal ((|u - u'| + |v - v'|) / 2) := by
  have htri : symmDiff (triangleCap u v) (triangleCap u' v') ⊆
      symmDiff (triangleCap u v) (triangleCap u' v) ∪
        symmDiff (triangleCap u' v) (triangleCap u' v') := by
    intro z hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hmid : z ∈ triangleCap u' v
      · exact Or.inr (Or.inl ⟨hmid, h2⟩)
      · exact Or.inl (Or.inl ⟨h1, hmid⟩)
    · by_cases hmid : z ∈ triangleCap u' v
      · exact Or.inl (Or.inr ⟨hmid, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, hmid⟩)
  calc volume (symmDiff (triangleCap u v) (triangleCap u' v'))
      ≤ volume (symmDiff (triangleCap u v) (triangleCap u' v) ∪
          symmDiff (triangleCap u' v) (triangleCap u' v')) := measure_mono htri
    _ ≤ volume (symmDiff (triangleCap u v) (triangleCap u' v)) +
          volume (symmDiff (triangleCap u' v) (triangleCap u' v')) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (|u - u'| / 2) + ENNReal.ofReal (|v - v'| / 2) :=
          add_le_add (volume_symmDiff_triangleCap_left hu hu' hv)
            (volume_symmDiff_triangleCap_right hu' hv hv')
    _ = ENNReal.ofReal ((|u - u'| + |v - v'|) / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf

lemma volume_symmDiff_stripCap {u u' v v' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) :
    volume (symmDiff (stripCap u v) (stripCap u' v')) ≤
      ENNReal.ofReal ((|u - u'| + |v - v'|) / 2) := by
  have htri : symmDiff (stripCap u v) (stripCap u' v') ⊆
      symmDiff (stripCap u v) (stripCap u' v) ∪
        symmDiff (stripCap u' v) (stripCap u' v') := by
    intro z hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hmid : z ∈ stripCap u' v
      · exact Or.inr (Or.inl ⟨hmid, h2⟩)
      · exact Or.inl (Or.inl ⟨h1, hmid⟩)
    · by_cases hmid : z ∈ stripCap u' v
      · exact Or.inl (Or.inr ⟨hmid, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, hmid⟩)
  calc volume (symmDiff (stripCap u v) (stripCap u' v'))
      ≤ volume (symmDiff (stripCap u v) (stripCap u' v) ∪
          symmDiff (stripCap u' v) (stripCap u' v')) := measure_mono htri
    _ ≤ volume (symmDiff (stripCap u v) (stripCap u' v)) +
          volume (symmDiff (stripCap u' v) (stripCap u' v')) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (|u - u'| / 2) + ENNReal.ofReal (|v - v'| / 2) :=
          add_le_add (volume_symmDiff_stripCap_left hu hu' hv)
            (volume_symmDiff_stripCap_right hu' hv hv')
    _ = ENNReal.ofReal ((|u - u'| + |v - v'|) / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf

lemma volume_symmDiff_cap_le (k : Fin 6) {u u' v v' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) :
    volume (symmDiff (cap k u v) (cap k u' v')) ≤
      ENNReal.ofReal ((|u - u'| + |v - v'|) / 2) := by
  fin_cases k
  · exact volume_symmDiff_triangleCap hu hu' hv hv'
  · dsimp only [cap]
    rw [← image_symmDiff_of_injective involutive_reflectX.injective,
      volume_image_involution measurePreserving_reflectX involutive_reflectX
        ((measurableSet_triangleCap u v).symmDiff (measurableSet_triangleCap u' v'))]
    exact volume_symmDiff_triangleCap hu hu' hv hv'
  · dsimp only [cap]
    rw [← image_symmDiff_of_injective involutive_reflectY.injective,
      volume_image_involution measurePreserving_reflectY involutive_reflectY
        ((measurableSet_triangleCap u v).symmDiff (measurableSet_triangleCap u' v'))]
    exact volume_symmDiff_triangleCap hu hu' hv hv'
  · dsimp only [cap]
    rw [← image_symmDiff_of_injective involutive_reflectXY.injective,
      volume_image_involution measurePreserving_reflectXY involutive_reflectXY
        ((measurableSet_triangleCap u v).symmDiff (measurableSet_triangleCap u' v'))]
    exact volume_symmDiff_triangleCap hu hu' hv hv'
  · exact volume_symmDiff_stripCap hu hu' hv hv'
  · dsimp only [cap]
    rw [← image_symmDiff_of_injective Prod.swap_injective,
      volume_image_involution measurePreserving_swap (fun z : Plane => Prod.swap_swap z)
        ((measurableSet_stripCap u v).symmDiff (measurableSet_stripCap u' v'))]
    exact volume_symmDiff_stripCap hu hu' hv hv'

end Step2

section Step3

def IccCube (n : ℕ) : Set (Ends n) :=
  (Set.univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun _ : Fin n => Icc (0 : ℝ) 1)

lemma cell_diff_subset {n : ℕ} (s : Fin n → Fin 6) (e e' : Ends n) (b : Fin n → Bool) :
    cell s e b \ cell s e' b ⊆
      ⋃ i : Fin n, symmDiff (cap (s i) (e.1 i) (e.2 i)) (cap (s i) (e'.1 i) (e'.2 i)) := by
  intro z ⟨hz, hz'⟩
  have hzb : z ∈ box := hz.1
  have hnot : ¬ ∀ i, (z ∈ cap (s i) (e'.1 i) (e'.2 i) ↔ b i = true) :=
    fun h => hz' ⟨hzb, h⟩
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have he := hz.2 i
  rcases hi with ⟨hmem, hnb⟩ | ⟨hnot, hbi⟩
  · have hnot1 : z ∉ cap (s i) (e.1 i) (e.2 i) := fun h1 => hnb (he.mp h1)
    exact Or.inr ⟨hmem, hnot1⟩
  · have hmem1 : z ∈ cap (s i) (e.1 i) (e.2 i) := he.mpr hbi
    exact Or.inl ⟨hmem1, hnot⟩

lemma volume_cell_ne_top {n : ℕ} (s : Fin n → Fin 6) (e : Ends n) (b : Fin n → Bool) :
    volume (cell s e b) ≠ ⊤ := by
  have hsub : cell s e b ⊆ box := fun _ hz => hz.1
  refine ne_of_lt (lt_of_le_of_lt (measure_mono hsub) ?_)
  rw [volume_box]
  exact ENNReal.one_lt_top

lemma volume_real_cell_sub_le {n : ℕ} (s : Fin n → Fin 6) {e e' : Ends n}
    (he : e ∈ IccCube n) (he' : e' ∈ IccCube n) (b : Fin n → Bool) :
    volume.real (cell s e b) - volume.real (cell s e' b) ≤
      ∑ i : Fin n, (|e.1 i - e'.1 i| + |e.2 i - e'.2 i|) / 2 := by
  have hsub : cell s e b ⊆ cell s e' b ∪ (cell s e b \ cell s e' b) := by
    intro z hz
    by_cases hz' : z ∈ cell s e' b
    · exact Or.inl hz'
    · exact Or.inr ⟨hz, hz'⟩
  have hdiff : volume (cell s e b \ cell s e' b) ≤
      ENNReal.ofReal (∑ i : Fin n, (|e.1 i - e'.1 i| + |e.2 i - e'.2 i|) / 2) := by
    calc volume (cell s e b \ cell s e' b)
        ≤ volume (⋃ i : Fin n,
            symmDiff (cap (s i) (e.1 i) (e.2 i)) (cap (s i) (e'.1 i) (e'.2 i))) :=
              measure_mono (cell_diff_subset s e e' b)
      _ ≤ ∑ i : Fin n,
            volume (symmDiff (cap (s i) (e.1 i) (e.2 i)) (cap (s i) (e'.1 i) (e'.2 i))) :=
              measure_iUnion_fintype_le volume _
      _ ≤ ∑ i : Fin n, ENNReal.ofReal ((|e.1 i - e'.1 i| + |e.2 i - e'.2 i|) / 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact volume_symmDiff_cap_le (s i)
                (he.1 i (mem_univ i)) (he'.1 i (mem_univ i))
                (he.2 i (mem_univ i)) (he'.2 i (mem_univ i))
      _ = ENNReal.ofReal (∑ i : Fin n, (|e.1 i - e'.1 i| + |e.2 i - e'.2 i|) / 2) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              intro i _
              positivity
  have hvol : volume (cell s e b) ≤ volume (cell s e' b) +
      ENNReal.ofReal (∑ i : Fin n, (|e.1 i - e'.1 i| + |e.2 i - e'.2 i|) / 2) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hdiff))
  have hreal : volume.real (cell s e b) ≤ volume.real (cell s e' b) +
      (∑ i : Fin n, (|e.1 i - e'.1 i| + |e.2 i - e'.2 i|) / 2) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨volume_cell_ne_top s e' b,
      ENNReal.ofReal_ne_top⟩) hvol
    rw [ENNReal.toReal_add (volume_cell_ne_top s e' b) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => by positivity)] at this
    exact this
  linarith

lemma abs_largest_sub_le {n : ℕ} (s : Fin n → Fin 6) {e e' : Ends n}
    (he : e ∈ IccCube n) (he' : e' ∈ IccCube n) :
    |largest s e - largest s e'| ≤
      ∑ i : Fin n, (|e.1 i - e'.1 i| + |e.2 i - e'.2 i|) / 2 := by
  have hhalf : ∀ a a' : Ends n, a ∈ IccCube n → a' ∈ IccCube n →
      largest s a - largest s a' ≤ ∑ i : Fin n, (|a.1 i - a'.1 i| + |a.2 i - a'.2 i|) / 2 := by
    intro a a' ha ha'
    have hle : largest s a ≤
        largest s a' + ∑ i : Fin n, (|a.1 i - a'.1 i| + |a.2 i - a'.2 i|) / 2 := by
      unfold largest
      refine Finset.sup'_le Finset.univ_nonempty _ fun b hb => ?_
      have hcell := volume_real_cell_sub_le s ha ha' b
      have hsup : volume.real (cell s a' b) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun b' => volume.real (cell s a' b')) :=
        Finset.le_sup' (fun b' => volume.real (cell s a' b')) hb
      linarith
    linarith
  rw [abs_sub_le_iff]
  constructor
  · exact hhalf e e' he he'
  · have hsym : ∑ i : Fin n, (|e'.1 i - e.1 i| + |e'.2 i - e.2 i|) / 2 =
        ∑ i : Fin n, (|e.1 i - e'.1 i| + |e.2 i - e'.2 i|) / 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_sub_comm (e'.1 i), abs_sub_comm (e'.2 i)]
    linarith [hhalf e' e he' he]

lemma continuousOn_largest {n : ℕ} (s : Fin n → Fin 6) :
    ContinuousOn (largest s) (IccCube n) := by
  rw [Metric.continuousOn_iff]
  intro e he ε hε
  refine ⟨ε / ((n : ℝ) + 1), div_pos hε (by positivity), ?_⟩
  intro e' he' hdist
  have hlip := abs_largest_sub_le s he' he
  rw [Real.dist_eq]
  by_cases hn : n = 0
  · subst hn
    simp at hlip
    rw [hlip, abs_zero]
    exact hε
  · have hsum : ∑ i : Fin n, (|e'.1 i - e.1 i| + |e'.2 i - e.2 i|) / 2 ≤
        (n : ℝ) * dist e' e := by
      have hterm : ∀ i : Fin n, (|e'.1 i - e.1 i| + |e'.2 i - e.2 i|) / 2 ≤ dist e' e := by
        intro i
        have h1 : |e'.1 i - e.1 i| ≤ dist e' e := by
          have ha : |e'.1 i - e.1 i| = ‖(e'.1 - e.1) i‖ := by simp [Real.norm_eq_abs]
          have hb : ‖(e'.1 - e.1) i‖ ≤ ‖e'.1 - e.1‖ := norm_le_pi_norm (e'.1 - e.1) i
          have hc : ‖e'.1 - e.1‖ ≤ ‖e' - e‖ := norm_fst_le (e' - e)
          rw [dist_eq_norm]
          linarith
        have h2 : |e'.2 i - e.2 i| ≤ dist e' e := by
          have ha : |e'.2 i - e.2 i| = ‖(e'.2 - e.2) i‖ := by simp [Real.norm_eq_abs]
          have hb : ‖(e'.2 - e.2) i‖ ≤ ‖e'.2 - e.2‖ := norm_le_pi_norm (e'.2 - e.2) i
          have hc : ‖e'.2 - e.2‖ ≤ ‖e' - e‖ := norm_snd_le (e' - e)
          rw [dist_eq_norm]
          linarith
        linarith
      calc ∑ i : Fin n, (|e'.1 i - e.1 i| + |e'.2 i - e.2 i|) / 2
          ≤ ∑ _i : Fin n, dist e' e := Finset.sum_le_sum fun i _ => hterm i
        _ = (n : ℝ) * dist e' e := by simp
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hmul : (n : ℝ) * dist e' e < (n : ℝ) * (ε / ((n : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hdist hn0
    have hlt_eps : (n : ℝ) * (ε / ((n : ℝ) + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

end Step3

section Step4

def subIco (m : ℕ) (j : Fin m) : Set ℝ :=
  Ico ((j.val : ℝ) / m) (((j.val : ℝ) + 1) / m)

def IcoCube (n : ℕ) : Set (Ends n) :=
  (Set.univ.pi fun _ : Fin n => Ico (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun _ : Fin n => Ico (0 : ℝ) 1)

def gridCell (n m : ℕ) (j : (Fin n → Fin m) × (Fin n → Fin m)) : Set (Ends n) :=
  (Set.univ.pi fun i => subIco m (j.1 i)) ×ˢ
    (Set.univ.pi fun i => subIco m (j.2 i))

def gridMid (n m : ℕ) (j : (Fin n → Fin m) × (Fin n → Fin m)) : Ends n :=
  (fun i => OMA.S_mo_283979.midpoint (j.1 i), fun i => OMA.S_mo_283979.midpoint (j.2 i))

lemma isFiniteMeasure_unitIcc : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

lemma isFiniteMeasure_cubeLaw (n : ℕ) : IsFiniteMeasure (cubeLaw n) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_unitIcc
  unfold cubeLaw
  infer_instance

lemma cubeLaw_IcoCube (n : ℕ) : cubeLaw n (IcoCube n) = 1 := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_unitIcc
  unfold cubeLaw IcoCube
  rw [Measure.prod_prod, Measure.pi_pi]
  have hval : (volume.restrict (Icc (0 : ℝ) 1)) (Ico (0 : ℝ) 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr Ico_subset_Icc_self,
      Real.volume_Ico]
    simp
  simp [hval]

lemma cubeLaw_univ (n : ℕ) : cubeLaw n Set.univ = 1 := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_unitIcc
  unfold cubeLaw
  have hpi : (Set.univ : Set (Fin n → ℝ)) = Set.univ.pi fun _ : Fin n => (Set.univ : Set ℝ) := by
    simp
  rw [← Set.univ_prod_univ, Measure.prod_prod, hpi, Measure.pi_pi,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  simp

lemma cubeLaw_IcoCube_compl (n : ℕ) : cubeLaw n (IcoCube n)ᶜ = 0 := by
  have : IsFiniteMeasure (cubeLaw n) := isFiniteMeasure_cubeLaw n
  have hm : MeasurableSet (IcoCube n) :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  rw [measure_compl hm (measure_ne_top _ _), cubeLaw_univ, cubeLaw_IcoCube, tsub_self]

lemma integrableOn_largest_IccCube {n : ℕ} (s : Fin n → Fin 6) :
    IntegrableOn (largest s) (IccCube n) (cubeLaw n) := by
  have : IsFiniteMeasure (cubeLaw n) := isFiniteMeasure_cubeLaw n
  have hcompact : IsCompact (IccCube n) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  exact (continuousOn_largest s).integrableOn_compact hcompact

lemma subIco_subset_Ico {m : ℕ} (j : Fin m) : subIco m j ⊆ Ico (0 : ℝ) 1 := by
  intro x hx
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm0.le) hx.1, ?_⟩
  have hj1 : (j.val : ℝ) + 1 ≤ m := by
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hle1 : ((j.val : ℝ) + 1) / m ≤ 1 := (div_le_one hm0).mpr hj1
  exact lt_of_lt_of_le hx.2 hle1

lemma subIco_subset_Icc {m : ℕ} (j : Fin m) : subIco m j ⊆ Icc (0 : ℝ) 1 :=
  (subIco_subset_Ico j).trans Ico_subset_Icc_self

lemma subIco_disjoint {m : ℕ} {j1 j2 : Fin m} (hne : j1 ≠ j2) :
    Disjoint (subIco m j1) (subIco m j2) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j1).ne')
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hstep : (j1.val : ℝ) + 1 ≤ j2.val := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hle : ((j1.val : ℝ) + 1) / m ≤ (j2.val : ℝ) / m :=
      div_le_div_of_nonneg_right hstep hm0.le
    linarith [hx1.2, hx2.1]
  · have hstep : (j2.val : ℝ) + 1 ≤ j1.val := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hle : ((j2.val : ℝ) + 1) / m ≤ (j1.val : ℝ) / m :=
      div_le_div_of_nonneg_right hstep hm0.le
    linarith [hx2.2, hx1.1]

lemma iUnion_subIco {m : ℕ} (hm : 0 < m) : (⋃ j : Fin m, subIco m j) = Ico (0 : ℝ) 1 := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    exact subIco_subset_Ico j hj
  · intro hx
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hxm0 : 0 ≤ x * m := mul_nonneg hx.1 hm0.le
    have hxm_lt : x * m < m := by nlinarith [hx.2]
    have hk_lt : ⌊x * m⌋₊ < m := (Nat.floor_lt hxm0).mpr hxm_lt
    refine ⟨⟨⌊x * m⌋₊, hk_lt⟩, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hm0]
      exact Nat.floor_le hxm0
    · rw [lt_div_iff₀ hm0]
      exact Nat.lt_floor_add_one (x * m)

lemma biUnion_gridCell (n m : ℕ) (hm : 0 < m) :
    (⋃ j ∈ (Finset.univ : Finset ((Fin n → Fin m) × (Fin n → Fin m))), gridCell n m j) =
      IcoCube n := by
  ext e
  simp only [Finset.mem_univ, iUnion_true, mem_iUnion, gridCell, IcoCube, mem_prod, mem_univ_pi]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩⟩
    exact ⟨fun i => subIco_subset_Ico (j.1 i) (h1 i),
      fun i => subIco_subset_Ico (j.2 i) (h2 i)⟩
  · rintro ⟨h1, h2⟩
    have hex1 : ∀ i : Fin n, ∃ a : Fin m, e.1 i ∈ subIco m a := by
      intro i
      have : e.1 i ∈ ⋃ a : Fin m, subIco m a := by
        rw [iUnion_subIco hm]
        exact h1 i
      exact mem_iUnion.mp this
    have hex2 : ∀ i : Fin n, ∃ a : Fin m, e.2 i ∈ subIco m a := by
      intro i
      have : e.2 i ∈ ⋃ a : Fin m, subIco m a := by
        rw [iUnion_subIco hm]
        exact h2 i
      exact mem_iUnion.mp this
    choose f1 hf1 using hex1
    choose f2 hf2 using hex2
    exact ⟨(f1, f2), ⟨hf1, hf2⟩⟩

lemma gridCell_pairwise_disjoint (n m : ℕ) :
    (↑(Finset.univ : Finset ((Fin n → Fin m) × (Fin n → Fin m))) :
        Set ((Fin n → Fin m) × (Fin n → Fin m))).Pairwise
      (Function.onFun Disjoint (gridCell n m)) := by
  intro j1 _ j2 _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro e he1 he2
  have hne_coord : j1.1 ≠ j2.1 ∨ j1.2 ≠ j2.2 := by
    by_contra hboth
    push Not at hboth
    exact hne (Prod.ext hboth.1 hboth.2)
  rcases hne_coord with h1 | h2
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h1
    exact Set.disjoint_left.mp (subIco_disjoint hi)
      (he1.1 i (mem_univ i)) (he2.1 i (mem_univ i))
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h2
    exact Set.disjoint_left.mp (subIco_disjoint hi)
      (he1.2 i (mem_univ i)) (he2.2 i (mem_univ i))

lemma measurableSet_gridCell (n m : ℕ) (j : (Fin n → Fin m) × (Fin n → Fin m)) :
    MeasurableSet (gridCell n m j) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).prod
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

lemma gridCell_subset_IcoCube (n m : ℕ) (j : (Fin n → Fin m) × (Fin n → Fin m)) :
    gridCell n m j ⊆ IcoCube n := fun _ he =>
  ⟨fun i _ => subIco_subset_Ico (j.1 i) (he.1 i (mem_univ i)),
   fun i _ => subIco_subset_Ico (j.2 i) (he.2 i (mem_univ i))⟩

lemma IcoCube_subset_IccCube (n : ℕ) : IcoCube n ⊆ IccCube n := fun _ he =>
  ⟨fun i _ => Ico_subset_Icc_self (he.1 i (mem_univ i)),
   fun i _ => Ico_subset_Icc_self (he.2 i (mem_univ i))⟩

lemma cubeLaw_gridCell_real (n m : ℕ) (hm : 0 < m)
    (j : (Fin n → Fin m) × (Fin n → Fin m)) :
    (cubeLaw n).real (gridCell n m j) = 1 / (m : ℝ) ^ (2 * n) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_unitIcc
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsingle : ∀ a : Fin m, (volume.restrict (Icc (0 : ℝ) 1)) (subIco m a) =
      ENNReal.ofReal (1 / (m : ℝ)) := by
    intro a
    have hm_sub : MeasurableSet (subIco m a) := measurableSet_Ico
    rw [Measure.restrict_apply hm_sub, inter_eq_left.mpr (subIco_subset_Icc a), subIco,
      Real.volume_Ico]
    congr 1
    field_simp [hm0.ne']
    ring
  rw [measureReal_def]
  unfold cubeLaw gridCell
  rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← pow_add, two_mul, one_div, inv_pow, ← one_div]

lemma midpoint_mem_subIco {m : ℕ} (j : Fin m) :
    OMA.S_mo_283979.midpoint j ∈ subIco m j := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  unfold OMA.S_mo_283979.midpoint subIco
  refine ⟨?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) hm0.le
  · exact div_lt_div_of_pos_right (by linarith) hm0

lemma gridMid_mem_gridCell (n m : ℕ) (j : (Fin n → Fin m) × (Fin n → Fin m)) :
    gridMid n m j ∈ gridCell n m j :=
  ⟨fun i _ => midpoint_mem_subIco (j.1 i), fun i _ => midpoint_mem_subIco (j.2 i)⟩

lemma abs_sub_midpoint_le {m : ℕ} {j : Fin m} {x : ℝ} (hx : x ∈ subIco m j) :
    |x - OMA.S_mo_283979.midpoint j| ≤ 1 / (2 * (m : ℝ)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  unfold OMA.S_mo_283979.midpoint subIco at *
  rw [abs_sub_le_iff]
  have h1 : (j.val : ℝ) / m - ((j.val : ℝ) + 1 / 2) / m = -(1 / (2 * (m : ℝ))) := by
    field_simp [hm0.ne']
    ring
  have h2 : ((j.val : ℝ) + 1) / m - ((j.val : ℝ) + 1 / 2) / m = 1 / (2 * (m : ℝ)) := by
    field_simp [hm0.ne']
    ring
  constructor
  · linarith [hx.2, h2]
  · linarith [hx.1, h1]

lemma midpointAverage_error_le (n m : ℕ) (hm : 0 < m) (s : Fin n → Fin 6) :
    |midpointAverage n m (largest s) - ∫ e, largest s e ∂cubeLaw n| ≤ (n : ℝ) / (2 * m) := by
  have : IsFiniteMeasure (cubeLaw n) := isFiniteMeasure_cubeLaw n
  have hint_cube : IntegrableOn (largest s) (IccCube n) (cubeLaw n) :=
    integrableOn_largest_IccCube s
  have hint_cell : ∀ j ∈ (Finset.univ : Finset ((Fin n → Fin m) × (Fin n → Fin m))),
      IntegrableOn (largest s) (gridCell n m j) (cubeLaw n) := fun j _ =>
    hint_cube.mono_set ((gridCell_subset_IcoCube n m j).trans (IcoCube_subset_IccCube n))
  have hint_eq : ∫ e, largest s e ∂cubeLaw n = ∫ e in IcoCube n, largest s e ∂cubeLaw n := by
    symm
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [compl_mem_ae_iff.mpr (cubeLaw_IcoCube_compl n)] with e he hnot
    exact False.elim (he hnot)
  have hint_sum : ∫ e in IcoCube n, largest s e ∂cubeLaw n =
      ∑ j : (Fin n → Fin m) × (Fin n → Fin m),
        ∫ e in gridCell n m j, largest s e ∂cubeLaw n := by
    rw [← biUnion_gridCell n m hm]
    exact MeasureTheory.integral_biUnion_finset Finset.univ
      (fun j _ => measurableSet_gridCell n m j)
      (gridCell_pairwise_disjoint n m) hint_cell
  have havg_sum : midpointAverage n m (largest s) =
      ∑ j : (Fin n → Fin m) × (Fin n → Fin m),
        ∫ _ in gridCell n m j, largest s (gridMid n m j) ∂cubeLaw n := by
    unfold midpointAverage
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [setIntegral_const, smul_eq_mul, cubeLaw_gridCell_real n m hm j]
    change largest s (gridMid n m j) / (m : ℝ) ^ (2 * n) =
      1 / (m : ℝ) ^ (2 * n) * largest s (gridMid n m j)
    ring
  rw [hint_eq, hint_sum, havg_sum, ← Finset.sum_sub_distrib]
  have hsub_int : ∀ j : (Fin n → Fin m) × (Fin n → Fin m),
      (∫ _ in gridCell n m j, largest s (gridMid n m j) ∂cubeLaw n) -
        (∫ e in gridCell n m j, largest s e ∂cubeLaw n) =
      ∫ e in gridCell n m j, (largest s (gridMid n m j) - largest s e) ∂cubeLaw n := by
    intro j
    rw [← integral_sub]
    · exact integrableOn_const (measure_ne_top _ _)
    · exact hint_cell j (Finset.mem_univ j)
  simp_rw [hsub_int]
  have hbound : ∀ j : (Fin n → Fin m) × (Fin n → Fin m),
      |∫ e in gridCell n m j, (largest s (gridMid n m j) - largest s e) ∂cubeLaw n| ≤
        ((n : ℝ) / (2 * m)) * (1 / (m : ℝ) ^ (2 * n)) := by
    intro j
    have hnorm : ∀ e ∈ gridCell n m j,
        ‖largest s (gridMid n m j) - largest s e‖ ≤ (n : ℝ) / (2 * m) := by
      intro e he
      rw [Real.norm_eq_abs]
      have hmid_mem : gridMid n m j ∈ IccCube n :=
        IcoCube_subset_IccCube n (gridCell_subset_IcoCube n m j (gridMid_mem_gridCell n m j))
      have he_mem : e ∈ IccCube n :=
        IcoCube_subset_IccCube n (gridCell_subset_IcoCube n m j he)
      have hlip := abs_largest_sub_le s hmid_mem he_mem
      have hcoords : ∑ i : Fin n,
          (|(gridMid n m j).1 i - e.1 i| + |(gridMid n m j).2 i - e.2 i|) / 2 ≤
          (n : ℝ) / (2 * m) := by
        calc ∑ i : Fin n, (|(gridMid n m j).1 i - e.1 i| + |(gridMid n m j).2 i - e.2 i|) / 2
            ≤ ∑ _i : Fin n, (1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ))) / 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have ha := abs_sub_midpoint_le (he.1 i (mem_univ i))
              have hb := abs_sub_midpoint_le (he.2 i (mem_univ i))
              rw [abs_sub_comm] at ha hb
              exact div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num)
          _ = (n : ℝ) / (2 * m) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              ring
      exact hlip.trans hcoords
    have hns := norm_setIntegral_le_of_norm_le_const (measure_lt_top (cubeLaw n) _) hnorm
    rw [Real.norm_eq_abs, cubeLaw_gridCell_real n m hm j] at hns
    exact hns
  calc |∑ j : (Fin n → Fin m) × (Fin n → Fin m),
        ∫ e in gridCell n m j, (largest s (gridMid n m j) - largest s e) ∂cubeLaw n|
      ≤ ∑ j : (Fin n → Fin m) × (Fin n → Fin m),
          |∫ e in gridCell n m j, (largest s (gridMid n m j) - largest s e) ∂cubeLaw n| :=
            Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : (Fin n → Fin m) × (Fin n → Fin m),
          ((n : ℝ) / (2 * m)) * (1 / (m : ℝ) ^ (2 * n)) :=
            Finset.sum_le_sum fun j _ => hbound j
    _ = (n : ℝ) / (2 * m) := by
          have hm_ne : (m : ℝ) ^ (2 * n) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
          have hpow : (m : ℝ) ^ n * (m : ℝ) ^ n = (m : ℝ) ^ (2 * n) := by
            rw [← pow_add, two_mul]
          rw [hpow]
          field_simp [hm_ne]

end Step4

section Step5

lemma gridLargest_error_le (n m : ℕ) (hm : 0 < m) :
    |gridLargest n m - expectedLargest n| ≤ (n : ℝ) / (2 * m) := by
  unfold gridLargest expectedLargest
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (6 : ℝ) ^ n),
    ← Finset.sum_sub_distrib]
  have hsum : |∑ s : Fin n → Fin 6, (midpointAverage n m (largest s) -
      ∫ e, largest s e ∂cubeLaw n)| ≤
      (6 : ℝ) ^ n * ((n : ℝ) / (2 * m)) := by
    calc |∑ s : Fin n → Fin 6, (midpointAverage n m (largest s) -
            ∫ e, largest s e ∂cubeLaw n)|
        ≤ ∑ s : Fin n → Fin 6, |midpointAverage n m (largest s) -
            ∫ e, largest s e ∂cubeLaw n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin n → Fin 6, (n : ℝ) / (2 * m) :=
            Finset.sum_le_sum fun s _ => midpointAverage_error_le n m hm s
      _ = (6 : ℝ) ^ n * ((n : ℝ) / (2 * m)) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hpow_ne : (6 : ℝ) ^ n ≠ 0 := by positivity
  calc |∑ s : Fin n → Fin 6, (midpointAverage n m (largest s) -
          ∫ e, largest s e ∂cubeLaw n)| / (6 : ℝ) ^ n
      ≤ ((6 : ℝ) ^ n * ((n : ℝ) / (2 * m))) / (6 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hsum (by positivity)
    _ = (n : ℝ) / (2 * m) := by field_simp [hpow_ne]

lemma tendsto_gridLargest (n : ℕ) :
    Tendsto (gridLargest n) atTop (𝓝 (expectedLargest n)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.floor ((n : ℝ) / (2 * ε)) + 1, fun m hm => ?_⟩
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos _) hm
  have hlt_m : (n : ℝ) / (2 * ε) < m := by
    have h1 : (n : ℝ) / (2 * ε) < (Nat.floor ((n : ℝ) / (2 * ε)) + 1 : ℕ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have h2 : ((Nat.floor ((n : ℝ) / (2 * ε)) + 1 : ℕ) : ℝ) ≤ m := by
      exact_mod_cast hm
    exact lt_of_lt_of_le h1 h2
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hbound : (n : ℝ) / (2 * m) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul : (n : ℝ) < m * (2 * ε) := (div_lt_iff₀ (by positivity)).mp hlt_m
    linarith
  rw [Real.dist_eq]
  exact (gridLargest_error_le n m hm0).trans_lt hbound

end Step5

end

end MO283979Proof

theorem OMA.solution : type_of% @OMA.S_mo_283979.main :=
  fun n => ⟨MO283979Proof.tendsto_gridLargest n, MO283979Proof.gridLargest_error_le n⟩
