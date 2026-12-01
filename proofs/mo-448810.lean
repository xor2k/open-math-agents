import OMAStatements.S_mo_448810

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology

namespace OMA.Proof_mo_448810

open OMA.S_mo_448810 Matrix

private lemma transvection_entry {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {R : Type*} [CommRing R] (r : R) :
    (SpecialLinearGroup.transvection hij r).val i j = r := by
  simp [SpecialLinearGroup.transvection_coe, Matrix.one_apply_ne hij]

private lemma haar_nullSingletonClass {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (μ : Measure (G d)) [μ.IsHaarMeasure] : NullSingletonClass μ := by
  let e : ℝ → G d := SpecialLinearGroup.transvection hij
  have he : Continuous e := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply continuous_matrix
    intro k l
    change Continuous (fun x : ℝ => ((1 : Matrix (Fin d) (Fin d) ℝ) + single i j x) k l)
    simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs
    · exact continuous_const.add continuous_id
    · exact continuous_const
  have he_inj : Function.Injective e := by
    intro a b hab
    simpa [e, transvection_entry] using congrArg (fun M : G d => M.val i j) hab
  let K := e '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image he
  have hKi : K.Infinite := (Icc_infinite zero_lt_one).image he_inj.injOn
  have hμ1 : μ {(1 : G d)} = 0 := by
    by_contra h
    exact hK.measure_lt_top.ne (hKi.meas_eq_top
      ⟨_, h, fun y _ => (μ.haar_singleton y).ge⟩)
  exact ⟨fun y => (μ.haar_singleton y).trans hμ1⟩

private lemma exists_infinite_lintegral {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [NullSingletonClass μ] {S : Set X} (hS : MeasurableSet S)
    (hpos : 0 < μ S) (hfinite : μ S < ∞) :
    ∃ f : X → ℝ≥0∞, Measurable f ∧ (∀ x, f x < ∞) ∧
      (∀ x ∉ S, f x = 0) ∧ (∫⁻ x in S, f x ∂μ) = ∞ := by
  classical
  let ν := μ.restrict S
  have hν : ν Set.univ = μ S := Measure.restrict_apply_univ S
  have hν_ne : ν ≠ 0 := by
    intro h
    exact hpos.ne' (by simpa [h] using hν.symm)
  obtain ⟨p, hp⟩ := Measure.nonempty_support hν_ne
  -- Punctured balls shrink to the empty set and each has positive measure.
  let U (n : ℕ) := Metric.ball p (1 / ((n : ℝ) + 1)) \ {p}
  have hU (n : ℕ) : MeasurableSet (U n) :=
    Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton p)
  have hU_pos (n : ℕ) : 0 < ν (U n) := by
    dsimp [U]
    rw [measure_sdiff_null (measure_singleton p : ν {p} = 0)]
    exact (Measure.mem_support_iff_forall p).mp hp _
      (Metric.ball_mem_nhds p (by positivity))
  have hU_fin (n : ℕ) : ν (U n) < ∞ :=
    (measure_mono (subset_univ (U n))).trans_lt (hν ▸ hfinite)
  let g (n : ℕ) : X → ℝ≥0∞ := (U n).indicator (fun _ => (ν (U n))⁻¹)
  have hg (n : ℕ) : Measurable (g n) := measurable_const.indicator (hU n)
  let f₀ (x : X) := ∑' n, g n x
  have hf₀ : Measurable f₀ := Measurable.tsum hg
  have hf₀_fin (x : X) : f₀ x < ∞ := by
    by_cases hxp : x = p
    · subst x
      simp [f₀, g, U]
    · have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hlim.eventually_lt_const (dist_pos.mpr hxp))
      have hzero (n : ℕ) (hn : n ∉ Finset.range N) : g n x = 0 := by
        apply indicator_of_notMem
        intro hx
        have := hN n (Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h)))
        exact (not_lt_of_ge this.le) (Metric.mem_ball.mp hx.1)
      change (∑' n, g n x) < ∞
      rw [tsum_eq_sum hzero, ENNReal.sum_lt_top]
      intro n _
      by_cases hx : x ∈ U n
      · simpa [g, hx] using (ENNReal.inv_lt_top.mpr (hU_pos n))
      · simp [g, hx]
  have hg_int (n : ℕ) : (∫⁻ x, g n x ∂ν) = 1 := by
    dsimp only [g]
    rw [lintegral_indicator_const (hU n)]
    exact ENNReal.inv_mul_cancel (hU_pos n).ne' (hU_fin n).ne
  refine ⟨S.indicator f₀, hf₀.indicator hS, ?_, fun x hx => indicator_of_notMem hx _, ?_⟩
  · intro x
    by_cases hx : x ∈ S <;> simp [hx, hf₀_fin]
  calc
    (∫⁻ x in S, S.indicator f₀ x ∂μ) = ∫⁻ x, f₀ x ∂ν :=
      setLIntegral_congr_fun hS fun x hx => indicator_of_mem hx f₀
    _ = ∑' n, (∫⁻ x, g n x ∂ν) := lintegral_tsum fun n => (hg n).aemeasurable
    _ = ∞ := by simpa only [hg_int] using
      ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)

private lemma exists_nontrivial_integer_shear {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∃ a : Γ d, a ≠ 1 := by
  let b := SpecialLinearGroup.transvection hij (1 : ℤ)
  let m := SpecialLinearGroup.map (n := Fin d) (Int.castRingHom ℝ)
  let a : Γ d := ⟨m b, ⟨b, rfl⟩⟩
  refine ⟨a, fun ha => ?_⟩
  have heq := congrArg (fun x : Γ d => (x : G d).val i j) ha
  change (Int.castRingHom ℝ) (b.val i j) = (1 : Matrix (Fin d) (Fin d) ℝ) i j at heq
  rw [transvection_entry hij (1 : ℤ), Matrix.one_apply_ne hij] at heq
  simp at heq

private lemma translate_fundamental {d : ℕ} {μ : Measure (G d)} {F : Set (G d)}
    (hF : fundamental d μ F) (a : Γ d) :
    fundamental d μ ((fun x => x * (a : G d)) '' F) := by
  obtain ⟨hFm, hcover, hdisj⟩ := hF
  refine ⟨(MeasurableEquiv.mulRight (a : G d)).measurableSet_image.mpr hFm, ?_, ?_⟩
  · filter_upwards [hcover] with x hx
    obtain ⟨b, hb⟩ := hx
    exact ⟨b * a, x * (b : G d), hb, mul_assoc x (b : G d) (a : G d)⟩
  · intro b c hbc
    simpa only [image_image, mul_assoc, Subgroup.coe_mul] using
      hdisj (show a * b ≠ a * c from fun h => hbc (mul_left_cancel h))

end OMA.Proof_mo_448810

open OMA.Proof_mo_448810 OMA.S_mo_448810 in
theorem OMA.solution : type_of% @OMA.S_mo_448810.main := by
  intro d hd μ hHaar hRight F hF hμF
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let : NullSingletonClass μ := haar_nullSingletonClass hij μ
  obtain ⟨a, ha⟩ := exists_nontrivial_integer_shear hij
  let F' := (fun x => x * (a : G d)) '' F
  have hF' : fundamental d μ F' := translate_fundamental hF a
  have hμF' : μ F' = 1 := by
    rw [show F' = (fun x => x * (a : G d)⁻¹) ⁻¹' F by
      exact (MeasurableEquiv.mulRight (a : G d)).toEquiv.image_eq_preimage_symm F]
    rw [measure_preimage_mul_right, hμF]
  have hdisj : AEDisjoint μ F' F := by
    simpa [F'] using hF.2.2 ha
  let S := F' \ F
  have hS : MeasurableSet S := hF'.1.diff hF.1
  have hμS : μ S = 1 := hdisj.measure_sdiff_left.trans hμF'
  let : MetricSpace (G d) := inferInstanceAs
    (MetricSpace {M : Fin d → Fin d → ℝ // Matrix.det (Matrix.of M) = 1})
  let : SecondCountableTopology (G d) := inferInstanceAs
    (SecondCountableTopology {M : Fin d → Fin d → ℝ // Matrix.det (Matrix.of M) = 1})
  obtain ⟨f, hfm, hffin, hfzero, hfint⟩ :=
    exists_infinite_lintegral μ hS (by simp [hμS]) (by simp [hμS])
  refine ⟨F', hF', hμF', f, hfm, hffin, ?_, ?_⟩
  · rw [setLIntegral_congr_fun (g := fun _ => 0) hF.1
      (fun x hx => hfzero x fun hs => hs.2 hx), lintegral_zero]
    simp
  · exact top_unique (hfint ▸ lintegral_mono_set (f := f) sdiff_subset)
