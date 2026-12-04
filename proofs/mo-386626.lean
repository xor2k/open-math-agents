import OMAStatements.S_mo_386626
open OMA.S_mo_386626

open MeasureTheory Set
open scoped ENNReal

private lemma continuous_value_of {α : Type*} [TopologicalSpace α]
    {c : α → Fin 6 → ℝ} {z : α → ℝ × ℝ}
    (hc : ∀ j, Continuous fun a => c a j) (hz : Continuous z) :
    Continuous fun a => value (c a) (z a) := by
  unfold value
  fun_prop

private lemma continuous_value_point (c : Fin 6 → ℝ) :
    Continuous (value c) :=
  continuous_value_of (c := fun _ => c) (z := id) (fun _ => continuous_const) continuous_id

private lemma isOpen_value_bounds {α : Type*} [TopologicalSpace α]
    {f : α → Fin 2 → ℝ} (hf : ∀ i, Continuous fun a => f a i)
    (ε : ℝ) : IsOpen {a | ∀ i, |f a i| < ε} := by
  have he : {a | ∀ i, |f a i| < ε} = ⋂ i, {a | |f a i| < ε} := by
    ext a
    simp
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (hf i).abs continuous_const

private lemma samples_mono : Monotone samples := by
  intro k l hkl q hq
  have hkl' : (k : ℤ) ≤ (l : ℤ) := by exact_mod_cast hkl
  unfold samples at hq ⊢
  obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_Icc.mp hp
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
  exact Finset.mem_biUnion.mpr
    ⟨p, Finset.mem_Icc.mpr ⟨(neg_le_neg hkl').trans hp₁, hp₂.trans hkl'⟩,
      Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd₁, hd₂.trans hkl⟩, rfl⟩⟩

private lemma rat_mem_samples (q : ℚ) : ∃ k, q ∈ samples k := by
  let k := max q.num.natAbs q.den
  have hnum : |q.num| ≤ (k : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast le_max_left q.num.natAbs q.den
  refine ⟨k, Finset.mem_biUnion.mpr ⟨q.num, Finset.mem_Icc.mpr ?_, ?_⟩⟩
  · exact ⟨(neg_le_neg hnum).trans (neg_abs_le _), (le_abs_self _).trans hnum⟩
  · exact Finset.mem_image.mpr
      ⟨q.den, Finset.mem_Icc.mpr ⟨q.den_pos, le_max_right _ _⟩, (Rat.num_div_den q)⟩

private lemma isOpen_test (r n k : ℕ) : IsOpen (test r n k) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro c hc
  obtain ⟨x, hx, y, hy, hx', hy', hv⟩ := hc
  have ho : IsOpen {d : Coefficients | ∀ i, |value (d i) (x, y)| < tolerance n} :=
    isOpen_value_bounds
      (fun i => continuous_value_of (fun j => (continuous_apply j).comp (continuous_apply i))
        continuous_const) _
  exact Filter.mem_of_superset (ho.mem_nhds hv) fun d hd =>
    ⟨x, hx, y, hy, hx', hy', hd⟩

private lemma test_mono_samples (r n : ℕ) : Monotone (test r n) := by
  intro k l hkl c hc
  obtain ⟨x, hx, y, hy, hx', hy', hv⟩ := hc
  exact ⟨x, samples_mono hkl hx, y, samples_mono hkl hy, hx', hy', hv⟩

private lemma test_mono_radius {r s : ℕ} (hrs : r ≤ s) (n k : ℕ) :
    test r n k ⊆ test s n k := by
  have hrs' : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
  intro c hc
  obtain ⟨x, hx, y, hy, hx', hy', hv⟩ := hc
  exact ⟨x, hx, y, hy, hx'.trans_le hrs', hy'.trans_le hrs', hv⟩

private lemma test_antitone_tolerance (r k : ℕ) : Antitone (fun n => test r n k) := by
  intro n m hnm c hc
  obtain ⟨x, hx, y, hy, hx', hy', hv⟩ := hc
  have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have htol : tolerance m ≤ tolerance n :=
    one_div_le_one_div_of_le (by positivity) (add_le_add hnm' le_rfl)
  exact ⟨x, hx, y, hy, hx', hy', fun i => (hv i).trans_le htol⟩

private lemma root_in_tests {c : Coefficients} {z : ℝ × ℝ} {r : ℕ}
    (hx : |z.1| < (r : ℝ)) (hy : |z.2| < (r : ℝ))
    (hz : ∀ i, value (c i) z = 0) :
    ∀ n, ∃ k, c ∈ test r n k := by
  intro n
  let U : Set (ℝ × ℝ) :=
    {w | |w.1| < (r : ℝ)} ∩ {w | |w.2| < (r : ℝ)} ∩
      {w | ∀ i, |value (c i) w| < tolerance n}
  have hU₁ : IsOpen {w : ℝ × ℝ | |w.1| < (r : ℝ)} :=
    isOpen_lt continuous_fst.abs continuous_const
  have hU₂ : IsOpen {w : ℝ × ℝ | |w.2| < (r : ℝ)} :=
    isOpen_lt continuous_snd.abs continuous_const
  have hU₃ : IsOpen {w : ℝ × ℝ | ∀ i, |value (c i) w| < tolerance n} :=
    isOpen_value_bounds (fun i => continuous_value_point (c i)) _
  have ho : IsOpen U := (hU₁.inter hU₂).inter hU₃
  have ht : 0 < tolerance n := by
    unfold tolerance
    positivity
  have hzU : z ∈ U := ⟨⟨hx, hy⟩, fun i => by simpa [hz i] using ht⟩
  have hd : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  obtain ⟨⟨x, y⟩, hxy⟩ := (hd.prodMap hd).exists_mem_open ho ⟨z, hzU⟩
  obtain ⟨⟨hx', hy'⟩, hv⟩ := hxy
  obtain ⟨kx, hx⟩ := rat_mem_samples x
  obtain ⟨ky, hy⟩ := rat_mem_samples y
  exact ⟨max kx ky, x, samples_mono (le_max_left _ _) hx,
    y, samples_mono (le_max_right _ _) hy, hx', hy', hv⟩

private lemma tests_give_root {c : Coefficients} {r : ℕ}
    (hc : ∀ n, ∃ k, c ∈ test r n k) : ∃ z, ∀ i, value (c i) z = 0 := by
  let B : Set (ℝ × ℝ) := Icc (-(r : ℝ)) r ×ˢ Icc (-(r : ℝ)) r
  let f (z : ℝ × ℝ) := max |value (c 0) z| |value (c 1) z|
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hf : Continuous f :=
    (continuous_value_point (c 0)).abs.max (continuous_value_point (c 1)).abs
  have hmem (z : ℝ × ℝ) (hx : |z.1| ≤ (r : ℝ)) (hy : |z.2| ≤ (r : ℝ)) :
      z ∈ B := ⟨abs_le.mp hx, abs_le.mp hy⟩
  have hsmall (n : ℕ) : ∃ z ∈ B, f z < tolerance n := by
    obtain ⟨k, x, hx, y, hy, hx', hy', hv⟩ := hc n
    exact ⟨((x : ℝ), (y : ℝ)), hmem _ hx'.le hy'.le, max_lt (hv 0) (hv 1)⟩
  obtain ⟨z, hz, hmin⟩ := hB.exists_isMinOn
    (by obtain ⟨w, hw, _⟩ := hsmall 0; exact ⟨w, hw⟩) hf.continuousOn
  have hzle : f z ≤ 0 := by
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / f z)
    obtain ⟨w, hw, hwsmall⟩ := hsmall n
    have hlt : tolerance n < f z := by
      unfold tolerance
      apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      have hh := (div_lt_iff₀ hpos).mp hn
      nlinarith
    exact (not_lt_of_ge (hmin hw)) (hwsmall.trans hlt)
  refine ⟨z, fun i => abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))⟩
  fin_cases i
  · exact (le_max_left _ _).trans hzle
  · exact (le_max_right _ _).trans hzle

theorem OMA.solution : type_of% @OMA.S_mo_386626.main := by
  let μ : Measure Coefficients := volume.restrict cube
  change μ _ / volume cube = (⨆ r : ℕ, ⨅ n : ℕ, ⨆ k : ℕ, μ (test r n k)) / volume cube
  let A (r n : ℕ) := ⋃ k, test r n k
  let B (r : ℕ) := ⋂ n, A r n
  have hA (r n : ℕ) : MeasurableSet (A r n) :=
    (isOpen_iUnion fun k => isOpen_test r n k).measurableSet
  have hAnti (r : ℕ) : Antitone (A r) := by
    intro n m hnm c hc
    obtain ⟨k, hk⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨k, test_antitone_tolerance r k hnm hk⟩
  have hMono : Monotone B := by
    intro r s hrs c hc
    refine mem_iInter.mpr fun n => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hc n)
    exact mem_iUnion.mpr ⟨k, test_mono_radius hrs n k hk⟩
  have hset : {c : Coefficients | ∃ z : ℝ × ℝ, ∀ i, value (c i) z = 0} =
      ⋃ r, B r := by
    ext c
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨r, hr⟩ := exists_nat_gt (max |z.1| |z.2|)
      refine mem_iUnion.mpr ⟨r, mem_iInter.mpr fun n => ?_⟩
      exact mem_iUnion.mpr
        (root_in_tests ((le_max_left _ _).trans_lt hr) ((le_max_right _ _).trans_lt hr) hz n)
    · intro hc
      obtain ⟨r, hr⟩ := mem_iUnion.mp hc
      exact tests_give_root fun n => mem_iUnion.mp (mem_iInter.mp hr n)
  have : IsFiniteMeasure μ := ⟨by
    change (volume.restrict cube) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc : IsCompact cube).measure_lt_top⟩
  rw [hset, hMono.measure_iUnion]
  congr 1
  apply iSup_congr
  intro r
  change μ (⋂ n, A r n) = _
  rw [(hAnti r).measure_iInter (fun n => (hA r n).nullMeasurableSet)
    ⟨0, measure_ne_top μ _⟩]
  apply iInf_congr
  intro n
  exact (test_mono_samples r n).measure_iUnion
