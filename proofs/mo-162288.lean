import OMAStatements.S_mo_162288

open OMA.S_mo_162288
open scoped InnerProductSpace

namespace OMA.ConeDecomposition

open Submodule Set Filter Topology

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d k : ℕ} (x : Fin k → Space d)

private lemma generator_mem (i : Fin k) : x i ∈ ConeGen x := by
  classical
  refine ⟨fun j ↦ if j = i then 1 else 0, fun j ↦ by dsimp; split <;> norm_num, ?_⟩
  simp [ite_smul]

private lemma span_cone : span ℝ (ConeGen x) = span ℝ (Set.range x) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨c, -, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ smul_mem _ _ (subset_span (Set.mem_range_self i))
  · exact span_le.mpr (by rintro _ ⟨i, rfl⟩; exact subset_span (generator_mem x i))

private lemma inner_sum_smul (h : Space d) (c : Fin k → ℝ) :
    ⟪h, (∑ i, c i • x i)⟫_ℝ = ∑ i, c i * ⟪h, x i⟫_ℝ := by
  simp [inner_sum, real_inner_smul_right]

private lemma dual_nonneg {h : Space d} (hh : ∀ i, 0 ≤ ⟪h, x i⟫_ℝ) :
    ∀ v ∈ ConeGen x, 0 ≤ ⟪h, v⟫_ℝ := by
  rintro _ ⟨c, hc, rfl⟩
  rw [inner_sum_smul]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hh i)

private def zeroGenerators (h : Space d) : Set (Space d) := {v | ∃ i, ⟪h, x i⟫_ℝ = 0 ∧ x i = v}

private lemma span_exposed {h : Space d} (hh : ∀ i, 0 ≤ ⟪h, x i⟫_ℝ) :
    span ℝ {v ∈ ConeGen x | ⟪h, v⟫_ℝ = 0} = span ℝ (zeroGenerators x h) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨c, hc, rfl⟩, hz⟩
    rw [inner_sum_smul] at hz
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (hc i) (hh i))).mp hz
    apply sum_mem
    intro i hi
    rcases mul_eq_zero.mp (hz' i hi) with hci | hxi
    · simp [hci]
    · exact smul_mem _ _ (subset_span ⟨i, hxi, rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact subset_span ⟨generator_mem x i, hi⟩

private lemma zero_mem_cone : (0 : Space d) ∈ ConeGen x :=
  ⟨0, fun _ ↦ le_rfl, by simp⟩

private lemma add_mem_cone {u v : Space d} (hu : u ∈ ConeGen x) (hv : v ∈ ConeGen x) :
    u + v ∈ ConeGen x := by
  obtain ⟨c, hc, rfl⟩ := hu
  obtain ⟨c', hc', rfl⟩ := hv
  exact ⟨fun i ↦ c i + c' i, fun i ↦ add_nonneg (hc i) (hc' i),
    by simp [add_smul, Finset.sum_add_distrib]⟩

private lemma smul_mem_cone {u : Space d} (hu : u ∈ ConeGen x) {a : ℝ} (ha : 0 ≤ a) :
    a • u ∈ ConeGen x := by
  obtain ⟨c, hc, rfl⟩ := hu
  exact ⟨fun i ↦ a * c i, fun i ↦ mul_nonneg ha (hc i), by simp [Finset.smul_sum, mul_smul]⟩

private lemma convex_cone : Convex ℝ (ConeGen x) :=
  fun _ hu _ hv _ _ ha hb _ ↦ add_mem_cone x (smul_mem_cone x hu ha) (smul_mem_cone x hv hb)

private lemma coeff_zero_of_inner_zero {h : Space d} {c : Fin k → ℝ}
    (hh : ∀ i, 0 ≤ ⟪h, x i⟫_ℝ) (hc : ∀ i, 0 ≤ c i)
    (hz : ⟪h, (∑ i, c i • x i)⟫_ℝ = 0) (i : Fin k) (hi : ⟪h, x i⟫_ℝ ≠ 0) : c i = 0 := by
  rw [inner_sum_smul] at hz
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
    mul_nonneg (hc j) (hh j))).mp hz i (Finset.mem_univ i))).resolve_right hi

private lemma nonzero_generator (he : AreExtremeRays x) (i : Fin k) : x i ≠ 0 := by
  intro hz
  exact he i ⟨0, fun _ ↦ le_rfl, rfl, by simpa using hz⟩

private def generatorSum : Space d := ∑ i, x i

private lemma generatorSum_mem : generatorSum x ∈ ConeGen x :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp [generatorSum]⟩

private lemma generatorSum_pos (hn : ∀ i j, 0 ≤ ⟪x i, x j⟫_ℝ)
    (he : AreExtremeRays x) (i : Fin k) : 0 < ⟪generatorSum x, x i⟫_ℝ := by
  rw [generatorSum, sum_inner]
  have hp : 0 < ⟪x i, x i⟫_ℝ := real_inner_self_pos.mpr (nonzero_generator x he i)
  exact hp.trans_le (Finset.single_le_sum (fun j _ ↦ hn j i) (Finset.mem_univ i))

private lemma closed_cone_of_nonneg {p : Space d}
    (hp : ∀ i, x i ≠ 0 → 0 < ⟪p, x i⟫_ℝ) :
    IsClosed (ConeGen x) := by
  classical
  apply isSeqClosed_iff_isClosed.mp
  intro v u hv hu
  choose c₀ hc₀ heq₀ using hv
  let c (n : ℕ) (i : Fin k) := if x i = 0 then 0 else c₀ n i
  have hc (n : ℕ) (i : Fin k) : 0 ≤ c n i := by
    dsimp [c]; split_ifs <;> simp [hc₀]
  have heq (n : ℕ) : v n = ∑ i, c n i • x i := by
    rw [heq₀ n]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x i = 0 <;> simp [c, hi]
  have hp₀ (i : Fin k) : 0 ≤ ⟪p, x i⟫_ℝ := by
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hp i hi).le
  let g : (Fin k → ℝ) → Space d := fun a ↦ ∑ i, a i • x i
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hlim : Filter.Tendsto (fun n ↦ ⟪p, v n⟫_ℝ) Filter.atTop (𝓝 ⟪p, u⟫_ℝ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hu
  have hb : ∃ M : ℝ, ∀ n, ⟪p, v n⟫_ℝ ≤ M := by
    exact (hlim.bddAbove_range).imp (fun _ hM n ↦ hM (Set.mem_range_self n))
  obtain ⟨M, hM⟩ := hb
  let b : Fin k → ℝ := fun i ↦ if x i = 0 then 0 else M / ⟪p, x i⟫_ℝ
  have hbox (n : ℕ) : c n ∈ Set.Icc (0 : Fin k → ℝ) b := by
    refine ⟨hc n, fun i ↦ ?_⟩
    by_cases hi : x i = 0
    · simp [c, b, hi]
    simp only [b, if_neg hi]
    apply (le_div_iff₀ (hp i hi)).2
    refine (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hc n j) (hp₀ j))
      (Finset.mem_univ i)).trans ?_
    rw [← inner_sum_smul x, ← heq n]
    exact hM n
  obtain ⟨a, ha, ψ, hψ, hψlim⟩ := isCompact_Icc.tendsto_subseq hbox
  have h₁ := hg.continuousAt.tendsto.comp hψlim
  have h₂ := hu.comp hψ.tendsto_atTop
  have he : g ∘ c ∘ ψ = v ∘ ψ := by funext n; exact (heq (ψ n)).symm
  rw [he] at h₁
  exact ⟨a, ha.1, tendsto_nhds_unique h₂ h₁⟩

private lemma span_inner_zero {S : Set (Space d)} {h : Space d}
    (hh : ∀ v ∈ S, ⟪h, v⟫_ℝ = 0) {v : Space d} (hv : v ∈ span ℝ S) :
    ⟪h, v⟫_ℝ = 0 := by
  induction hv using span_induction with
  | mem v hv => exact hh _ hv
  | zero => simp
  | add u v _ _ hu hv => simp [inner_add_right, hu, hv]
  | smul a v _ hv => simp [real_inner_smul_right, hv]

private def spaceSpan := span ℝ (Set.range x)

private lemma gen_span (i : Fin k) : x i ∈ spaceSpan x := subset_span (Set.mem_range_self i)

private lemma mem_spaceSpan {v : Space d} (hv : v ∈ ConeGen x) : v ∈ spaceSpan x := by
  rw [spaceSpan, ← span_cone]
  exact subset_span hv

private lemma exposing (hn : ∀ i j, 0 ≤ ⟪x i, x j⟫_ℝ) (he : AreExtremeRays x)
    (i : Fin k) : ∃ h ∈ spaceSpan x, ⟪h, x i⟫_ℝ = 0 ∧ ∀ j ≠ i, 0 < ⟪h, x j⟫_ℝ := by
  classical
  let y : Fin k → Space d := fun j ↦ if j = i then 0 else x j
  let K := ConeGen y
  have hK : IsClosed K := by
    apply closed_cone_of_nonneg y (p := generatorSum x)
    intro j hj
    by_cases hji : j = i
    · exact (hj (by simp [y, hji])).elim
    · simpa [y, hji] using generatorSum_pos x hn he j
  have hconv : Convex ℝ K := convex_cone y
  have hnmem : x i ∉ K := by
    rintro ⟨c, hc, hex⟩
    refine he i ⟨fun j ↦ if j = i then 0 else c j, fun j ↦ by dsimp; split_ifs <;> simp [hc],
      by simp, hex.trans ?_⟩
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [y, hj]
  obtain ⟨f, s, hs, hf⟩ := geometric_hahn_banach_closed_point hconv hK hnmem
  let n : Space d := -(InnerProductSpace.toDual ℝ (Space d)).symm f
  have hn_eq (v : Space d) : ⟪n, v⟫_ℝ = -f v := by
    simp [n]
  have hi : ⟪n, x i⟫_ℝ < 0 := by
    rw [hn_eq]
    have h0 : (0 : Space d) ∈ K := ⟨0, fun _ ↦ le_rfl, by simp⟩
    have hs0 := hs 0 h0
    simp at hs0
    linarith
  have hj (j : Fin k) (hj : j ≠ i) : 0 ≤ ⟪n, x j⟫_ℝ := by
    rw [hn_eq]
    have hxj : x j ∈ K := by simpa [y, hj] using generator_mem y j
    by_contra! hpos
    let t : ℝ := (|s| + 1) / f (x j)
    have hfpos : 0 < f (x j) := by linarith
    have ht : 0 ≤ t := div_nonneg (by positivity) hfpos.le
    have hl := hs _ (smul_mem_cone y hxj ht)
    rw [map_smul, smul_eq_mul, show t * f (x j) = |s| + 1 from
      div_mul_cancel₀ _ hfpos.ne'] at hl
    linarith [le_abs_self s]
  let p := generatorSum x
  let t := -⟪n, x i⟫_ℝ / ⟪p, x i⟫_ℝ
  have ht : 0 < t := div_pos (neg_pos.mpr hi) (generatorSum_pos x hn he i)
  let z := n + t • p
  let h := (spaceSpan x).starProjection z
  have hh (j : Fin k) : ⟪h, x j⟫_ℝ = ⟪n, x j⟫_ℝ + t * ⟪p, x j⟫_ℝ := by
    have h0 := Submodule.inner_left_of_mem_orthogonal (gen_span x j)
      ((spaceSpan x).sub_starProjection_mem_orthogonal z)
    rw [inner_sub_left] at h0
    change ⟪z, x j⟫_ℝ - ⟪h, x j⟫_ℝ = 0 at h0
    rw [show z = n + t • p from rfl, inner_add_left, real_inner_smul_left] at h0
    linarith
  refine ⟨h, (spaceSpan x).starProjection_apply_mem z, ?_, ?_⟩
  · rw [hh]
    dsimp [t]
    rw [div_mul_cancel₀ _ (show ⟪p, x i⟫_ℝ ≠ 0 from (generatorSum_pos x hn he i).ne')]
    ring
  · intro j hji
    rw [hh]
    exact add_pos_of_nonneg_of_pos (hj j hji) (mul_pos ht (generatorSum_pos x hn he j))

/-- A proper exposed face is contained in a facet. -/
private lemma extend_face {h : Space d} (hh : ∀ i, 0 ≤ ⟪h, x i⟫_ℝ)
    (hp : ∃ i, 0 < ⟪h, x i⟫_ℝ) :
    ∃ F, IsFacet x F ∧ ∀ i, ⟪h, x i⟫_ℝ = 0 → x i ∈ F := by
  classical
  let V := spaceSpan x
  let admissible (z : Space d) : Prop :=
    z ∈ V ∧ z ≠ 0 ∧ (∀ i, 0 ≤ ⟪z, x i⟫_ℝ) ∧
      (∀ i, ⟪h, x i⟫_ℝ = 0 → ⟪z, x i⟫_ℝ = 0)
  let W (z : Space d) := span ℝ (zeroGenerators x z)
  have hWV (z : Space d) : W z ≤ V := by
    apply span_le.mpr
    rintro _ ⟨i, -, rfl⟩
    exact gen_span x i
  let z₀ := V.starProjection h
  have hz₀ (i : Fin k) : ⟪z₀, x i⟫_ℝ = ⟪h, x i⟫_ℝ := by
    have hz := Submodule.inner_left_of_mem_orthogonal (gen_span x i)
      (V.sub_starProjection_mem_orthogonal h)
    exact (sub_eq_zero.mp (by simpa only [inner_sub_left] using hz)).symm
  have h₀ : admissible z₀ := by
    refine ⟨V.starProjection_apply_mem h, ?_, fun i ↦ (hz₀ i).symm ▸ hh i,
      fun i hi ↦ (hz₀ i).trans hi⟩
    obtain ⟨i, hi⟩ := hp
    intro hz
    have hz_i := hz₀ i
    rw [hz, inner_zero_left] at hz_i
    exact hi.ne' hz_i.symm
  let ranks := (Finset.range (Module.finrank ℝ V + 1)).filter
    (fun n ↦ ∃ z, admissible z ∧ Module.finrank ℝ (W z) = n)
  have hmem (z : Space d) (hz : admissible z) : Module.finrank ℝ (W z) ∈ ranks := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Submodule.finrank_mono (hWV z))), z, hz, rfl⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image ranks id ⟨_, hmem z₀ h₀⟩
  obtain ⟨z, ⟨hzV, hzne, hzn, hzh⟩, hznrank⟩ := (Finset.mem_filter.mp hn).2
  have hzW : z ∈ (W z)ᗮ := by
    rw [Submodule.mem_orthogonal']
    exact fun v hv ↦ span_inner_zero (S := zeroGenerators x z) (by rintro _ ⟨i, hi, rfl⟩; exact hi) hv
  have hlt : Module.finrank ℝ (W z) < Module.finrank ℝ V := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (hWV z) ?_
    intro heq
    have hz' : z ∈ W z := heq ▸ hzV
    exact hzne (inner_self_eq_zero.mp (Submodule.inner_left_of_mem_orthogonal hz' hzW))
  have hrank : Module.finrank ℝ (W z) + 1 = Module.finrank ℝ V := by
    by_contra! hne
    have hsp : (W z ⊔ ℝ ∙ z) ≤ V := sup_le (hWV z) ((span_singleton_le_iff_mem z V).mpr hzV)
    have hr : Module.finrank ℝ ↥(W z ⊔ ℝ ∙ z) < Module.finrank ℝ V := by
      have hr' := Submodule.finrank_sup_add_finrank_inf_eq (W z) (ℝ ∙ z)
      rw [finrank_span_singleton hzne] at hr'
      omega
    have hr' := Submodule.finrank_add_inf_finrank_orthogonal hsp
    have hpos : 0 < Module.finrank ℝ ↥((W z ⊔ ℝ ∙ z)ᗮ ⊓ V) := by omega
    obtain ⟨w, hw, hwne⟩ : ∃ w ∈ (W z ⊔ ℝ ∙ z)ᗮ ⊓ V, w ≠ 0 := by
      by_contra! hz'
      have heq : (W z ⊔ ℝ ∙ z)ᗮ ⊓ V = ⊥ := by
        ext u
        simp only [Submodule.mem_bot]
        exact ⟨hz' u, fun hu ↦ hu.symm ▸ zero_mem _⟩
      have hr₀ : Module.finrank ℝ ↥((W z ⊔ ℝ ∙ z)ᗮ ⊓ V) = 0 := by
        rw [heq, finrank_bot]
      omega
    have hwgen : ∃ i, ⟪w, x i⟫_ℝ ≠ 0 := by
      by_contra! hzero
      have hself := span_inner_zero (S := Set.range x) (by rintro _ ⟨i, rfl⟩; exact hzero i) hw.2
      exact hwne (inner_self_eq_zero.mp hself)
    obtain ⟨u, huV, huW, huz, i, hi⟩ : ∃ u ∈ V, u ∈ (W z)ᗮ ∧
        ⟪u, z⟫_ℝ = 0 ∧ ∃ i, ⟪u, x i⟫_ℝ < 0 := by
      have hwW : w ∈ (W z)ᗮ := (Submodule.orthogonal_le le_sup_left) hw.1
      have hwz := ((W z ⊔ ℝ ∙ z).mem_orthogonal' w).mp hw.1 z
        ((show ℝ ∙ z ≤ W z ⊔ ℝ ∙ z from le_sup_right) (mem_span_singleton_self z))
      obtain ⟨i, hi⟩ := hwgen
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · exact ⟨w, hw.2, hwW, hwz, i, hneg⟩
      · exact ⟨-w, V.neg_mem hw.2, (W z)ᗮ.neg_mem hwW, by simp [hwz], i,
          by simpa using neg_neg_of_pos hpos⟩
    let s := Finset.univ.filter (fun i ↦ ⟪u, x i⟫_ℝ < 0)
    let f (i : Fin k) := ⟪z, x i⟫_ℝ / (-⟪u, x i⟫_ℝ)
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image s f ⟨i, by simp [s, hi]⟩
    have hjneg : ⟪u, x j⟫_ℝ < 0 := (Finset.mem_filter.mp hj).2
    let z' := z + f j • u
    have hu0 (i : Fin k) (hi : ⟪z, x i⟫_ℝ = 0) : ⟪u, x i⟫_ℝ = 0 :=
      ((W z).mem_orthogonal' u).mp huW _ (subset_span ⟨i, hi, rfl⟩)
    have hf : 0 ≤ f j := div_nonneg (hzn j) (neg_pos.mpr hjneg).le
    have he (i : Fin k) : ⟪z', x i⟫_ℝ = ⟪z, x i⟫_ℝ + f j * ⟪u, x i⟫_ℝ := by
      simp [z', inner_add_left, real_inner_smul_left]
    have hz'n (i : Fin k) : 0 ≤ ⟪z', x i⟫_ℝ := by
      rw [he]
      by_cases hi : ⟪u, x i⟫_ℝ < 0
      · have h := (le_div_iff₀ (neg_pos.mpr hi)).mp (hjmin i (by simp [s, hi]))
        linarith
      · exact add_nonneg (hzn i) (mul_nonneg hf (le_of_not_gt hi))
    have hz'z : ⟪z', z⟫_ℝ = ⟪z, z⟫_ℝ := by
      simp [z', inner_add_left, real_inner_smul_left, huz]
    have hz' : admissible z' := by
      refine ⟨V.add_mem hzV (V.smul_mem _ huV), ?_, hz'n, ?_⟩
      · intro hz'0
        rw [hz'0, inner_zero_left] at hz'z
        exact hzne (inner_self_eq_zero.mp hz'z.symm)
      · intro i hi
        simp [he, hzh i hi, hu0 i (hzh i hi)]
    have hnew : ⟪z', x j⟫_ℝ = 0 := by
      rw [he]
      dsimp [f]
      field_simp [hjneg.ne]
      ring
    have hWlt : W z < W z' := by
      refine lt_of_le_of_ne (span_mono ?_) ?_
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨i, by simp [he, hi, hu0 i hi], rfl⟩
      · intro hEq
        have hm : x j ∈ W z' := subset_span ⟨j, hnew, rfl⟩
        exact hjneg.ne (((W z).mem_orthogonal' u).mp huW _ (hEq.symm ▸ hm))
    have hincr := Submodule.finrank_lt_finrank_of_lt hWlt
    have hle := hmax _ (hmem z' hz')
    dsimp at hle
    omega
  refine ⟨{v ∈ ConeGen x | ⟪z, v⟫_ℝ = 0}, ⟨z, dual_nonneg x hzn, rfl, ?_⟩,
    fun i hi ↦ ⟨generator_mem x i, hzh i hi⟩⟩
  rw [span_exposed x hzn, span_cone]
  exact hrank

private structure ConeProjection (u : Space d) where
  point : Space d
  coeff : Fin k → ℝ
  coeff_nonneg : ∀ i, 0 ≤ coeff i
  point_eq : point = ∑ i, coeff i • x i
  normal_nonneg : ∀ i, 0 ≤ ⟪point - u, x i⟫_ℝ
  normal_zero : ⟪point - u, point⟫_ℝ = 0

private lemma ConeProjection.mem {u : Space d} (P : ConeProjection x u) : P.point ∈ ConeGen x :=
  ⟨P.coeff, P.coeff_nonneg, P.point_eq⟩

private lemma exists_projection (hc : IsClosed (ConeGen x)) (u : Space d) :
    Nonempty (ConeProjection x u) := by
  obtain ⟨v, hv, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨0, zero_mem_cone x⟩ hc.isComplete (convex_cone x) u
  have hh := (norm_eq_iInf_iff_real_inner_le_zero (convex_cone x) hv).mp hvmin
  have h₀ := hh 0 (zero_mem_cone x)
  have h₂ := hh (v + v) (add_mem_cone x hv hv)
  rw [zero_sub, inner_neg_right] at h₀
  rw [add_sub_cancel_right] at h₂
  have he : ⟪v - u, v⟫_ℝ = 0 := by rw [inner_sub_left] at *; linarith
  have hn (i : Fin k) := hh (x i) (generator_mem x i)
  obtain ⟨c, hc, hvc⟩ := hv
  refine ⟨⟨v, c, hc, hvc, fun i ↦ ?_, he⟩⟩
  have hi := hn i
  simp only [inner_sub_right, inner_sub_left] at he hi ⊢
  linarith

private lemma norm_le_of_inner {a b : Space d} (h : ⟪a, a⟫_ℝ ≤ ⟪b, a⟫_ℝ) :
    ‖a‖ ≤ ‖b‖ := by
  by_contra! hlt
  have hpos : 0 < ‖a‖ := (norm_nonneg b).trans_lt hlt
  have hlt' := mul_lt_mul_of_pos_right hlt hpos
  have hle := real_inner_le_norm b a
  rw [real_inner_self_eq_norm_mul_norm] at h
  linarith

private lemma projection_le {u v : Space d} (P : ConeProjection x u)
    (Q : ConeProjection x v) : ‖P.point - Q.point‖ ≤ ‖u - v‖ := by
  apply norm_le_of_inner
  have hPQ := dual_nonneg x P.normal_nonneg _ Q.mem
  have hQP := dual_nonneg x Q.normal_nonneg _ P.mem
  simp only [inner_sub_left, inner_sub_right] at hPQ hQP ⊢
  have hp := P.normal_zero
  have hq := Q.normal_zero
  simp only [inner_sub_left] at hp hq
  linarith

private lemma projection_eq_point {u v : Space d} (P : ConeProjection x u)
    (hv : v ∈ ConeGen x) (hn : ∀ i, 0 ≤ ⟪v - u, x i⟫_ℝ)
    (hz : ⟪v - u, v⟫_ℝ = 0) : P.point = v := by
  obtain ⟨c, hc, he⟩ := hv
  have hle := projection_le x P (⟨v, c, hc, he, hn, hz⟩ : ConeProjection x u)
  simp only [sub_self, norm_zero, norm_le_zero_iff] at hle
  exact sub_eq_zero.mp hle

private lemma projection_continuous (P : ∀ u, ConeProjection x u) :
    Continuous (fun u ↦ (P u).point) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa [dist_eq_norm] using projection_le x (P u) (P v)

private noncomputable def part (A : Set (Fin k)) (c : Fin k → ℝ) : Space d :=
  open Classical in ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ A), c i • x i

private lemma part_add (A : Set (Fin k)) (c : Fin k → ℝ) :
    part x A c + part x Aᶜ c = ∑ i, c i • x i := by
  classical
  simpa only [part, Set.mem_compl_iff] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ A) (fun i ↦ c i • x i))

private lemma part_mem (A : Set (Fin k)) {c : Fin k → ℝ} (hc : ∀ i, 0 ≤ c i) :
    part x A c ∈ ConeGen x := by
  classical
  refine ⟨fun i ↦ if i ∈ A then c i else 0, fun i ↦ by dsimp; split_ifs <;> simp [hc], ?_⟩
  simp [part, Finset.sum_filter, ite_smul]

private lemma part_normal_zero {u : Space d} (P : ConeProjection x u) (A : Set (Fin k)) :
    ⟪P.point - u, part x A P.coeff⟫_ℝ = 0 := by
  classical
  simp only [part, inner_sum, real_inner_smul_right]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : ⟪P.point - u, x i⟫_ℝ = 0
  · simp [hi]
  · rw [coeff_zero_of_inner_zero x P.normal_nonneg P.coeff_nonneg
      (P.point_eq ▸ P.normal_zero) i hi, zero_mul]

private lemma inner_parts_zero (A : Set (Fin k)) {c c' : Fin k → ℝ}
    (h : ∀ i ∈ A, ∀ j ∉ A, c i ≠ 0 → c' j ≠ 0 → ⟪x i, x j⟫_ℝ = 0) :
    ⟪part x A c, part x Aᶜ c'⟫_ℝ = 0 := by
  classical
  simp only [part, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hci : c i = 0
  · simp [hci]
  by_cases hcj : c' j = 0
  · simp [hcj]
  have hj' : j ∈ Aᶜ := by
    simp only [Finset.mem_filter] at hj
    exact hj.2
  rw [h i (Finset.mem_filter.mp hi).2 j hj' hci hcj]
  ring

private abbrev FaceOrthogonal (A : Set (Fin k)) :=
  ∀ z : Space d, (∀ i, 0 ≤ ⟪z, x i⟫_ℝ) → (∃ i, 0 < ⟪z, x i⟫_ℝ) →
    ∀ i ∈ A, ∀ j ∉ A, ⟪z, x i⟫_ℝ = 0 → ⟪z, x j⟫_ℝ = 0 → ⟪x i, x j⟫_ℝ = 0

private lemma near_support (P : ∀ u, ConeProjection x u) (u : Space d) :
    ∀ᶠ v in 𝓝 u, ∀ i, (P v).coeff i ≠ 0 → ⟪(P u).point - u, x i⟫_ℝ = 0 := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases hi : ⟪(P u).point - u, x i⟫_ℝ = 0
  · exact Filter.Eventually.of_forall (fun _ _ ↦ hi)
  · have hcont : Continuous (fun v ↦ ⟪(P v).point - v, x i⟫_ℝ) :=
      ((projection_continuous x P).sub continuous_id).inner continuous_const
    filter_upwards [hcont.continuousAt.eventually_ne hi] with v hv hc
    exact (hc (coeff_zero_of_inner_zero x (P v).normal_nonneg (P v).coeff_nonneg
      ((P v).point_eq ▸ (P v).normal_zero) i hv)).elim

/-- The projection of a nearby point uses only generators on the original supporting face. -/
private lemma locally_part_monotone (A : Set (Fin k)) (horth : FaceOrthogonal x A)
    (P : ∀ u, ConeProjection x u) (u : Space d)
    (hu : ∃ i, 0 < ⟪(P u).point - u, x i⟫_ℝ) :
    ∀ᶠ v in 𝓝 u, ⟪part x A (P v).coeff - part x A (P u).coeff,
        part x A (P v).coeff - part x A (P u).coeff⟫_ℝ ≤
      ⟪v - u, part x A (P v).coeff - part x A (P u).coeff⟫_ℝ := by
  have hs₀ (i : Fin k) (hi : (P u).coeff i ≠ 0) : ⟪(P u).point - u, x i⟫_ℝ = 0 := by
    by_contra h
    exact hi (coeff_zero_of_inner_zero x (P u).normal_nonneg (P u).coeff_nonneg
      ((P u).point_eq ▸ (P u).normal_zero) i h)
  filter_upwards [near_support x P u] with v hs₁
  let a := part x A (P v).coeff
  let b := part x Aᶜ (P v).coeff
  let a' := part x A (P u).coeff
  let b' := part x Aᶜ (P u).coeff
  change ⟪a - a', a - a'⟫_ℝ ≤ ⟪v - u, a - a'⟫_ℝ
  have hv : (P v).point = a + b := (P v).point_eq.trans (part_add x A _).symm
  have hu' : (P u).point = a' + b' := (P u).point_eq.trans (part_add x A _).symm
  have h (c e : Fin k → ℝ)
      (hc : ∀ i, c i ≠ 0 → ⟪(P u).point - u, x i⟫_ℝ = 0)
      (he : ∀ i, e i ≠ 0 → ⟪(P u).point - u, x i⟫_ℝ = 0) :
      ⟪part x A c, part x Aᶜ e⟫_ℝ = 0 :=
    inner_parts_zero x A (fun i hi j hj hci hej ↦
      horth _ (P u).normal_nonneg hu i hi j hj (hc i hci) (he j hej))
  have hz : ⟪b - b', a - a'⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_left, inner_sub_right, inner_sub_right]
    change (⟪a, b⟫_ℝ - ⟪a, b'⟫_ℝ) - (⟪a', b⟫_ℝ - ⟪a', b'⟫_ℝ) = 0
    rw [h _ _ hs₁ hs₁, h _ _ hs₁ hs₀, h _ _ hs₀ hs₁, h _ _ hs₀ hs₀]
    ring
  have hv₀ : ⟪(P v).point - v, a⟫_ℝ = 0 := part_normal_zero x (P v) A
  have hu₀ : ⟪(P u).point - u, a'⟫_ℝ = 0 := part_normal_zero x (P u) A
  have hv₁ : 0 ≤ ⟪(P v).point - v, a'⟫_ℝ :=
    dual_nonneg x (P v).normal_nonneg _ (part_mem x A (P u).coeff_nonneg)
  have hu₁ : 0 ≤ ⟪(P u).point - u, a⟫_ℝ :=
    dual_nonneg x (P u).normal_nonneg _ (part_mem x A (P v).coeff_nonneg)
  have hdiff : (P v).point - (P u).point = (a - a') + (b - b') := by rw [hv, hu']; abel
  have hle : ⟪(P v).point - (P u).point, a - a'⟫_ℝ ≤ ⟪v - u, a - a'⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right] at hv₀ hu₀ hv₁ hu₁ ⊢
    linarith
  simpa [hdiff, inner_add_left, hz] using hle

private lemma part_continuousAt (A : Set (Fin k)) (horth : FaceOrthogonal x A)
    (P : ∀ u, ConeProjection x u) (u : Space d)
    (hu : ∃ i, 0 < ⟪(P u).point - u, x i⟫_ℝ) :
    ContinuousAt (fun v ↦ part x A (P v).coeff) u := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  filter_upwards [locally_part_monotone x A horth P u hu, Metric.ball_mem_nhds u hε] with v hv he
  rw [Metric.mem_ball, dist_eq_norm] at he
  rw [dist_eq_norm]
  exact (norm_le_of_inner hv).trans_lt he

private lemma part_at_ray (A : Set (Fin k)) {u n : Space d} (P : ConeProjection x u)
    (i : Fin k) {t : ℝ} (ht : 0 < t) (hn : ⟪n, x i⟫_ℝ = 0)
    (hn' : ∀ j ≠ i, 0 < ⟪n, x j⟫_ℝ) (hu : u = t • x i - n) :
    P.point = t • x i ∧ (i ∈ A → part x A P.coeff = t • x i) ∧
      (i ∉ A → part x A P.coeff = 0) := by
  classical
  have hn₀ (j : Fin k) : 0 ≤ ⟪n, x j⟫_ℝ := by
    by_cases hji : j = i
    · simp [hji, hn]
    · exact (hn' j hji).le
  have hnormal : t • x i - u = n := by rw [hu]; abel
  have hp : P.point = t • x i := projection_eq_point x P
    (smul_mem_cone x (generator_mem x i) ht.le) (by rw [hnormal]; exact hn₀)
    (by rw [hnormal, real_inner_smul_right, hn, mul_zero])
  have hpn : P.point - u = n := hp ▸ hnormal
  have hc (j : Fin k) (hj : j ≠ i) : P.coeff j = 0 := by
    apply coeff_zero_of_inner_zero x hn₀ P.coeff_nonneg _ j (hn' j hj).ne'
    rw [← P.point_eq, hp, real_inner_smul_right, hn, mul_zero]
  have hsum : P.coeff i • x i = t • x i := by
    rw [← hp, P.point_eq]
    symm
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [hc j hj]
    · simp
  refine ⟨hp, fun hi ↦ ?_, fun hi ↦ ?_⟩
  · rw [← hsum]
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [hc j hj]
    · simp [hi]
  · apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := fun h ↦ hi (h ▸ (Finset.mem_filter.mp hj).2)
    simp [hc j hji]

private lemma positive_pairing_of_mem_cone {p v : Space d}
    (hp : ∀ i, 0 < ⟪p, x i⟫_ℝ) (hv : v ∈ ConeGen x) (hv₀ : v ≠ 0) :
    0 < ⟪p, v⟫_ℝ := by
  have hge := dual_nonneg x (fun i ↦ (hp i).le) v hv
  by_contra! hle
  have hz := le_antisymm hle hge
  obtain ⟨c, hc, he⟩ := hv
  have hc₀ (i : Fin k) : c i = 0 := coeff_zero_of_inner_zero x
    (fun i ↦ (hp i).le) hc (he ▸ hz) i (hp i).ne'
  exact hv₀ (by simpa [hc₀] using he)

private lemma proper_projection {u h : Space d} (P : ConeProjection x u)
    (hu : u ∈ spaceSpan x) (hu₀ : u ≠ 0) (hhu : ⟪h, u⟫_ℝ = 0)
    (hh : ∀ i, 0 < ⟪h, x i⟫_ℝ) : ∃ i, 0 < ⟪P.point - u, x i⟫_ℝ := by
  by_contra! hnp
  have hres : P.point - u ∈ spaceSpan x := (spaceSpan x).sub_mem (mem_spaceSpan x P.mem) hu
  have hself := span_inner_zero (S := Set.range x)
    (by rintro _ ⟨i, rfl⟩; exact le_antisymm (hnp i) (P.normal_nonneg i)) hres
  have he : P.point = u := sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  exact (positive_pairing_of_mem_cone x hh (he ▸ P.mem) hu₀).ne' hhu

/-- A color component of the projection is monotone along a segment outside the cone. -/
private lemma part_segment (A : Set (Fin k)) (horth : FaceOrthogonal x A)
    (P : ∀ u, ConeProjection x u) (u v : Space d)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i,
      0 < ⟪(P (u + t • (v - u))).point - (u + t • (v - u)), x i⟫_ℝ) :
    ⟪v - u, part x A (P u).coeff⟫_ℝ ≤ ⟪v - u, part x A (P v).coeff⟫_ℝ := by
  let q (t : ℝ) := u + t • (v - u)
  let a (t : ℝ) := part x A (P (q t)).coeff
  let g (t : ℝ) := ⟪v - u, a t⟫_ℝ
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hg : ContinuousOn g (Icc 0 1) := by
    intro t ht
    have ha : ContinuousAt a t := (part_continuousAt x A horth P (q t) (hseg t ht)).comp
      hq.continuousAt
    exact (continuousAt_const.inner ha).continuousWithinAt
  let S := {t | g 0 ≤ g t}
  have hclosed : IsClosed (S ∩ Icc 0 1) := by
    change IsClosed ((g ⁻¹' Ici (g 0)) ∩ Icc 0 1)
    rw [Set.inter_comm]
    exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hstep (t : ℝ) (ht : t ∈ S ∩ Ico 0 1) : S ∈ 𝓝[>] t := by
    have he := (hq.continuousAt.eventually
      (locally_part_monotone x A horth P (q t) (hseg t ⟨ht.2.1, ht.2.2.le⟩)))
    filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with r hr htr
    have hrt : t < r := htr
    have hd : q r - q t = (r - t) • (v - u) := by dsimp [q]; rw [sub_smul]; abel
    change ⟪a r - a t, a r - a t⟫_ℝ ≤ ⟪q r - q t, a r - a t⟫_ℝ at hr
    have hp : 0 ≤ (r - t) * (g r - g t) := by
      have hh : 0 ≤ ⟪q r - q t, a r - a t⟫_ℝ := real_inner_self_nonneg.trans hr
      rw [hd, real_inner_smul_left, inner_sub_right] at hh
      exact hh
    exact ht.1.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right hp (sub_pos.mpr hrt)))
  have hS0 : (0 : ℝ) ∈ S := by
    change g 0 ≤ g 0
    exact le_rfl
  have hle : g 0 ≤ g 1 := (hclosed.Icc_subset_of_forall_mem_nhdsWithin hS0 hstep) (by simp)
  have hq₀ : q 0 = u := by
    change u + (0 : ℝ) • (v - u) = u
    rw [zero_smul, add_zero]
  have hq₁ : q 1 = v := by
    change u + (1 : ℝ) • (v - u) = v
    rw [one_smul]
    abel
  let component (y : Space d) := part x A (P y).coeff
  change ⟪v - u, component (q 0)⟫_ℝ ≤ ⟪v - u, component (q 1)⟫_ℝ at hle
  rw [hq₀, hq₁] at hle
  exact hle

private lemma inner_generatorSum_pos {n : Space d} (hn : ∀ j, 0 ≤ ⟪n, x j⟫_ℝ)
    (hpos : ∃ j, 0 < ⟪n, x j⟫_ℝ) : 0 < ⟪generatorSum x, n⟫_ℝ := by
  rw [real_inner_comm, generatorSum, inner_sum]
  obtain ⟨i, hi⟩ := hpos
  exact hi.trans_le (Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i))

private lemma normal_nonneg_of_exposing {n : Space d} {i : Fin k} (hi : ⟪n, x i⟫_ℝ = 0)
    (hn : ∀ j ≠ i, 0 < ⟪n, x j⟫_ℝ) (j : Fin k) : 0 ≤ ⟪n, x j⟫_ℝ := by
  by_cases h : j = i
  · simp [h, hi]
  · exact (hn _ h).le

/-- An extreme ray with a positive pairing across colors pairs positively with every generator. -/
private lemma positive_of_cross (A : Set (Fin k)) (horth : FaceOrthogonal x A)
    (P : ∀ u, ConeProjection x u) (hn : ∀ i j, 0 ≤ ⟪x i, x j⟫_ℝ) (he : AreExtremeRays x)
    (i : Fin k) (hi : i ∈ A) (j : Fin k) (hj : j ∉ A) (hij : 0 < ⟪x i, x j⟫_ℝ) :
    ∀ l, 0 < ⟪x j, x l⟫_ℝ := by
  intro l
  by_contra! hlj
  have hlj₀ := le_antisymm hlj (hn j l)
  have hlj₁ : ⟪x l, x j⟫_ℝ = 0 := by simpa only [real_inner_comm] using hlj₀
  have hli : l ≠ j := by
    intro h
    rw [h] at hlj₀
    exact nonzero_generator x he j (inner_self_eq_zero.mp hlj₀)
  have hji : j ≠ i := fun h ↦ hj (h.symm ▸ hi)
  obtain ⟨na, hnaV, hna, hna'⟩ := exposing x hn he i
  obtain ⟨nb, hnbV, hnb, hnb'⟩ := exposing x hn he j
  let p := generatorSum x
  have hp (m : Fin k) : 0 < ⟪p, x m⟫_ℝ := generatorSum_pos x hn he m
  let w (t : ℝ) := x j - t • nb
  have hwcont : Continuous w := by dsimp [w]; fun_prop
  have hwp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ⟪p, w t⟫_ℝ :=
    Filter.Tendsto.eventually_const_lt (by simpa [w] using hp j)
      ((continuous_const.inner hwcont).continuousAt (x := 0).tendsto)
  have hwa : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ⟪x i, w t⟫_ℝ :=
    Filter.Tendsto.eventually_const_lt (by simpa [w] using hij)
      ((continuous_const.inner hwcont).continuousAt (x := 0).tendsto)
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪p, w t⟫_ℝ ∧ 0 < ⟪x i, w t⟫_ℝ :=
    (hwp.and hwa).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨hpt, hat⟩, ht⟩ := (hb.and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hlt : ⟪x l, w t⟫_ℝ < 0 := by
    dsimp only [w]
    rw [inner_sub_right, hlj₁, real_inner_smul_right, zero_sub, neg_lt_zero]
    exact mul_pos ht (by rw [real_inner_comm]; exact hnb' l hli)
  let h := ⟪p, w t⟫_ℝ • x l + (-⟪x l, w t⟫_ℝ) • p
  have hht : ⟪h, w t⟫_ℝ = 0 := by
    simp only [h, inner_add_left, real_inner_smul_left]
    ring
  have hh (m : Fin k) : 0 < ⟪h, x m⟫_ℝ := by
    simp only [h, inner_add_left, real_inner_smul_left]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hpt.le (hn l m)) (mul_pos (neg_pos.mpr hlt) (hp m))
  have hna_pos : 0 < ⟪h, na⟫_ℝ := by
    simp only [h, inner_add_left, real_inner_smul_left]
    refine add_pos_of_nonneg_of_pos (mul_nonneg hpt.le ?_) ?_
    · rw [real_inner_comm]
      exact normal_nonneg_of_exposing x hna hna' _
    · exact mul_pos (neg_pos.mpr hlt) (inner_generatorSum_pos x
        (normal_nonneg_of_exposing x hna hna') ⟨j, hna' j hji⟩)
  let r := ⟪h, x i⟫_ℝ / ⟪h, na⟫_ℝ
  have hr : 0 < r := div_pos (hh i) hna_pos
  let y := x i - r • na
  have hyₕ : ⟪h, y⟫_ℝ = 0 := by
    simp only [y, inner_sub_right, real_inner_smul_right, r,
      div_mul_cancel₀ _ hna_pos.ne', sub_self]
  have hyᵢ : ⟪x i, y⟫_ℝ = ⟪x i, x i⟫_ℝ := by
    have hz : ⟪x i, na⟫_ℝ = 0 := by simpa only [real_inner_comm] using hna
    simp [y, inner_sub_right, real_inner_smul_right, hz]
  have hself : 0 < ⟪x i, x i⟫_ℝ := real_inner_self_pos.mpr (nonzero_generator x he i)
  let s := ⟪x i, w t⟫_ℝ / (2 * ⟪x i, x i⟫_ℝ)
  have hs : 0 < s := div_pos hat (by positivity)
  let u := s • y
  have huₕ : ⟪h, u⟫_ℝ = 0 := by simp [u, real_inner_smul_right, hyₕ]
  have huᵢ : ⟪x i, u⟫_ℝ = ⟪x i, w t⟫_ℝ / 2 := by
    rw [show u = s • y from rfl, real_inner_smul_right, hyᵢ]
    dsimp only [s]
    field_simp [hself.ne']
  have huV : u ∈ spaceSpan x := (spaceSpan x).smul_mem s
    ((spaceSpan x).sub_mem (gen_span x i) ((spaceSpan x).smul_mem r hnaV))
  have hwV : w t ∈ spaceSpan x := (spaceSpan x).sub_mem
    (gen_span x j) ((spaceSpan x).smul_mem t hnbV)
  have hseg (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : ∃ m,
      0 < ⟪(P (u + τ • (w t - u))).point - (u + τ • (w t - u)), x m⟫_ℝ := by
    let v := u + τ • (w t - u)
    have hvV : v ∈ spaceSpan x := (spaceSpan x).add_mem huV
      ((spaceSpan x).smul_mem τ ((spaceSpan x).sub_mem hwV huV))
    have hvh : ⟪h, v⟫_ℝ = 0 := by
      simp [v, inner_add_right, inner_sub_right, real_inner_smul_right, huₕ, hht]
    have hvi : 0 < ⟪x i, v⟫_ℝ := by
      simp only [v, inner_add_right, inner_sub_right, real_inner_smul_right, huᵢ]
      nlinarith [mul_nonneg hτ.1 hat.le]
    exact proper_projection x (P v) hvV (by intro hz; simp [hz] at hvi) hvh hh
  have hA := (part_at_ray x A (P u) i hs
    (n := (s * r) • na) (by simp [real_inner_smul_left, hna])
    (fun m hm ↦ by rw [real_inner_smul_left]; exact mul_pos (mul_pos hs hr) (hna' m hm))
    (by simp [u, y, smul_sub, mul_smul])).2.1 hi
  have hB := (part_at_ray x A (P (w t)) j zero_lt_one
    (n := t • nb) (by simp [real_inner_smul_left, hnb])
    (fun m hm ↦ by rw [real_inner_smul_left]; exact mul_pos ht (hnb' m hm))
    (by simp [w])).2.2 hj
  have hle := part_segment x A horth P u (w t) hseg
  rw [hA, hB, inner_zero_right, real_inner_smul_right, inner_sub_left,
    real_inner_comm (x i) (w t), real_inner_comm (x i) u, huᵢ] at hle
  have hpos := mul_pos hs (show 0 < ⟪x i, w t⟫_ℝ - ⟪x i, w t⟫_ℝ / 2 by linarith)
  exact hpos.not_ge hle

/-- Both colors occur together in some proper exposed face. -/
private lemma exists_mixed_face (A : Set (Fin k)) (horth : FaceOrthogonal x A)
    (P : ∀ u, ConeProjection x u) (hn : ∀ i j, 0 ≤ ⟪x i, x j⟫_ℝ) (he : AreExtremeRays x)
    (hd : 3 ≤ Module.finrank ℝ (spaceSpan x))
    (i : Fin k) (hi : i ∈ A) (j : Fin k) (hj : j ∉ A) :
    ∃ z : Space d, (∀ l, 0 ≤ ⟪z, x l⟫_ℝ) ∧ (∃ l, 0 < ⟪z, x l⟫_ℝ) ∧
      ∃ a ∈ A, ∃ b ∉ A, ⟪z, x a⟫_ℝ = 0 ∧ ⟪z, x b⟫_ℝ = 0 := by
  classical
  by_contra! hno
  let p := generatorSum x
  let V := spaceSpan x
  let W := (ℝ ∙ p)ᗮ ⊓ V
  have hp (l : Fin k) : 0 < ⟪p, x l⟫_ℝ := generatorSum_pos x hn he l
  have hp₀ : p ≠ 0 := by intro hz; have ht := hp i; simp [hz] at ht
  have hpV : p ∈ V := mem_spaceSpan x (generatorSum_mem x)
  have hw_rank : 1 < Module.rank ℝ W := by
    have hr := Submodule.finrank_add_inf_finrank_orthogonal
      ((span_singleton_le_iff_mem p V).2 hpV)
    rw [finrank_span_singleton hp₀] at hr
    change 1 + Module.finrank ℝ W = Module.finrank ℝ V at hr
    change 3 ≤ Module.finrank ℝ V at hd
    have h₁ : 1 < Module.finrank ℝ W := by omega
    rw [← Module.finrank_eq_rank ℝ W]
    exact_mod_cast h₁
  let K : Set W := {0}ᶜ
  have hconn : IsPreconnected K := (isConnected_compl_singleton_of_one_lt_rank hw_rank 0).isPreconnected
  have hproper (u : W) (hu : u ∈ K) : ∃ l, 0 < ⟪(P u).point - (u : Space d), x l⟫_ℝ := by
    apply proper_projection x (P u) u.property.2
    · intro hz
      exact hu (Set.mem_singleton_iff.mpr (Subtype.ext hz))
    · exact (mem_orthogonal_singleton_iff_inner_right).mp u.property.1
    · exact hp
  let f (u : W) : ℝ := ‖part x A (P u).coeff‖ - ‖part x Aᶜ (P u).coeff‖
  have hcont : ContinuousOn f K := by
    intro u hu
    have hAc : FaceOrthogonal x Aᶜ := by
      intro z hz hp' a ha b hb hza hzb
      rw [real_inner_comm]
      exact horth z hz hp' b (by simpa using hb) a ha hzb hza
    have hca := (part_continuousAt x A horth P u (hproper u hu)).comp
      ((continuous_subtype_val : Continuous (fun v : W ↦ (v : Space d))).continuousAt)
    have hcb := (part_continuousAt x Aᶜ hAc P u (hproper u hu)).comp
      ((continuous_subtype_val : Continuous (fun v : W ↦ (v : Space d))).continuousAt)
    exact (hca.norm.sub hcb.norm).continuousWithinAt
  have hnonzero (u : W) (hu : u ∈ K) : (P u).point ≠ 0 := by
    intro hz
    have hn' (l : Fin k) : 0 ≤ ⟪-(u : Space d), x l⟫_ℝ := by
      simpa [hz] using (P u).normal_nonneg l
    have hs : ⟪-(u : Space d), p⟫_ℝ = 0 := by
      have hh := (mem_orthogonal_singleton_iff_inner_left).mp u.property.1
      simpa [inner_neg_left] using hh
    have hn₀ (l : Fin k) : ⟪(u : Space d), x l⟫_ℝ = 0 := by
      change ⟪-(u : Space d), generatorSum x⟫_ℝ = 0 at hs
      rw [generatorSum, inner_sum] at hs
      have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ hn' l)).mp hs l (Finset.mem_univ l)
      simpa using hz'
    have hself := span_inner_zero (S := Set.range x) (by rintro _ ⟨l, rfl⟩; exact hn₀ l) u.property.2
    exact hu (Set.mem_singleton_iff.mpr (Subtype.ext (inner_self_eq_zero.mp hself)))
  have hcolor (u : W) (hu : u ∈ K) : part x A (P u).coeff = 0 ∨ part x Aᶜ (P u).coeff = 0 := by
    let z := (P u).point - (u : Space d)
    have hz := hno z (P u).normal_nonneg (hproper u hu)
    have hs (l : Fin k) (hl : (P u).coeff l ≠ 0) : ⟪z, x l⟫_ℝ = 0 := by
      by_contra h
      exact hl (coeff_zero_of_inner_zero x (P u).normal_nonneg (P u).coeff_nonneg
        ((P u).point_eq ▸ (P u).normal_zero) l h)
    by_cases ha : ∃ l ∈ A, (P u).coeff l ≠ 0
    · right
      obtain ⟨a, ha, hca⟩ := ha
      apply Finset.sum_eq_zero
      intro b hb
      have hb' : b ∈ Aᶜ := by
        simp only [Finset.mem_filter] at hb
        exact hb.2
      have hc : (P u).coeff b = 0 := by
        by_contra hcb
        exact hz a ha b hb' (hs a hca) (hs b hcb)
      simp [hc]
    · left
      push Not at ha
      apply Finset.sum_eq_zero
      intro a ha'
      simp [ha a (Finset.mem_filter.mp ha').2]
  have hfne (u : W) (hu : u ∈ K) : f u ≠ 0 := by
    intro hz
    have hadd : part x A (P u).coeff + part x Aᶜ (P u).coeff = (P u).point :=
      (part_add x A _).trans (P u).point_eq.symm
    have heq : ‖part x A (P u).coeff‖ = ‖part x Aᶜ (P u).coeff‖ := sub_eq_zero.mp hz
    rcases hcolor u hu with ha | hb
    · rw [ha, norm_zero, eq_comm, norm_eq_zero] at heq
      exact hnonzero u hu (by simpa [ha, heq] using hadd.symm)
    · rw [hb, norm_zero, norm_eq_zero] at heq
      exact hnonzero u hu (by simpa [hb, heq] using hadd.symm)
  have hwitness (a b : Fin k) (hab : b ≠ a) : ∃ u ∈ K,
      (P u).point = x a ∧ (a ∈ A → part x A (P u).coeff = x a) ∧
      (a ∉ A → part x A (P u).coeff = 0) := by
    obtain ⟨n, hnV, hna, hn'⟩ := exposing x hn he a
    have hpn : 0 < ⟪p, n⟫_ℝ := inner_generatorSum_pos x
      (normal_nonneg_of_exposing x hna hn') ⟨b, hn' b hab⟩
    let t := ⟪p, x a⟫_ℝ / ⟪p, n⟫_ℝ
    have ht : 0 < t := div_pos (hp a) hpn
    let v := x a - t • n
    have hvp : ⟪p, v⟫_ℝ = 0 := by
      simp only [v, inner_sub_right, real_inner_smul_right, t, div_mul_cancel₀ _ hpn.ne', sub_self]
    have hvV : v ∈ V := V.sub_mem (gen_span x a) (V.smul_mem t hnV)
    let u : W := ⟨v, (mem_orthogonal_singleton_iff_inner_right).2 hvp, hvV⟩
    have hna' : ⟪x a, n⟫_ℝ = 0 := by simpa only [real_inner_comm] using hna
    have hv : v ≠ 0 := by
      intro hz
      have hc : ⟪x a, v⟫_ℝ = ⟪x a, x a⟫_ℝ := by simp [v, inner_sub_right, real_inner_smul_right, hna']
      rw [hz, inner_zero_right] at hc
      exact nonzero_generator x he a (inner_self_eq_zero.mp hc.symm)
    refine ⟨u, fun h ↦ hv (congrArg Subtype.val (Set.mem_singleton_iff.mp h)), ?_⟩
    simpa only [one_smul] using part_at_ray x A (P u) a zero_lt_one
      (n := t • n) (by simp [real_inner_smul_left, hna])
      (fun l hl ↦ by rw [real_inner_smul_left]; exact mul_pos ht (hn' l hl)) (by simp [u, v])
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  obtain ⟨u, hu, hpu, hau, -⟩ := hwitness i j hij.symm
  obtain ⟨v, hv, hpv, -, hav⟩ := hwitness j i hij
  have hpart (u : W) : part x A (P u).coeff + part x Aᶜ (P u).coeff = (P u).point :=
    (part_add x A _).trans (P u).point_eq.symm
  have hfu : 0 < f u := by
    have hh := hpart u
    rw [hau hi, hpu, add_eq_left] at hh
    simpa [f, hau hi, hh] using norm_pos_iff.mpr (nonzero_generator x he i)
  have hfv : f v < 0 := by
    have hh := hpart v
    rw [hav hj, hpv, zero_add] at hh
    simpa [f, hav hj, hh] using norm_pos_iff.mpr (nonzero_generator x he j)
  obtain ⟨w, hw, hfw⟩ := hconn.intermediate_value hv hu hcont ⟨hfv.le, hfu.le⟩
  exact hfne w hw hfw

end OMA.ConeDecomposition

open OMA.ConeDecomposition

theorem OMA.solution : type_of% @OMA.S_mo_162288.main := by
  classical
  intro d k x A B hdim he hn hcover hdis hfacet i hi j hj
  have hc (l : Fin k) : l ∉ A ↔ l ∈ B := by
    constructor
    · intro hl
      have hu : l ∈ A ∪ B := hcover.symm ▸ Set.mem_univ l
      exact hu.resolve_left hl
    · intro hl ha
      exact Set.disjoint_left.mp hdis ha hl
  have horth : FaceOrthogonal x A := by
    intro z hz hpos a ha b hb hza hzb
    obtain ⟨F, hF, hmem⟩ := extend_face x hz hpos
    exact hfacet F hF a ha b ((hc b).mp hb) (hmem a hza) (hmem b hzb)
  by_contra! hz
  have hij := lt_of_le_of_ne (hn i j) (Ne.symm hz)
  let P (u : Space d) : ConeProjection x u := Classical.choice
    (exists_projection x (closed_cone_of_nonneg x (fun l _ ↦ generatorSum_pos x hn he l)) u)
  have hj' := (hc j).mpr hj
  have hb := positive_of_cross x A horth P hn he i hi j hj' hij
  have horth' : FaceOrthogonal x Aᶜ := by
    intro z hnz hp a ha b hb hza hzb
    rw [real_inner_comm]
    exact horth z hnz hp b (by simpa using hb) a ha hzb hza
  have hstrict (a : Fin k) (ha : a ∈ A) (b : Fin k) : 0 < ⟪x a, x b⟫_ℝ :=
    positive_of_cross x Aᶜ horth' P hn he j hj' a (by simpa using ha) (hb a) b
  have hdim' : 3 ≤ Module.finrank ℝ (spaceSpan x) := by
    change 3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range x))
    rw [← span_cone x]
    exact hdim
  obtain ⟨z, hzn, hzp, a, ha, b, hb, hza, hzb⟩ := exists_mixed_face x A horth P hn he hdim' i hi j hj'
  exact (hstrict a ha b).ne' (horth z hzn hzp a ha b hb hza hzb)
