import OMAStatements.S_mo_372120

open Filter Set OMA.S_mo_372120
open scoped Topology

namespace OMA.PropertyKInterval

/-- Bounded functions with disjoint supports form a weakly null sequence. -/
private theorem tendsto_weak_zero (f : ℕ → CInterval)
    (hbound : ∀ n x, ‖f n x‖ ≤ 1)
    (hdisj : ∀ i j x, i ≠ j → f i x ≠ 0 → f j x = 0) :
    Tendsto (fun n ↦ toWeakSpace ℝ CInterval (f n)) atTop (𝓝 0) := by
  classical
  let eval : WeakSpace ℝ CInterval → (Dual → ℝ) := fun x g ↦ g x
  have hind : Topology.IsInducing eval := ⟨rfl⟩
  apply hind.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro g
  change Tendsto (fun n ↦ g (f n)) atTop (𝓝 (g 0))
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply Summable.tendsto_atTop_zero
  refine summable_of_sum_le (c := ‖g‖) (fun n ↦ abs_nonneg _) ?_
  intro s
  let sign : ℕ → ℝ := fun n ↦ if 0 ≤ g (f n) then 1 else -1
  let F : CInterval := ∑ n ∈ s, sign n • f n
  have hnorm : ‖F‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ zero_le_one).2
    intro x
    simp only [F, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    by_cases h : ∃ n ∈ s, f n x ≠ 0
    · obtain ⟨n, hn, hnx⟩ := h
      rw [Finset.sum_eq_single_of_mem n hn (fun i _ hi ↦ by
        rw [hdisj n i x hi.symm hnx, mul_zero])]
      by_cases hg : 0 ≤ g (f n) <;> simpa [sign, hg] using hbound n x
    · push Not at h
      have hsum : ∑ n ∈ s, sign n * f n x = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by rw [h n hn, mul_zero]
      rw [hsum, norm_zero]
      exact zero_le_one
  have hF : g F = ∑ n ∈ s, |g (f n)| := by
    simp only [F, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hg : 0 ≤ g (f n)
    · simp [sign, hg, abs_of_nonneg hg]
    · simp [sign, hg, abs_of_neg (lt_of_not_ge hg)]
  calc
    ∑ n ∈ s, |g (f n)| = g F := hF.symm
    _ ≤ ‖g F‖ := le_abs_self _
    _ ≤ ‖g‖ * ‖F‖ := g.le_opNorm F
    _ ≤ ‖g‖ := by simpa using mul_le_mul_of_nonneg_left hnorm (norm_nonneg g)

private noncomputable def boundary (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem boundary_pos (n : ℕ) : 0 < boundary n := by
  unfold boundary
  positivity

private theorem boundary_step (n : ℕ) : boundary (n + 1) = boundary n * (1 / 2) :=
  pow_succ _ _

private theorem boundary_anti : StrictAnti boundary := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [boundary_step]
  linarith [boundary_pos n]

private def origin : Interval := ⟨0, le_rfl, zero_le_one⟩

private noncomputable def point (n : ℕ) : Interval :=
  ⟨(3 / 4) * boundary n, by
    have h₀ := boundary_pos n
    have h₁ : boundary n ≤ 1 := by
      unfold boundary
      exact pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by linarith, by linarith⟩⟩

private theorem point_tendsto : Tendsto point atTop (𝓝 origin) := by
  apply tendsto_subtype_rng.mpr
  have h : Tendsto boundary atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [point, origin, mul_zero] using h.const_mul (3 / 4 : ℝ)

private def window (a b : ℕ) : Set Interval :=
  Subtype.val ⁻¹' Ioo (boundary b) (boundary a)

private theorem point_mem_window {a b j : ℕ} (hj : j ∈ Finset.Ico a b) :
    point j ∈ window a b := by
  obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hj
  have hl := boundary_anti.antitone (show j + 1 ≤ b by omega)
  have hu := boundary_anti.antitone ha
  have hp := boundary_pos j
  rw [boundary_step] at hl
  change boundary b < (3 / 4) * boundary j ∧ (3 / 4) * boundary j < boundary a
  exact ⟨by linarith, by linarith⟩

/-- A function that is one on the block's evaluation points and zero outside its window. -/
private theorem exists_block_test (a b : ℕ) : ∃ f : CInterval,
    (∀ x ∉ window a b, f x = 0) ∧
    (∀ j ∈ Finset.Ico a b, f (point j) = 1) ∧
    (∀ x, ‖f x‖ ≤ 1) := by
  let P : Set Interval := point '' ↑(Finset.Ico a b)
  have hclosed : IsClosed P := ((Finset.Ico a b).finite_toSet.image point).isClosed
  have hopen : IsOpen (window a b) := isOpen_Ioo.preimage continuous_subtype_val
  have hdisj : Disjoint (window a b)ᶜ P := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx ⟨j, hj, rfl⟩
    exact hx (point_mem_window hj)
  obtain ⟨f, hzero, hone, h01⟩ :=
    exists_continuous_zero_one_of_isClosed hopen.isClosed_compl hclosed hdisj
  refine ⟨f, fun x hx ↦ hzero hx, fun j hj ↦ hone ⟨j, hj, rfl⟩, fun x ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]
  exact (h01 x).2

private noncomputable def evaluations (n : ℕ) : Dual :=
  ContinuousMap.evalCLM ℝ (point n) - ContinuousMap.evalCLM ℝ origin

private theorem evaluations_apply (n : ℕ) (f : CInterval) :
    evaluations n f = f (point n) - f origin := rfl

end OMA.PropertyKInterval

open OMA.PropertyKInterval in
theorem OMA.solution : type_of% @OMA.S_mo_372120.main := by
  classical
  intro hK
  have heval (f : CInterval) : Tendsto (fun n ↦ evaluations n f) atTop (𝓝 0) := by
    have hf := f.continuous.continuousAt.tendsto.comp point_tendsto
    simpa only [evaluations_apply, Function.comp_apply, sub_self] using hf.sub_const (f origin)
  obtain ⟨cut, weight, v, hcut, hw₀, hw₁, hconv⟩ := hK evaluations 0 (by simpa using heval)
  let block (n : ℕ) (f : CInterval) : ℝ :=
    ∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), weight n j * evaluations j f
  have hv (f : CInterval) : v f = 0 := by
    have hvlim : Tendsto (fun n ↦ block n f) atTop (𝓝 (v f)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hcompact : IsCompact (toWeakSpace ℝ CInterval '' {f}) := by
        rw [Set.image_singleton]
        exact isCompact_singleton
      filter_upwards [hconv {f} hcompact ε hε] with n hn
      exact hn f (mem_singleton f)
    have hzero : Tendsto (fun n ↦ block n f) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (heval f) ε hε)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hmem (j) (hj : j ∈ Finset.Ico (cut n) (cut (n + 1))) :
          evaluations j f ∈ Metric.ball (0 : ℝ) ε :=
        hN j (hn.trans ((hcut.id_le n).trans (Finset.mem_Ico.mp hj).1))
      exact (convex_ball (0 : ℝ) ε).sum_mem (hw₀ n) (hw₁ n) hmem
    exact tendsto_nhds_unique hvlim hzero
  choose f hfzero hfone hfbound using fun n ↦ exists_block_test (cut n) (cut (n + 1))
  have hsep {i j : ℕ} (hij : i < j) (x : Interval) (hi : x ∈ window (cut i) (cut (i + 1)))
      (hj : x ∈ window (cut j) (cut (j + 1))) : False := by
    have h := boundary_anti.antitone (hcut.monotone (show i + 1 ≤ j by omega))
    exact (hj.2.trans_le h).not_gt hi.1
  have hfweak := tendsto_weak_zero f hfbound (by
    intro i j x hij hi
    by_contra hj
    have hxi : x ∈ window (cut i) (cut (i + 1)) := by
      by_contra h
      exact hi (hfzero i x h)
    have hxj : x ∈ window (cut j) (cut (j + 1)) := by
      by_contra h
      exact hj (hfzero j x h)
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsep h x hxi hxj
    · exact hsep h x hxj hxi)
  let K : Set CInterval := insert 0 (range f)
  have hcompact : IsCompact (toWeakSpace ℝ CInterval '' K) := by
    change IsCompact (toWeakSpace ℝ CInterval '' insert 0 (range f))
    rw [Set.image_insert_eq, ← Set.range_comp']
    simpa only [map_zero] using hfweak.isCompact_insert_range
  have hdetect (n : ℕ) : block n (f n) = 1 := by
    have h₀ : f n origin = 0 := hfzero n origin (by
      intro h
      exact (boundary_pos (cut (n + 1))).not_gt h.1)
    calc
      block n (f n) = ∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), weight n j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [evaluations_apply, hfone n j hj, h₀, sub_zero, mul_one]
      _ = 1 := hw₁ n
  obtain ⟨n, hn⟩ := (hconv K hcompact 1 zero_lt_one).exists
  have h := hn (f n) (mem_insert_of_mem _ (mem_range_self n))
  change |block n (f n) - v (f n)| < 1 at h
  simp [hdetect n, hv (f n)] at h
