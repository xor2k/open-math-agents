import OMAStatements.S_mo_53436

open Filter OMA.S_mo_53436
open scoped Topology

/-- Fixed indices below both half-cutoffs give distinct sums below the full cutoff. -/
private theorem count_bounds (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A B : ℝ → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) (hbpos : ∀ i, 0 < b i)
    (hA : ∀ L i, a i < L ↔ i < A L) (hB : ∀ L i, b i < L ↔ i < B L)
    (L : ℝ) :
    (hits σ (min (A (L / 2)) (B (L / 2)))).card ≤ sumCount a b σ A L ∧
      sumCount a b σ A L ≤ A L := by
  classical
  unfold sumCount
  constructor
  · rw [← Finset.card_image_of_injective _ (ha.add hb).injective]
    apply Finset.card_le_card
    apply Finset.image_subset_iff.mpr
    intro i hi
    rw [hits] at hi
    have hmem := Finset.mem_filter.mp hi
    have hindex := Finset.mem_range.mp hmem.1
    have hai := (hA (L / 2) i).mpr (hindex.trans_le (min_le_left _ _))
    have hbi := (hB (L / 2) i).mpr (hindex.trans_le (min_le_right _ _))
    have hsum : a i + b (σ i) < L := by rw [hmem.2]; linarith
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨?_, hsum⟩, ?_⟩
    · exact Finset.mem_range.mpr ((hA L i).mp (by linarith [hbpos (σ i)]))
    · simp only [hmem.2]
  · calc
      _ ≤ (Finset.range (A L)).card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
      _ = A L := Finset.card_range _

theorem OMA.solution : type_of% @OMA.S_mo_53436.main := by
  intro a b σ A B α _ ha hb _ hbpos hA hB hAt hBt
  rintro ⟨d, hd, hdensity⟩
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨(1 / 2 : ℝ) ^ α / 2 / (d : ℝ), 2, by positivity, by norm_num, ?_⟩
  have hhalf : Tendsto (fun L : ℝ => L / 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (hAt.comp hhalf).eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
    (hBt.comp hhalf).eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
    hAt.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with L hL hloA hloB huA
  have hpow : 0 < L ^ α := Real.rpow_pos_of_pos hL _
  have hpowhalf : 0 < (L / 2) ^ α := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hlower, hupper⟩ := count_bounds a b σ A B ha hb hbpos hA hB L
  have hcut : (L / 2) ^ α / 2 ≤ (↑(min (A (L / 2)) (B (L / 2))) : ℝ) := by
    rw [Nat.cast_min]
    apply le_min
    · linarith [(lt_div_iff₀ hpowhalf).mp hloA]
    · linarith [(lt_div_iff₀ hpowhalf).mp hloB]
  have hdcount : (↑(min (A (L / 2)) (B (L / 2))) : ℝ) ≤
      (d : ℝ) * (sumCount a b σ A L : ℝ) := by
    exact_mod_cast (hdensity _).trans (Nat.mul_le_mul_left d hlower)
  constructor
  · have hscale : L / 2 = L * (1 / 2) := by ring
    calc
      (1 / 2 : ℝ) ^ α / 2 / (d : ℝ) * L ^ α = ((L / 2) ^ α / 2) / (d : ℝ) := by
        rw [hscale, Real.mul_rpow hL.le (by norm_num)]
        ring
      _ ≤ (sumCount a b σ A L : ℝ) := by
        apply (div_le_iff₀ hdpos).mpr
        rw [mul_comm]
        exact hcut.trans hdcount
  · exact (Nat.cast_le.mpr hupper).trans ((div_lt_iff₀ hpow).mp huA).le
