import OMAStatements.S_arxiv_2003_11739

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_11739.main := by
  classical
  intro n m hn hm r hr _ p _ a c
  have hc : 0 < c := by
    change 0 < (n : ℝ) * (1 - r⁻¹)
    exact mul_pos (Nat.cast_pos.mpr hn)
      (sub_pos.mpr ((inv_lt_one₀ (lt_trans zero_lt_one hr)).mpr hr))
  let Gamma : Set (Fin m → ℝ) :=
    {s | ∀ J : Finset (Fin m), -c ≤ ∑ i ∈ J, (s i - a i)}
  let Lambda : Set (Fin m → ℝ) :=
    {s | ∃ u : Fin m, a u - c ≤ s u ∧ ∀ i, i ≠ u → a i ≤ s i}
  change Gamma = convexHull ℝ Lambda
  refine le_antisymm ?_ (convexHull_min ?_ ?_)
  · intro s hs
    change ∀ J : Finset (Fin m), -c ≤ ∑ i ∈ J, (s i - a i) at hs
    let d (i : Fin m) : ℝ := max 0 (a i - s i)
    let b (i : Fin m) : ℝ := s i + d i
    have hb (i : Fin m) : a i ≤ b i := by
      have h : a i - s i ≤ d i := le_max_right _ _
      change a i ≤ s i + d i
      linarith
    have hsum : ∑ i, d i ≤ c := by
      let J := Finset.univ.filter fun i => s i < a i
      have h := hs J
      have hd : (∑ i, d i) = -(∑ i ∈ J, (s i - a i)) := by
        dsimp only [J]
        rw [← Finset.sum_neg_distrib, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [d]
        by_cases hi : s i < a i
        · rw [if_pos hi, max_eq_right (sub_nonneg.mpr hi.le)]
          ring
        · rw [if_neg hi, max_eq_left (sub_nonpos.mpr (le_of_not_gt hi))]
      linarith
    let w (i : Fin m) : ℝ := d i / c
    have hw : ∑ i, w i ≤ 1 := by
      change ∑ i, d i / c ≤ 1
      rw [← Finset.sum_div]
      exact (div_le_one hc).mpr hsum
    have hwc (i : Fin m) : w i * c = d i := div_mul_cancel₀ _ hc.ne'
    -- The unused weight goes to the point with no exceptional coordinate.
    let weight : Option (Fin m) → ℝ
      | none => 1 - ∑ i, w i
      | some u => w u
    let point : Option (Fin m) → Fin m → ℝ
      | none => b
      | some u => fun i => b i - if u = i then c else 0
    have hweight (u : Option (Fin m)) : 0 ≤ weight u := by
      cases u with
      | none => exact sub_nonneg.mpr hw
      | some u => exact div_nonneg (le_max_left _ _) hc.le
    have hpoint (u : Option (Fin m)) : point u ∈ Lambda := by
      cases u with
      | none =>
        let i₀ : Fin m := ⟨0, by omega⟩
        exact ⟨i₀, (sub_le_self _ hc.le).trans (hb i₀), fun i _ => hb i⟩
      | some u =>
        refine ⟨u, ?_, ?_⟩
        · simpa [point] using sub_le_sub_right (hb u) c
        · intro i hi
          simpa only [point, if_neg hi.symm, sub_zero] using hb i
    have htotal : ∑ u, weight u = 1 := by
      rw [Fintype.sum_option]
      change (1 - ∑ i, w i) + (∑ i, w i) = 1
      ring
    have hcomb : (∑ u, weight u • point u) ∈ convexHull ℝ Lambda :=
      (convex_convexHull ℝ Lambda).sum_mem
        (fun u _ => hweight u) htotal (fun u _ => subset_convexHull ℝ Lambda (hpoint u))
    have heq : (∑ u, weight u • point u) = s := by
      ext i
      rw [Fintype.sum_option]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weight, point]
      have hsingle : (∑ u, w u * (if u = i then c else 0)) = d i := by
        simpa only [mul_ite, mul_zero, Fintype.sum_ite_eq'] using hwc i
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsingle]
      dsimp only [b]
      ring
    exact heq ▸ hcomb
  · intro s hs
    rcases hs with ⟨u, hu, hs⟩
    intro J
    by_cases hmem : u ∈ J
    · rw [← Finset.sum_erase_add _ _ hmem]
      have hsum : 0 ≤ ∑ i ∈ J.erase u, (s i - a i) :=
        Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hs i (Finset.ne_of_mem_erase hi))
      linarith
    · have hsum : 0 ≤ ∑ i ∈ J, (s i - a i) :=
        Finset.sum_nonneg fun i hi => sub_nonneg.mpr
          (hs i fun heq => hmem (heq ▸ hi))
      linarith [hc.le]
  · intro x hx y hy α β hα hβ hab J
    calc
      -c = α * (-c) + β * (-c) := by rw [← add_mul, hab, one_mul]
      _ ≤ α * (∑ i ∈ J, (x i - a i)) + β * (∑ i ∈ J, (y i - a i)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx J) hα)
          (mul_le_mul_of_nonneg_left (hy J) hβ)
      _ = ∑ i ∈ J, ((α • x + β • y) i - a i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -(a i) * hab
