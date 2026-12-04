import OMAStatements.S_mo_291273
open OMA.S_mo_291273
open scoped BigOperators Matrix

lemma mo291273_row {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) (f : ι → ℝ) (i : ι) :
    (P *ᵥ f) i ^ 2 ≤ ∑ j, P i j * f j ^ 2 := by
  let m := ∑ j, P i j * f j
  change m ^ 2 ≤ _
  have h : 0 ≤ (∑ j, P i j * f j ^ 2) - m ^ 2 := calc
    0 ≤ ∑ j, P i j * (f j - m) ^ 2 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hn i j) (sq_nonneg _))
    _ = ∑ j, (P i j * f j ^ 2 - (2 * m) * (P i j * f j) + m ^ 2 * P i j) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (∑ j, P i j * f j ^ 2) - 2 * m * (∑ j, P i j * f j)
          + m ^ 2 * (∑ j, P i j) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ j, P i j * f j ^ 2) - m ^ 2 := by
      rw [hr i]
      change (∑ j, P i j * f j ^ 2) - 2 * m * m + m ^ 2 * 1 = _
      ring
  exact sub_nonneg.mp h

lemma mo291273_step {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (π : ι → ℝ) (hn : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) (hp : ∀ i, 0 ≤ π i)
    (hs : ∀ j, ∑ i, π i * P i j = π j) (f : ι → ℝ) :
    energy π (P *ᵥ f) ≤ energy π f := by
  unfold energy
  calc
    (∑ i, π i * (P *ᵥ f) i ^ 2) ≤ ∑ i, π i * (∑ j, P i j * f j ^ 2) :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (mo291273_row P hn hr f i) (hp i))
    _ = ∑ i, ∑ j, (π i * P i j) * f j ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j, ∑ i, (π i * P i j) * f j ^ 2 := Finset.sum_comm
    _ = ∑ j, π j * f j ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_mul, hs j]

theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  intro ι _ _ P π hn hr hp _ hs K
  have hpow (f : ι → ℝ) (k : ℕ) : energy π ((P ^ k) *ᵥ f) ≤ energy π f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (mo291273_step P π hn hr (fun i => (hp i).le) hs _).trans ih
  have hratio (k : ℕ) :
      0 ≤ gapRatio P π k ∧ gapRatio P π k ≤ 1 / ((k : ℝ) + 1) := by
    have hz : 0 ∈ rayleighValues P π (k + 1) := Or.inl rfl
    have hb : ∀ a ∈ rayleighValues P π (k + 1), a ≤ 1 := by
      intro a ha
      rcases ha with rfl | ⟨f, hf, he, rfl⟩
      · norm_num
      · exact (hpow f (k + 1)).trans_eq he
    have hsup0 : 0 ≤ sSup (rayleighValues P π (k + 1)) := le_csSup ⟨1, hb⟩ hz
    have hsup1 : sSup (rayleighValues P π (k + 1)) ≤ 1 := csSup_le ⟨0, hz⟩ hb
    have hd : 0 < (k : ℝ) + 1 := by positivity
    unfold gapRatio
    exact ⟨div_nonneg (sub_nonneg.mpr hsup1) hd.le,
      div_le_div_of_nonneg_right (by linarith) hd.le⟩
  have hRange : BddAbove (Set.range (gapRatio P π)) := by
    refine ⟨1, ?_⟩
    rintro a ⟨k, rfl⟩
    have hk : 0 ≤ (k : ℝ) := by positivity
    have hd : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    exact (hratio k).2.trans ((div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hd))
  have hP (k : ℕ) : gapRatio P π k ≤ pseudoGap P π :=
    le_csSup hRange ⟨k, rfl⟩
  let T : Set ℝ := {a | a = 0 ∨ ∃ k < K, a = gapRatio P π k}
  change sSup T ≤ pseudoGap P π ∧ pseudoGap P π ≤ sSup T + 1 / ((K : ℝ) + 1)
  have hT0 : 0 ∈ T := Or.inl rfl
  have hTbound : ∀ a ∈ T, a ≤ pseudoGap P π := by
    intro a ha
    rcases ha with rfl | ⟨k, hk, rfl⟩
    · exact (hratio 0).1.trans (hP 0)
    · exact hP k
  have hTbdd : BddAbove T := ⟨_, hTbound⟩
  have hTs : 0 ≤ sSup T := le_csSup hTbdd hT0
  refine ⟨csSup_le ⟨0, hT0⟩ hTbound, ?_⟩
  unfold pseudoGap
  have hne : (Set.range (gapRatio P π)).Nonempty := ⟨_, Set.mem_range_self 0⟩
  apply csSup_le hne
  rintro a ⟨k, rfl⟩
  by_cases hk : k < K
  · have hmem : gapRatio P π k ∈ T := Or.inr ⟨k, hk, rfl⟩
    exact (le_csSup hTbdd hmem).trans (le_add_of_nonneg_right (by positivity))
  · have hle : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_gt hk
    have ht : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact (hratio k).2.trans (ht.trans (le_add_of_nonneg_left hTs))
