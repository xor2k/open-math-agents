import OMAStatements.S_mo_155867

open OMA.S_mo_155867

private theorem peak_nonneg (l : List E) (x : E) : 0 ≤ peak l x := by
  induction l with
  | nil => exact le_rfl
  | cons u l ih =>
    change 0 ≤ max |inner ℝ u x| (peak l x)
    exact ih.trans (le_max_right _ _)

private theorem peak_le_iff (l : List E) (x : E) {s : ℝ} (hs : 0 ≤ s) :
    peak l x ≤ s ↔ ∀ u ∈ l, |inner ℝ u x| ≤ s := by
  induction l with
  | nil => simp [peak, hs]
  | cons u l ih =>
    change max |inner ℝ u x| (peak l x) ≤ s ↔ ∀ w ∈ u :: l, |inner ℝ w x| ≤ s
    rw [max_le_iff, ih, List.forall_mem_cons]

theorem OMA.solution : type_of% @OMA.S_mo_155867.main := by
  intro p k Q r hr
  constructor
  · intro h x
    -- Test the two bounds at the point obtained by dividing x by the threshold.
    have hlevel (t : ℝ) (ht : 0 < t) : p x ≤ t ↔ peak (normals k) (Q x) / r ≤ t := by
      have hp : p (t⁻¹ • x) ≤ 1 ↔ p x ≤ t := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
          inv_mul_le_iff₀ ht, mul_one]
      have hface (u : E) :
          |inner ℝ u (Q (t⁻¹ • x))| ≤ r ↔ |inner ℝ u (Q x)| ≤ t * r := by
        rw [map_smul, real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr ht),
          inv_mul_le_iff₀ ht]
      calc
        p x ≤ t ↔ p (t⁻¹ • x) ≤ 1 := hp.symm
        _ ↔ ∀ u ∈ normals k, |inner ℝ u (Q (t⁻¹ • x))| ≤ r := h _
        _ ↔ ∀ u ∈ normals k, |inner ℝ u (Q x)| ≤ t * r := by simp_rw [hface]
        _ ↔ peak (normals k) (Q x) ≤ t * r := (peak_le_iff _ _ (mul_nonneg ht.le hr.le)).symm
        _ ↔ peak (normals k) (Q x) / r ≤ t := (div_le_iff₀ hr).symm
    have hnonneg : 0 ≤ peak (normals k) (Q x) / r := div_nonneg (peak_nonneg _ _) hr.le
    apply le_antisymm
    · exact le_of_forall_gt_imp_ge_of_dense fun t ht =>
        (hlevel t (hnonneg.trans_lt ht)).mpr ht.le
    · exact le_of_forall_gt_imp_ge_of_dense fun t ht =>
        (hlevel t ((apply_nonneg p x).trans_lt ht)).mp ht.le
  · intro h x
    rw [h x, div_le_iff₀ hr, one_mul, peak_le_iff _ _ hr.le]
