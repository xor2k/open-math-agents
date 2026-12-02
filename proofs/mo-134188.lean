import OMAStatements.S_mo_134188

open OMA.S_mo_134188

private theorem solves_scale {n : ℕ} {φ : Mat n} {X Φ Ω : Vec n}
    (h : solves φ X Φ Ω) {c : ℝ} (hc : c ≠ 0) :
    solves φ X (fun i => c * Φ i) (fun j => Ω j / c) := by
  obtain ⟨hne, hrow, hcol⟩ := h
  refine ⟨fun i => ⟨mul_ne_zero hc (hne i).1, div_ne_zero (hne i).2 hc⟩, ?_, ?_⟩
  · intro i
    change c * Φ i = ∑ j, φ i j * X j / (Ω j / c)
    rw [hrow i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_div_eq_mul_div, ← mul_div_assoc, mul_comm c]
  · intro j
    change Ω j / c = ∑ i, φ i j * X i / (c * Φ i)
    rw [hcol j, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_div, mul_comm (Φ i)]

private theorem clear_column {n : ℕ} (a r : Vec n) (z : ℝ)
    (hr : ∀ i, r i ≠ 0) (hz : z ≠ 0) :
    (z * (∑ i, a i * ∏ h ∈ Finset.univ.erase i, r h) = ∏ i, r i) ↔
      z⁻¹ = ∑ i, a i / r i := by
  let P := ∏ i, r i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hr i
  have hsum : (∑ i, a i / r i) * P = ∑ i, a i * ∏ h ∈ Finset.univ.erase i, r h := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- adapted from `lagrange_eval` in proofs/oeis-a372385.lean
    have hsplit : P = r i * ∏ h ∈ Finset.univ.erase i, r h :=
      (Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i)).symm
    rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ (hr i)]
  calc
    _ ↔ (z * (∑ i, a i / r i)) * P = 1 * P := by
      rw [mul_assoc, hsum, one_mul]
    _ ↔ _ := by
      rw [mul_left_inj' hP, mul_comm z, ← eq_div_iff hz, one_div, eq_comm]

theorem OMA.solution : type_of% @OMA.S_mo_134188.main := by
  intro n φ X Φ Ω
  constructor
  · intro hs
    have hΩ0 : Ω 0 ≠ 0 := (hs.1 0).2
    let y : Vec n := fun j => (Ω j / Ω 0)⁻¹
    obtain ⟨hne, hrow, hcol⟩ := solves_scale hs hΩ0
    have hy : ∀ j, y j ≠ 0 := fun j => inv_ne_zero (hne j).2
    have hr (i : Fin (n + 1)) : rowForm φ X y i = Ω 0 * Φ i := by
      simpa only [rowForm, y, div_eq_mul_inv] using (hrow i).symm
    have hrne : ∀ i, rowForm φ X y i ≠ 0 := fun i => hr i ▸ (hne i).1
    refine ⟨y, (Ω 0)⁻¹, inv_ne_zero hΩ0, ?_, ⟨hy, hrne, ?_⟩, ?_, ?_⟩
    · simp [y, hΩ0]
    · intro j
      apply (clear_column (fun i => φ i j * X i) (rowForm φ X y) (y j) hrne (hy j)).2
      simpa only [hr, y, inv_inv] using hcol j
    · intro i
      rw [hr, ← mul_assoc, inv_mul_cancel₀ hΩ0, one_mul]
    · intro j
      dsimp [y]
      rw [mul_inv_rev, inv_inv, inv_inv, div_mul_cancel₀ _ hΩ0]
  · rintro ⟨y, c, hc, _, ⟨hy, hr, hpoly⟩, hΦ, hΩ⟩
    have hs : solves φ X (rowForm φ X y) (fun j => (y j)⁻¹) := by
      refine ⟨fun i => ⟨hr i, inv_ne_zero (hy i)⟩, ?_, ?_⟩
      · intro i
        simp only [rowForm, div_eq_mul_inv, inv_inv]
      · intro j
        exact (clear_column (fun i => φ i j * X i) (rowForm φ X y) (y j) hr (hy j)).1 (hpoly j)
    have hΩeq : Ω = fun j => (y j)⁻¹ / c := by
      funext j
      rw [hΩ j, mul_inv_rev, div_eq_mul_inv]
    rw [funext hΦ, hΩeq]
    exact solves_scale hs hc
