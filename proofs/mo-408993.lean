import OMAStatements.S_mo_408993

open Filter OMA.S_mo_408993

/-- The lattice rectangle `[T, 2T) × [0, T)` lies in the annulus and has `T²` points. -/
private theorem rectangle_card_le {T : ℕ} (hT : 0 < T) :
    T ^ 2 ≤ (latticeAtoms T).card := by
  let t : ℤ := T
  have ht : 0 < t := Nat.cast_pos.mpr hT
  have hsub : Finset.Ico t (2 * t) ×ˢ Finset.Ico 0 t ⊆ latticeAtoms T := by
    rintro ⟨x, y⟩ hz
    rcases Finset.mem_product.mp hz with ⟨hx, hy⟩
    obtain ⟨htx, hx2t⟩ := Finset.mem_Ico.mp hx
    obtain ⟨h0y, hyt⟩ := Finset.mem_Ico.mp hy
    change (x, y) ∈ (Finset.Icc (-4 * t) (4 * t) ×ˢ Finset.Icc (-4 * t) (4 * t)).filter _
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · change t ^ 2 ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 < (4 * t) ^ 2
      have hx_nonneg : 0 ≤ x := ht.le.trans htx
      have hx_lower : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ht.le htx 2
      have hx_upper : x ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ hx_nonneg hx2t.le 2
      have hy_upper : y ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ h0y hyt.le 2
      constructor
      · exact hx_lower.trans (le_add_of_nonneg_right (sq_nonneg y))
      · nlinarith only [hx_upper, hy_upper, mul_pos ht ht]
  have hwidth : 2 * t - t = t := by omega
  have ht_card : t.toNat = T := Int.toNat_natCast T
  calc
    T ^ 2 = (Finset.Ico t (2 * t) ×ˢ Finset.Ico 0 t).card := by
      simp only [Finset.card_product, Int.card_Ico, hwidth, sub_zero, ht_card, pow_two]
    _ ≤ (latticeAtoms T).card := Finset.card_le_card hsub

theorem OMA.solution : type_of% @OMA.S_mo_408993.main := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  have hT : 0 < n + 1 := Nat.succ_pos n
  have hcard : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((latticeAtoms (n + 1)).card : ℝ) := by
    exact_mod_cast rectangle_card_le hT
  have hmass : ((n + 1 : ℕ) : ℝ) ≤ totalMass (n + 1) := by
    unfold totalMass
    rw [le_div_iff₀ (Nat.cast_pos.mpr hT), ← pow_two]
    exact hcard
  exact (Nat.cast_le.mpr (Nat.le_succ n)).trans hmass
