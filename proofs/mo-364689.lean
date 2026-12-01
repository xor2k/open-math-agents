import OMAStatements.S_mo_364689

open OMA.S_mo_364689

private lemma commute_cut_iff {G : Type*} [Group G] {c x y : G} (hc : Commute c x) :
    Commute (c * y⁻¹) (x * y) ↔ SemiconjBy c (x⁻¹ * y⁻¹ * x * y ^ 2) y := by
  unfold Commute SemiconjBy
  have left : x⁻¹ * ((c * y⁻¹) * (x * y)) * y = c * (x⁻¹ * y⁻¹ * x * y ^ 2) := by
    calc
      _ = (x⁻¹ * c) * (y⁻¹ * x * y ^ 2) := by simp only [pow_two, mul_assoc]
      _ = _ := by
        rw [← hc.inv_right.eq]
        simp only [mul_assoc]
  have right : x⁻¹ * ((x * y) * (c * y⁻¹)) * y = y * c := by group
  rw [← left, ← right, mul_left_inj, mul_right_inj]

theorem OMA.solution : type_of% @OMA.S_mo_364689.main := by
  classical
  intro G _ _ x y
  let a := x⁻¹ * y⁻¹ * x * y ^ 2
  have mem_cut (c : G) : c ∈ cosetCut x y ↔ Commute c x ∧ SemiconjBy c a y := by
    simp only [cosetCut, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right commute_cut_iff
  by_cases hex : ∃ c : G, Commute c x ∧ c * a * c⁻¹ = y
  · rw [if_pos hex]
    obtain ⟨c, hcx, hcy⟩ := hex
    have hc : SemiconjBy c a y := mul_inv_eq_iff_eq_mul.mp hcy
    symm
    refine Finset.card_equiv (Equiv.mulRight c) ?_
    intro d
    change d ∈ common x y ↔ d * c ∈ cosetCut x y
    rw [mem_cut]
    simp only [common, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hdx, hdy⟩
      change SemiconjBy d y y at hdy
      exact ⟨hdx.mul_left hcx, hdy.mul_left hc⟩
    · rintro ⟨hdx, hdy⟩
      refine ⟨?_, ?_⟩
      · simpa only [mul_inv_cancel_right] using hdx.mul_left hcx.inv_left
      · change SemiconjBy d y y
        simpa only [mul_inv_cancel_right] using hdy.mul_left hc.inv_symm_left
  · rw [if_neg hex, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    obtain ⟨hcx, hcy⟩ := (mem_cut c).mp hc
    exact hex ⟨c, hcx, mul_inv_eq_iff_eq_mul.mpr hcy.eq⟩
