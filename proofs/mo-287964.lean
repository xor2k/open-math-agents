import OMAStatements.S_mo_287964
import Mathlib

open OMA.S_mo_287964

theorem OMA.solution : type_of% @OMA.S_mo_287964.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Bi-invariant Hofer pseudometric axioms
    intro G _ h hnn h1 hinv htri
    dsimp only
    refine ⟨fun g1 g2 => hnn _, fun g => by rw [inv_mul_cancel, h1], fun g1 g2 => ?_,
      fun g1 g2 g3 => ?_⟩
    · have : (g1⁻¹ * g2)⁻¹ = g2⁻¹ * g1 := by rw [mul_inv_rev, inv_inv]
      rw [← hinv (g1⁻¹ * g2), this]
    · have : g1⁻¹ * g3 = (g1⁻¹ * g2) * (g2⁻¹ * g3) := by group
      rw [this]; exact htri _ _
  · -- (2) Monotonicity and non-displaceability of k-intersection displacement energy
    intro G X _ _ h Y1 Y2 k
    refine ⟨?_, ?_, ?_⟩
    · refine sInf_le_sInf fun c hc => ?_
      obtain ⟨g, hcard, rfl⟩ := hc
      exact ⟨g, hcard.trans (Nat.le_succ k), rfl⟩
    · intro hsub hfin
      refine sInf_le_sInf fun c hc => ?_
      obtain ⟨g, hcard, rfl⟩ := hc
      have hinj : (g • ·) '' Y1 ∩ Y1 ⊆ (g • ·) '' Y2 ∩ Y2 :=
        Set.inter_subset_inter (Set.image_mono hsub) hsub
      exact ⟨g, (Set.ncard_le_ncard hinj (hfin.subset Set.inter_subset_right)).trans hcard, rfl⟩
    · intro hall
      have hemp : {c : ENNReal | ∃ g : G, ((g • ·) '' Y1 ∩ Y1).ncard ≤ k ∧ c = h g} = ∅ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨g, hle, _⟩
        exact absurd hle (not_le.mpr (hall g))
      unfold dispEnergy; rw [hemp, sInf_empty]
  · -- (3) S_3 contrast witness: e_0({0,1}) = top, e_1({0,1}) = 1
    dsimp only
    let Y : Set (Fin 3) := {0, 1}
    have hY_fin : Y.Finite := Set.toFinite Y
    have h0_gt : ∀ g : Equiv.Perm (Fin 3), 0 < ((g • ·) '' Y ∩ Y).ncard := fun g => by
      have hne : ((g • ·) '' Y ∩ Y).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have hdisj : Disjoint ((g • ·) '' Y) Y := Set.disjoint_iff_inter_eq_empty.mpr h
        have hc_img : ((g • ·) '' Y).ncard = 2 := by
          rw [Set.ncard_image_of_injective _ (MulAction.injective g)]
          exact Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)
        have hc_Y : Y.ncard = 2 := Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)
        have hc_u : ((g • ·) '' Y ∪ Y).ncard = 4 := by
          rw [Set.ncard_union_eq hdisj (hY_fin.image _) hY_fin, hc_img, hc_Y]
        have hc_le : ((g • ·) '' Y ∪ Y).ncard ≤ (Set.univ : Set (Fin 3)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc_le
        omega
      exact (Set.ncard_pos (hY_fin.subset Set.inter_subset_right)).mpr hne
    have he0 : dispEnergy permCost Y 0 = ⊤ := by
      have hemp : {c : ENNReal | ∃ g : Equiv.Perm (Fin 3), ((g • ·) '' Y ∩ Y).ncard ≤ 0 ∧ c = permCost g} = ∅ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨g, hle, _⟩
        exact absurd hle (not_le.mpr (h0_gt g))
      unfold dispEnergy; rw [hemp, sInf_empty]
    have he1 : dispEnergy permCost Y 1 = 1 := by
      have hge1 : ∀ g : Equiv.Perm (Fin 3), ((g • ·) '' Y ∩ Y).ncard ≤ 1 → 1 ≤ permCost g :=
        fun g hle => by
          by_cases hg1 : g = 1
          · subst hg1
            rw [show (fun x : Fin 3 => (1 : Equiv.Perm (Fin 3)) • x) '' Y ∩ Y = Y by
              ext x; simp, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)] at hle
            omega
          · unfold permCost; simp [hg1]
      have hle_top : 1 ≤ dispEnergy permCost Y 1 :=
        le_sInf fun c hc => by obtain ⟨g, hcard, rfl⟩ := hc; exact hge1 g hcard
      let s : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have hs_ne : s ≠ 1 := fun h => by
        have := congr_arg (fun p : Equiv.Perm (Fin 3) => p 1) h
        simp [s] at this
      have hs_int : ((s • ·) '' Y ∩ Y) = {0} := by
        ext x; fin_cases x <;> simp [Y, s, Equiv.Perm.smul_def, Equiv.swap_apply_def]
      have hs_mem : (1 : ENNReal) ∈ {c : ENNReal | ∃ g : Equiv.Perm (Fin 3),
          ((g • ·) '' Y ∩ Y).ncard ≤ 1 ∧ c = permCost g} := by
        refine ⟨s, ?_, by unfold permCost; simp [hs_ne]⟩
        rw [hs_int, Set.ncard_singleton]
      exact le_antisymm (sInf_le hs_mem) hle_top
    exact ⟨he0, he1, by rw [he0, he1]; exact ENNReal.one_lt_top⟩
