import OMAStatements.S_mo_407174
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407174.main := by
  refine ⟨?_, ?_⟩
  · intro F _ g h2
    dsimp only
    let sym : Submodule F (Matrix (Fin g) (Fin g) F) :=
      { carrier := {M | M.transpose = M}
        add_mem' := fun ha hb ↦ by change _ = _; rw [Matrix.transpose_add, ha, hb]
        zero_mem' := Matrix.transpose_zero
        smul_mem' := fun c _ ha ↦ by change _ = _; rw [Matrix.transpose_smul, ha] }
    let alt : Submodule F (Matrix (Fin g) (Fin g) F) :=
      { carrier := {M | M.transpose = -M}
        add_mem' := fun ha hb ↦ by change _ = _; rw [Matrix.transpose_add, ha, hb, neg_add]
        zero_mem' := by change _ = _; simp
        smul_mem' := fun c _ ha ↦ by change _ = _; rw [Matrix.transpose_smul, ha, smul_neg] }
    have hcompl : IsCompl sym alt := by
      constructor
      · rw [disjoint_iff]; ext M
        simp only [Submodule.mem_inf, Submodule.mem_bot]
        constructor
        · rintro ⟨hs, ha⟩
          change M.transpose = M at hs
          change M.transpose = -M at ha
          ext i j
          have hij := congrArg (fun X : Matrix (Fin g) (Fin g) F ↦ X i j) (hs.symm.trans ha)
          simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
          have h2m : (2 : F) * M i j = 0 := by linear_combination hij
          exact (mul_eq_zero.mp h2m).resolve_left h2
        · intro hM; subst hM; exact ⟨sym.zero_mem, alt.zero_mem⟩
      · rw [codisjoint_iff]; ext M
        simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
        refine ⟨(2 : F)⁻¹ • (M + M.transpose), ?_, (2 : F)⁻¹ • (M - M.transpose), ?_, ?_⟩
        · change ((2 : F)⁻¹ • (M + M.transpose)).transpose = _
          rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
        · change ((2 : F)⁻¹ • (M - M.transpose)).transpose = _
          rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg, neg_sub]
        · rw [← smul_add, show M + M.transpose + (M - M.transpose) = (2 : F) • M by
            rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ h2, one_smul]
    have hsum : Module.finrank F sym + Module.finrank F alt = g ^ 2 := by
      rw [Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_matrix, Fintype.card_fin,
        Module.finrank_self, mul_one, sq]
    let e : sym ≃ₗ[F] ({p : Fin g × Fin g // p.1 ≤ p.2} → F) :=
      { toFun := fun M p ↦ M.1 p.1.1 p.1.2
        invFun := fun f ↦ ⟨Matrix.of fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩, by
          ext i j
          simp only [Matrix.transpose_apply, Matrix.of_apply]
          by_cases h1 : j ≤ i <;> by_cases h2' : i ≤ j
          · have hij : i = j := le_antisymm h2' h1
            subst hij; simp
          · simp [h1, h2']
          · simp [h1, h2']
          · exact absurd (le_of_not_ge h2') h1⟩
        left_inv := fun ⟨M, hM⟩ ↦ by
          apply Subtype.ext; ext i j
          simp only [Matrix.of_apply]
          by_cases h : i ≤ j
          · simp [h]
          · simp only [dif_neg h]
            change M j i = M i j
            have := congrArg (fun X : Matrix (Fin g) (Fin g) F ↦ X i j) hM
            exact this
        right_inv := fun f ↦ by
          funext ⟨⟨i, j⟩, h⟩
          simp [Matrix.of_apply, h]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcard : 2 * Fintype.card {p : Fin g × Fin g // p.1 ≤ p.2} = g * (g + 1) := by
      have htot : Fintype.card {p : Fin g × Fin g // p.1 ≤ p.2} +
          Fintype.card {p : Fin g × Fin g // p.2 < p.1} = g * g := by
        have hc := Fintype.card_subtype_compl (fun p : Fin g × Fin g ↦ p.1 ≤ p.2)
        have hlt : Fintype.card {p : Fin g × Fin g // ¬ p.1 ≤ p.2} =
            Fintype.card {p : Fin g × Fin g // p.2 < p.1} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_le)
        have hle := Fintype.card_subtype_le (fun p : Fin g × Fin g ↦ p.1 ≤ p.2)
        rw [Fintype.card_prod, Fintype.card_fin] at hc hle
        rw [hlt] at hc
        omega
      have hdiag : Fintype.card {p : Fin g × Fin g // p.1 ≤ p.2} =
          Fintype.card {p : Fin g × Fin g // p.1 < p.2} + g := by
        let split : {p : Fin g × Fin g // p.1 ≤ p.2} ≃
            {p : Fin g × Fin g // p.1 < p.2} ⊕ Fin g :=
          { toFun := fun ⟨⟨i, j⟩, h⟩ ↦
              if hlt : i < j then Sum.inl ⟨(i, j), hlt⟩ else Sum.inr i
            invFun := fun s ↦ match s with
              | Sum.inl ⟨⟨i, j⟩, hlt⟩ => ⟨(i, j), hlt.le⟩
              | Sum.inr i => ⟨(i, i), le_refl i⟩
            left_inv := fun ⟨⟨i, j⟩, h⟩ ↦ by
              by_cases hlt : i < j
              · simp [hlt]
              · have heq : i = j := le_antisymm h (le_of_not_gt hlt)
                subst heq; simp
            right_inv := fun s ↦ match s with
              | Sum.inl ⟨⟨i, j⟩, hlt⟩ => by simp [hlt]
              | Sum.inr i => by simp }
        rw [Fintype.card_congr split, Fintype.card_sum, Fintype.card_fin]
      have hswap : Fintype.card {p : Fin g × Fin g // p.1 < p.2} =
          Fintype.card {p : Fin g × Fin g // p.2 < p.1} :=
        Fintype.card_congr {
          toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨(j, i), h⟩
          invFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨(j, i), h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      nlinarith
    exact ⟨hsum, by rw [e.finrank_eq, Module.finrank_pi]; exact hcard⟩
  · intro R _ g Z B A hZ hB
    exact ⟨by rw [Matrix.transpose_add, hZ, hB],
      by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hZ, Matrix.mul_assoc]⟩
