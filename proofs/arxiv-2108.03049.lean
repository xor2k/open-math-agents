import OMAStatements.S_arxiv_2108_03049
import Mathlib

open Module

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03049.main := by
  intro F _ m G _ bF
  obtain ⟨k, S⟩ := Submodule.smithNormalForm bF G
  have hkm : k ≤ m := by simpa using Fintype.card_le_of_embedding S.f
  have hinj : Function.Injective (Fin.castLE hkm) := Fin.castLE_injective hkm
  let e0 : {x // x ∈ Set.range (Fin.castLE hkm)} ≃ {x // x ∈ Set.range S.f} :=
    (Equiv.ofInjective _ hinj).symm.trans (Equiv.ofInjective S.f S.f.injective)
  let σ : Equiv.Perm (Fin m) := Equiv.extendSubtype e0
  have hσ : ∀ i, σ (Fin.castLE hkm i) = S.f i := by
    intro i
    have := Equiv.extendSubtype_apply_of_mem e0 (Fin.castLE hkm i) ⟨i, rfl⟩
    rw [this]
    have h1 : (Equiv.ofInjective _ hinj).symm ⟨Fin.castLE hkm i, ⟨i, rfl⟩⟩ = i :=
      (Equiv.ofInjective _ hinj).symm_apply_eq.2 rfl
    simp only [e0, Equiv.trans_apply, h1]
    rfl
  have ha : ∀ i, S.a i ≠ 0 := by
    intro i h
    have := S.bN.ne_zero i
    apply this
    apply Subtype.ext
    simp [S.snf, h]
  let w : Fin k → ℤˣ := fun i => if 0 < S.a i then 1 else -1
  refine ⟨k, hkm, S.bM.reindex σ.symm, S.bN.unitsSMul w, fun i => (S.a i).natAbs, ?_, ?_⟩
  · intro i; exact Int.natAbs_pos.2 (ha i)
  · intro i
    rw [Basis.unitsSMul_apply, Submodule.coe_smul_of_tower, S.snf]
    rw [Basis.reindex_apply, Equiv.symm_symm, hσ, Units.smul_def, smul_smul]
    congr 1
    have := ha i
    simp only [w]
    split_ifs with h
    · simp [abs_of_pos h]
    · simp [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) this)]
