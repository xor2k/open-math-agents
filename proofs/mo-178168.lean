import OMAStatements.S_mo_178168
import Mathlib

open OMA.S_mo_178168

theorem OMA.solution : type_of% @OMA.S_mo_178168.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ n x y hxy
    have hli : LinearIndependent k ![x.rep, y.rep] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      by_cases hc0 : c 0 = 0
      · rw [hc0, zero_smul, zero_add] at hc
        have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right y.rep_nonzero
        intro i; fin_cases i <;> assumption
      · exfalso
        have hrel : c 0 • x.rep = (-c 1) • y.rep := by
          exact eq_neg_of_add_eq_zero_left hc |>.trans (by rw [neg_smul])
        have hc1ne : c 1 ≠ 0 := by
          intro hc1; rw [hc1, neg_zero, zero_smul] at hrel
          exact x.rep_nonzero ((smul_eq_zero.mp hrel).resolve_left hc0)
        have hsmul : ((c 0)⁻¹ * (-c 1)) • y.rep = x.rep := by
          have := congrArg (fun v => (c 0)⁻¹ • v) hrel
          simpa [smul_smul, inv_mul_cancel₀ hc0] using this.symm
        have hne_lam : (c 0)⁻¹ * (-c 1) ≠ 0 := mul_ne_zero (inv_ne_zero hc0) (neg_ne_zero.mpr hc1ne)
        apply hxy
        rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 ((c 0)⁻¹ * (-c 1)) hne_lam, hsmul⟩
    let S : Submodule k (Fin (n + 1) → k) := Submodule.span k (Set.range ![x.rep, y.rep])
    have hdimS : Module.finrank k S = 2 := by
      have := finrank_span_eq_card hli
      simpa [S] using this
    refine ⟨S, ⟨hdimS, Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩⟩, ?_⟩
    rintro W ⟨hdimW, hxW, hyW⟩
    have hle : S ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    exact (Submodule.eq_of_le_of_finrank_eq hle (hdimS.trans hdimW.symm)).symm
  · intro n c1A; unfold virDim02; omega
  · intro n d hd; unfold virDim02; omega
  · intro a b hb hab; omega
  · intro a b ha hb; unfold virDim02; omega
