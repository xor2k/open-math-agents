import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  classical
  unfold H1
  intro S hcard hplanes
  let standard := Pi.basisFun ℝ (Fin 3)
  let E : (Fin 3 → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (Fin 3 → ℝ) :=
    standard.constr ℝ
  have heval (w v : Fin 3 → ℝ) :
      E w v = w 0 * v 0 + w 1 * v 1 + w 2 * v 2 := by
    simp only [E, standard, Module.Basis.constr_apply_fintype,
      Module.Basis.equivFun_apply, Pi.basisFun_repr, smul_eq_mul, Fin.sum_univ_three]
    ring
  have hspan : Submodule.span ℝ (S : Set (Fin 3 → ℝ)) = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    refine le_antisymm ?_ bot_le
    intro f hf
    obtain ⟨w, rfl⟩ := E.surjective f
    rw [Submodule.mem_bot]
    by_cases hw : w = 0
    · rw [hw, map_zero]
    · exfalso
      have hfilter :
          (S.filter fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) = S := by
        apply Finset.filter_eq_self.mpr
        intro v hv
        rw [← heval w v]
        exact (Submodule.mem_dualAnnihilator (E w)).mp hf v (Submodule.subset_span hv)
      have hbound := hplanes w hw
      rw [hfilter, hcard] at hbound
      omega
  obtain ⟨ι, b, hb⟩ :
      ∃ (ι : Type) (b : Module.Basis ι ℝ (Fin 3 → ℝ)),
        Set.range b ⊆ (S : Set (Fin 3 → ℝ)) :=
    ⟨_, Module.Basis.ofSpan hspan.ge, Module.Basis.ofSpan_subset hspan.ge⟩
  letI : Finite ι := Module.Finite.finite_basis b
  letI : Fintype ι := Fintype.ofFinite ι
  have hι : Fintype.card ι = 3 := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis standard,
      Fintype.card_fin]
  let e : ι ≃ Fin 3 := Fintype.equivFinOfCardEq hι
  let T := b.equiv standard e
  let D := (E.trans T.symm.dualMap).trans E.symm
  refine ⟨T, D, ?_, ?_⟩
  · intro w v
    rw [← heval (D w) (T v), ← heval w v]
    change E (E.symm (T.symm.dualMap (E w))) (T v) = E w v
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply,
      LinearEquiv.symm_apply_apply]
  · intro i
    apply Finset.mem_image.mpr
    refine ⟨b (e.symm i), hb (Set.mem_range_self (e.symm i)), ?_⟩
    simp only [T, Module.Basis.equiv_apply, Equiv.apply_symm_apply, standard, Pi.basisFun_apply]
