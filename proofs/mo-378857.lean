import OMAStatements.S_mo_378857
import Mathlib

open OMA.S_mo_378857
open Matrix

def OMA.mo378857Witness : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 5 else 2

lemma OMA.mo378857_mem_matchings {ι R : Type} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (U : Matrix ι ι R) (σ : Equiv.Perm ι) :
    σ ∈ matchings U ↔ ∀ j, U (σ j) j ≠ 0 := by
  unfold matchings
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem OMA.solution : type_of% @OMA.S_mo_378857.main := by
  constructor
  · intro ι R _ _ _ U
    classical
    unfold Matrix.permanent
    symm
    refine Finset.sum_subset (Finset.subset_univ (matchings U)) ?_
    intro σ _ hσ
    have hz : ¬ ∀ j, U (σ j) j ≠ 0 :=
      fun h => hσ ((OMA.mo378857_mem_matchings U σ).2 h)
    obtain ⟨j, hj⟩ := not_forall.mp hz
    exact Finset.prod_eq_zero (Finset.mem_univ j) (not_not.mp hj)
  · have hentry : ∀ i j : Fin 2, OMA.mo378857Witness i j ≠ 0 := by
      simp only [Fin.forall_fin_two]
      decide
    have horth : OMA.mo378857Witnessᵀ * OMA.mo378857Witness = 1 := by
      apply Matrix.ext
      simp only [Fin.forall_fin_two, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]
      decide
    have hzero : (2 : ZMod 7) * 2 + 5 * 2 = 0 := by
      decide
    have h01 : (0 : Fin 2) ≠ 1 := by
      decide
    classical
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 2))).card = 2 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] <;> decide
    have hm : matchings OMA.mo378857Witness =
        (Finset.univ : Finset (Equiv.Perm (Fin 2))) := by
      apply Finset.ext
      intro σ
      exact ⟨fun _ => Finset.mem_univ σ, fun _ =>
        (OMA.mo378857_mem_matchings OMA.mo378857Witness σ).2 (fun j => hentry (σ j) j)⟩
    refine ⟨OMA.mo378857Witness, horth, ?_, ?_⟩
    · rw [hm]
      exact hcard
    · have hne : Equiv.refl (Fin 2) ≠ Equiv.swap (0 : Fin 2) 1 := by
        intro h
        apply h01
        simpa only [Equiv.refl_apply, Equiv.swap_apply_left] using
          congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
          {Equiv.refl (Fin 2), Equiv.swap (0 : Fin 2) 1} := by
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [hcard, Finset.card_pair hne]
      rw [Matrix.permanent, huniv, Finset.sum_pair hne]
      simp only [Fin.prod_univ_two, Equiv.refl_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact hzero
