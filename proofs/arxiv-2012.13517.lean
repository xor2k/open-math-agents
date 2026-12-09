import OMAStatements.S_arxiv_2012_13517
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2012_13517

def rk : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | _+2 => 0

instance i0 : Unique (Fin (rk 0)) := inferInstanceAs (Unique (Fin 1))
instance i1 : Unique (Fin (rk 1)) := inferInstanceAs (Unique (Fin 1))
instance i1' : Unique (Fin (rk (0+1))) := inferInstanceAs (Unique (Fin 1))
instance i2 (n : ℕ) : IsEmpty (Fin (rk (n+2))) := ⟨fun b => Fin.elim0 (by exact b)⟩

noncomputable def F : Resolution 2 1 ℚ where
  rank := rk
  shift := fun i _ => i
  diff := fun i a b => if i = 0 then MvPolynomial.X 0 else 0
  rank_zero := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    rfl
  generated_zero := fun a => rfl
  homogeneous_minimal := by
    intro i a b
    by_cases h : i = 0
    · subst h
      right
      refine ⟨by simp, ?_⟩
      simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2))
    · left; simp [h]
  exact_pos := by
    intro i y
    rcases i with _ | i
    · constructor
      · intro h
        refine ⟨fun b => Fin.elim0 (by exact b), ?_⟩
        funext b
        have h1 := congrFun h (default : Fin (rk 0))
        simp [Matrix.mulVec, dotProduct] at h1
        have hb : b = default := Subsingleton.elim _ _
        rw [hb]
        have : y default = 0 := by exact h1
        rw [this]
        simp [Matrix.mulVec, dotProduct]
      · rintro ⟨z, hz⟩
        funext a
        have : y = 0 := by
          rw [← hz]; funext b; simp [Matrix.mulVec, dotProduct]
        subst this
        simp [Matrix.mulVec, dotProduct]
    · constructor
      · intro h
        exact ⟨fun b => Fin.elim0 (by exact b), funext fun b => Fin.elim0 (by exact b)⟩
      · intro h
        funext a
        simp [Matrix.mulVec, dotProduct]

theorem r0 : F.rank 0 = 1 := rfl
theorem r1 : F.rank 1 = 1 := rfl
theorem sh (i : ℕ) (a : Fin (F.rank i)) : F.shift i a = i := rfl

theorem c0 : (Finset.univ : Finset (Fin (F.rank 0))).card = 1 := by
  rw [Finset.card_univ, Fintype.card_fin]; rfl
theorem c1 : (Finset.univ : Finset (Fin (F.rank 1))).card = 1 := by
  rw [Finset.card_univ, Fintype.card_fin]; rfl

theorem ms : minShift F 1 = 1 := by
  have hne : (Finset.univ : Finset (Fin (F.rank 1))).Nonempty :=
    Finset.card_pos.mp (by rw [c1]; norm_num)
  have : (Finset.univ.image (F.shift 1)) = {1} := by
    rw [show F.shift 1 = fun _ => 1 from rfl, Finset.image_const hne]
  simp [minShift, this]

theorem X_disproof : ¬ (type_of% @OMA.S_arxiv_2012_13517.main) := by
  intro h
  have key := h 2 1 (by norm_num) ℚ F 1 1 (by simp [r0]) (by simp [r1]) ?_ ?_ (by simp) 0 (by norm_num)
  · simp [adjusted, ms, coefficientFactor, hilbertCoeff, r0, r1] at key
  · intro i hi
    interval_cases i
    · exact ⟨Equiv.refl _, fun a => rfl⟩
    · exact ⟨Equiv.refl _, fun a => rfl⟩
  · simp [resolutionNumerator, Finset.sum_range_succ, c0, c1, sh, r0, r1, sub_eq_add_neg]

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_13517.main) := OMA_Helpers.X_disproof
