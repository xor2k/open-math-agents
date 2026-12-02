import OMAStatements.S_arxiv_2110_14740
import Mathlib

namespace XH
open OMA.S_arxiv_2110_14740
theorem hv (K : Type) [Field K] (ℓ : ℕ) : H K ℓ * V K ℓ = Jb K (ℓ + 1) := by
  ext i j
  simp only [Matrix.mul_apply, H, V, Jb, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  by_cases hi : (i : ℕ) < ℓ
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h; apply hb; ext; simp [h]
    · simp
  · rw [Finset.sum_eq_zero]
    · rw [if_neg]; omega
    · intro b _
      rw [if_neg]; omega
theorem vh (K : Type) [Field K] (ℓ : ℕ) : V K ℓ * H K ℓ = Jb K ℓ := by
  ext i j
  simp only [Matrix.mul_apply, H, V, Jb, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨i + 1, by omega⟩]
  · simp only [if_true]
    exact if_congr eq_comm rfl rfl
  · intro b _ hb
    rw [if_neg]
    intro h; apply hb; ext; simp [h]
  · simp
end XH

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14740.main := by
  intro K _ ℓ
  have h1 := XH.hv K ℓ
  have h2 := XH.vh K ℓ
  simp only [Matrix.mul_one, Matrix.one_mul, h1, h2, Matrix.mul_assoc]
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [← Matrix.mul_assoc, h1, h2]
