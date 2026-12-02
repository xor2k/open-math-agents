import OMAStatements.S_arxiv_2208_09060
import Mathlib

open Set Matrix

namespace OMAH

open OMA.S_arxiv_2208_09060

lemma toral_ge {n : ℕ} {P : Order n} (h : Toral n P) : 2 ≤ n := by
  induction h with
  | @start n P h =>
    have hle : (extreme P).ncard ≤ n := by
      have := Set.ncard_le_ncard (Set.subset_univ (extreme P))
      simpa [Set.ncard_univ, Nat.card_fin] using this
    rcases h with h | h <;> rcases h.1 with h1 | h1 <;> omega
  | @extend n m k Q S P _ _ hg ih =>
    obtain ⟨f, g, -⟩ := hg
    have := Fintype.card_le_of_embedding f
    simp at this
    omega

def anti : Order 2 where
  le a b := a = b
  lt a b := a = b ∧ ¬ b = a
  le_refl a := rfl
  le_trans a b c h1 h2 := h1.trans h2
  le_antisymm a b h1 _ := h1
  lt_iff_le_not_ge _ _ := Iff.rfl

def phi : Form 2 where
  toFun X := X 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma phi_apply (X : Mat 2) : phi X = X 0 0 := rfl

end OMAH

open OMA.S_arxiv_2208_09060 OMAH in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2208_09060.main) := by
  intro h
  have hnl : naturallyLabeled anti := by
    intro a b hab
    change a = b at hab
    exact le_of_eq hab
  have hnc : ¬ (comparabilityGraph anti).Connected := by
    intro hc
    obtain ⟨p⟩ := hc.preconnected (0 : Fin 2) 1
    have key : ∀ a b : Fin 2, ∀ q : (comparabilityGraph anti).Walk a b, a = b := by
      intro a b q
      induction q with
      | nil => rfl
      | cons hadj _ _ =>
        exfalso
        rcases hadj with ⟨hne, hcmp⟩
        rcases hcmp with h' | h'
        · exact hne h'
        · exact hne h'.symm
    exact absurd (key _ _ p) (by decide)
  have hcon : contact anti := by
    refine ⟨phi, Matrix.diagonal ![1, -1], ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      change ¬ i = j at hij
      simp [Matrix.diagonal_apply_ne _ hij]
    · simp [Matrix.trace, Fin.sum_univ_two]
    · simp [phi_apply]
    · intro X
      constructor
      · rintro ⟨⟨hi, ht⟩, -⟩
        refine ⟨X 0 0, ?_⟩
        have h01 : X 0 1 = 0 := hi 0 1 (by change ¬ (0:Fin 2) = 1; decide)
        have h10 : X 1 0 = 0 := hi 1 0 (by change ¬ (1:Fin 2) = 0; decide)
        have ht' : X 0 0 + X 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using ht
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10] <;> linear_combination ht'
      · rintro ⟨c, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i j hij
          change ¬ i = j at hij
          simp [Matrix.diagonal_apply_ne _ hij]
        · simp [Matrix.trace, Fin.sum_univ_two]
        · intro Y _
          simp [phi_apply, bracket, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨a, b, A, B, -, hA, -, hB, ⟨e, -⟩⟩ := (h.2 2 anti (by norm_num) hnl hnc).mp hcon
  have h1 := toral_ge hA
  have h2 := toral_ge hB
  have := Fintype.card_congr e
  simp at this
  omega
