import OMAStatements.S_arxiv_2405_12836
import Mathlib

open OMA.S_arxiv_2405_12836

lemma half_le_of_twice_le (a b : ℕ) (h : 2 * a ≤ b) : a ≤ b / 2 := by
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_12836.main := by
  intro n d _ p v D _ maxc hdeg
  classical
  let G := conflictGraph p v D
  have hdeg' : ∀ i : Fin n, G.degree i ≤ maxc := fun i => by
    convert hdeg i
  have hsum : (Finset.univ : Finset (Fin n)).sum (fun i => G.degree i) ≤
      (Finset.univ : Finset (Fin n)).sum (fun _ => maxc) :=
    Finset.sum_le_sum (fun i _ => hdeg' i)
  have hconst : (Finset.univ : Finset (Fin n)).sum (fun _ => maxc) = n * maxc := by
    simp
  have htwice : (Finset.univ : Finset (Fin n)).sum (fun i => G.degree i) =
      2 * G.edgeFinset.card := by
    convert G.sum_degrees_eq_twice_card_edges
  rw [htwice, hconst] at hsum
  have hgoal : G.edgeFinset.card ≤ n * maxc / 2 :=
    half_le_of_twice_le G.edgeFinset.card (n * maxc) hsum
  convert hgoal
