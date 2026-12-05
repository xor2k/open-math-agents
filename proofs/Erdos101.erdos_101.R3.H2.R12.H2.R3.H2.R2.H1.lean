import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2
import Mathlib

/-! Pruning low-degree vertices in a finite bipartite graph. -/

open OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2
open EuclideanGeometry
open scoped Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2.H1 := by
  classical
  unfold H1
  intro k n X Y R hn hX hY hdense
  let edges (P Q : Finset ℝ²) := (P ×ˢ Q).filter (fun e => R e.1 e.2)
  change n ^ 2 ≤ k * (edges X Y).card at hdense
  have eraseLeft (P Q : Finset ℝ²) (x : ℝ²) :
      (edges P Q).card ≤ (edges (P.erase x) Q).card + (Q.filter (R x)).card := by
    let row := ({x} : Finset ℝ²) ×ˢ Q.filter (R x)
    have hsub : edges P Q ⊆ edges (P.erase x) Q ∪ row := by
      intro e he
      simp only [edges, row, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_erase, Finset.mem_singleton] at he ⊢
      rcases he with ⟨⟨hp, hq⟩, hr⟩
      by_cases hx : e.1 = x
      · exact Or.inr ⟨hx, hq, by simpa only [hx] using hr⟩
      · exact Or.inl ⟨⟨⟨hx, hp⟩, hq⟩, hr⟩
    have hc := (Finset.card_le_card hsub).trans
      (Finset.card_union_le (edges (P.erase x) Q) row)
    simpa only [row, Finset.card_product, Finset.card_singleton, one_mul] using hc
  have eraseRight (P Q : Finset ℝ²) (y : ℝ²) :
      (edges P Q).card ≤
        (edges P (Q.erase y)).card + (P.filter (fun x => R x y)).card := by
    let column := P.filter (fun x => R x y) ×ˢ ({y} : Finset ℝ²)
    have hsub : edges P Q ⊆ edges P (Q.erase y) ∪ column := by
      intro e he
      simp only [edges, column, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_erase, Finset.mem_singleton] at he ⊢
      rcases he with ⟨⟨hp, hq⟩, hr⟩
      by_cases hy : e.2 = y
      · exact Or.inr ⟨⟨hp, by simpa only [hy] using hr⟩, hy⟩
      · exact Or.inl ⟨⟨hp, hy, hq⟩, hr⟩
    have hc := (Finset.card_le_card hsub).trans
      (Finset.card_union_le (edges P (Q.erase y)) column)
    simpa only [column, Finset.card_product, Finset.card_singleton, mul_one] using hc
  let result : Prop :=
    ∃ P ⊆ X, ∃ Q ⊆ Y, P.Nonempty ∧ Q.Nonempty ∧
      (∀ x ∈ P, n ≤ 4 * k * (Q.filter (R x)).card) ∧
      (∀ y ∈ Q, n ≤ 4 * k * (P.filter (fun x => R x y)).card)
  have hn2 : 0 < n ^ 2 := pow_pos hn 2
  have prune : ∀ (t : ℕ) (P Q : Finset ℝ²), P.card + Q.card = t →
      P ⊆ X → Q ⊆ Y →
      n * t + 2 * n ^ 2 ≤ 4 * k * (edges P Q).card → result := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro P Q ht hPX hQY hbound
        have pruneStep (P' Q' : Finset ℝ²) (d : ℕ)
            (hP' : P' ⊆ P) (hQ' : Q' ⊆ Q)
            (hsize : P'.card + Q'.card + 1 = t)
            (hloss : (edges P Q).card ≤ (edges P' Q').card + d)
            (hsmall : 4 * k * d < n) : result := by
          refine ih (P'.card + Q'.card) (by omega) P' Q' rfl
            (hP'.trans hPX) (hQ'.trans hQY) ?_
          have hscaled := Nat.mul_le_mul_left (4 * k) hloss
          rw [Nat.mul_add] at hscaled
          have hweight : n * t = n * (P'.card + Q'.card) + n := by
            rw [← hsize, Nat.mul_add, Nat.mul_one]
          rw [hweight] at hbound
          omega
        by_cases hleft : ∃ x ∈ P, 4 * k * (Q.filter (R x)).card < n
        · rcases hleft with ⟨x, hx, hsmall⟩
          refine pruneStep (P.erase x) Q _ (Finset.erase_subset x P) (fun _ h => h)
            ?_ (eraseLeft P Q x) hsmall
          have hcard := Finset.card_erase_add_one hx
          omega
        by_cases hright : ∃ y ∈ Q, 4 * k * (P.filter (fun x => R x y)).card < n
        · rcases hright with ⟨y, hy, hsmall⟩
          refine pruneStep P (Q.erase y) _ (fun _ h => h) (Finset.erase_subset y Q)
            ?_ (eraseRight P Q y) hsmall
          have hcard := Finset.card_erase_add_one hy
          omega
        have hpositive : 0 < (edges P Q).card := by
          by_contra h
          have hz : (edges P Q).card = 0 := by omega
          rw [hz, Nat.mul_zero] at hbound
          omega
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpositive
        simp only [edges, Finset.mem_filter, Finset.mem_product] at he
        refine ⟨P, hPX, Q, hQY, ⟨e.1, he.1.1⟩, ⟨e.2, he.1.2⟩, ?_, ?_⟩
        · intro x hx
          exact le_of_not_gt (fun h => hleft ⟨x, hx, h⟩)
        · intro y hy
          exact le_of_not_gt (fun h => hright ⟨y, hy, h⟩)
  apply prune (X.card + Y.card) X Y rfl (fun _ h => h) (fun _ h => h)
  calc
    n * (X.card + Y.card) + 2 * n ^ 2 ≤ n * (n + n) + 2 * n ^ 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.add_le_add hX hY)) _
    _ = 4 * n ^ 2 := by ring
    _ ≤ 4 * k * (edges X Y).card := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 4 hdense
