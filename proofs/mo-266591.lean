import OMAStatements.S_mo_266591
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  intro V _ _ G _ D v hDegree hReach
  let ball : ℕ → V → Finset V :=
    Nat.rec (fun u => {u}) (fun _ smaller u => insert u ((G.neighborFinset u).biUnion smaller))
  have mem_ball (d : ℕ) {u w : V} (p : G.Walk u w) (hp : p.length ≤ d) :
      w ∈ ball d u := by
    induction d generalizing u w with
    | zero =>
      have h := p.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
      change w ∈ ({u} : Finset V)
      simpa only [Finset.mem_singleton] using h.symm
    | succ d ih =>
      change w ∈ insert u ((G.neighborFinset u).biUnion (ball d))
      cases p with
      | nil => exact Finset.mem_insert_self _ _
      | cons h q =>
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨_, (G.mem_neighborFinset _ _).mpr h, ih q (Nat.le_of_succ_le_succ hp)⟩)
  have card_ball (d : ℕ) (u : V) : (ball d u).card ≤ ∑ i ∈ Finset.range (d + 1), 3 ^ i := by
    induction d generalizing u with
    | zero => simp [ball]
    | succ d ih =>
      let S : ℕ := ∑ i ∈ Finset.range (d + 1), 3 ^ i
      change (insert u ((G.neighborFinset u).biUnion (ball d))).card ≤ _
      calc
        _ ≤ ((G.neighborFinset u).biUnion (ball d)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (∑ w ∈ G.neighborFinset u, (ball d w).card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le _
        _ ≤ (∑ _w ∈ G.neighborFinset u, S) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum fun w _ => ih w) _
        _ ≤ 3 * S + 1 := by
          simp only [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right S (hDegree u)) _
        _ = ∑ i ∈ Finset.range (d + 1 + 1), 3 ^ i := by
          rw [Finset.sum_range_succ']
          simp only [S, Finset.mul_sum, pow_succ', pow_zero]
  have hCover : Finset.univ ⊆ ball D v := by
    intro w _
    obtain ⟨p, hp⟩ := hReach w
    exact mem_ball D p hp
  exact (Finset.card_le_card hCover).trans (card_ball D v)
