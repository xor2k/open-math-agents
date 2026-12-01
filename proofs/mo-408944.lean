import OMAStatements.S_mo_408944

open scoped BigOperators
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_408944.main := by
  intro V E _ _ _ G _ src dst hconn hadj _ hbalance H N
  let out (v : V) := #{e : E | src e = v}
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, _, hmax⟩ := exists_max_image (univ : Finset V) out univ_nonempty
  refine ⟨{v}, ?_, ?_⟩
  · have : Nonempty ({v} : Set V) := ⟨⟨v, Set.mem_singleton v⟩⟩
    have : Subsingleton ({v} : Set V) := Set.subsingleton_singleton.coe_sort
    exact SimpleGraph.Connected.of_subsingleton
  · have hcard :
        Nat.card {e : E // src e ∈ ({v} : Set V) ∧ dst e ∉ ({v} : Set V)} = out v := by
      calc
        _ = Nat.card {e : E // src e = v} := by
          apply Nat.card_congr
          apply Equiv.subtypeEquivRight
          intro e
          simp only [Set.mem_singleton_iff]
          exact and_iff_left_of_imp (fun hs hd => (hadj e).ne (hs.trans hd.symm))
        _ = out v := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard]
    calc
      N = ∑ w ∈ H, 2 * out w := by
        dsimp only [N, out]
        simp only [← hbalance, two_mul]
      _ ≤ ∑ _w ∈ H, 2 * out v :=
        sum_le_sum fun w _ => Nat.mul_le_mul_left 2 (hmax w (mem_univ w))
      _ = 2 * #H * out v := by
        simp only [sum_const, nsmul_eq_mul]
        ac_rfl
