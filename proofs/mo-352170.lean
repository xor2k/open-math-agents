import OMAStatements.S_mo_352170
import Mathlib.Order.Monotone.Basic

theorem OMA.solution : type_of% @OMA.S_mo_352170.main := by
  intro T _ hPruned hNoChain
  have empty (U : Set T) (hU : U.Nonempty) : False := by
    obtain ⟨x, _⟩ := hU
    let f : ℕ → T := Nat.rec x (fun _ t => Classical.choose (hPruned t))
    exact hNoChain ⟨f, strictMono_nat_of_lt_succ fun n =>
      Classical.choose_spec (hPruned (f n))⟩
  exact ⟨fun U _ hU => (empty U hU).elim,
    fun U hU => (empty (U 0) (hU.1 0).2).elim,
    fun U hU => (empty (U 0) (hU.1 0).2).elim⟩
