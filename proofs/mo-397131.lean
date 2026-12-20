import OMAStatements.S_mo_397131
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397131.main) := by
  rintro ⟨A, α, -, h⟩
  have hlt : ∀ n, Cardinal.mk (α (n+1)) < Cardinal.mk (α n) := by
    intro n
    by_contra hc
    rw [not_lt, Cardinal.le_def] at hc
    obtain ⟨f⟩ := hc
    exact h n ⟨f, f.injective⟩
  exact not_strictAnti_of_wellFoundedLT (fun n => Cardinal.mk (α n)) (strictAnti_nat_of_succ_lt hlt)
