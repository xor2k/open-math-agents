import OMAStatements.S_mo_207060

open OMA.S_mo_207060

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q hpq hp hq
  have heq : crossProduct ω p = crossProduct ω q :=
    add_left_cancel (hp.trans hq.symm)
  let d : Fin 3 → ℝ := p - q
  change crossProduct ω d = 0 ∧ ¬ LinearIndependent ℝ ![ω, d]
  have hcross : crossProduct ω d = 0 := by
    change crossProduct ω (p - q) = 0
    rw [map_sub, heq, sub_self]
  refine ⟨hcross, ?_⟩
  intro hli
  have hd : d ≠ 0 := by
    intro hz
    exact hpq (sub_eq_zero.mp hz)
  have hj : ∃ j : Fin 3, d j ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  obtain ⟨j, hj⟩ := hj
  have h0 : ω 1 * d 2 - ω 2 * d 1 = 0 := by
    simpa [crossProduct] using congrFun hcross 0
  have h1 : ω 2 * d 0 - ω 0 * d 2 = 0 := by
    simpa [crossProduct] using congrFun hcross 1
  have h2 : ω 0 * d 1 - ω 1 * d 0 = 0 := by
    simpa [crossProduct] using congrFun hcross 2
  have hm (i k : Fin 3) : d k * ω i + (-ω k) * d i = 0 := by
    have cases3 (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
      fin_cases a <;> decide
    rcases cases3 i with rfl | rfl | rfl <;>
      rcases cases3 k with rfl | rfl | rfl <;>
      first
      | ring1
      | linear_combination (norm := ring1) h0
      | linear_combination (norm := ring1) -h0
      | linear_combination (norm := ring1) h1
      | linear_combination (norm := ring1) -h1
      | linear_combination (norm := ring1) h2
      | linear_combination (norm := ring1) -h2
  let c : Fin 2 → ℝ := ![d j, -ω j]
  have hc : ∑ i, c i • (![ω, d] : Fin 2 → Fin 3 → ℝ) i = 0 := by
    funext i
    simpa [Fin.sum_univ_two, c, Pi.add_apply, Pi.smul_apply] using hm i j
  have hz := (Fintype.linearIndependent_iff.mp hli) c hc 0
  exact hj (by simpa [c] using hz)
