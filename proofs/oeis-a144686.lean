import OMAStatements.S_oeis_a144686

open OMA.S_oeis_a144686

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a144686.main) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  let n := max N 3
  have hn : 3 ≤ n := le_max_right _ _
  obtain ⟨D, hD, _⟩ := (hN n (le_max_left _ _)).2
  obtain ⟨π, hπ⟩ := hD.1
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i < j := by
    change (0 : ℕ) < 1
    decide
  have hjk : j < k := by
    change (1 : ℕ) < 2
    decide
  have hab : π i ≠ π j := π.injective.ne hij.ne
  have hbc : π j ≠ π k := π.injective.ne hjk.ne
  have hac : π i ≠ π k := π.injective.ne (hij.trans hjk).ne
  have horder : π⁻¹ (π i) < π⁻¹ (π j) ∧ π⁻¹ (π j) < π⁻¹ (π k) := by
    simpa using And.intro hij hjk
  -- The three rotated predicates all hold for this single vote.
  exact hD.2.1 (π i) (π j) (π k) hab hbc hac
    ⟨π, hπ, π, hπ, π, hπ, Or.inl horder, Or.inr (Or.inr horder), Or.inr (Or.inl horder)⟩
