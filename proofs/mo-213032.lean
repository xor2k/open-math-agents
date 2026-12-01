import OMAStatements.S_mo_213032

open OMA.S_mo_213032

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_213032.main) := by
  intro h
  let G : SimpleGraph (Fin 3) := ⊤
  have hDegree : ∀ x, (Finset.univ.filter (G.Adj x)).card = 2 := by decide
  have hNear : ∀ x y, near G 1 x y = true := by decide
  have hFar : ∃ x y, near G 0 x y = false := ⟨0, 1, by decide⟩
  have hMoore : 3 = 1 + 2 * ∑ i ∈ Finset.range (0 + 1), (2 - 1)^i := by decide
  have hCover := (h 3 2 0 G hDegree hNear hFar hMoore 0).2.1
  have hSingleton : (ball G 0 0).card = 1 := by decide
  rw [hSingleton] at hCover
  exact (by decide : ¬ 3 ≤ 2 * 1) hCover
