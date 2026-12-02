import OMAStatements.S_mo_364934
import Mathlib

open Filter OMA.S_mo_364934 in
theorem OMA.solution : type_of% @OMA.S_mo_364934.main := by
  intro u hu
  have hpt : ∀ x y : ℕ → ℕ, point u x = point u y ↔ x =ᶠ[(u : Filter ℕ)] y := by
    intro x y
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  have hd1 : ∀ {α : Type} (x y : α), x = y → discreteDist x y = 0 := by
    intro α x y h; simp [discreteDist, h]
  have hd2 : ∀ {α : Type} (x y : α), x ≠ y → discreteDist x y = 1 := by
    intro α x y h; simp [discreteDist, h]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    by_cases h : x =ᶠ[(u : Filter ℕ)] y
    · have hp : point u x = point u y := (hpt x y).mpr h
      rw [hd1 _ _ hp]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h] with n hn
      rw [hd1 _ _ hn]
    · have hp : point u x ≠ point u y := fun e => h ((hpt x y).mp e)
      rw [hd2 _ _ hp]
      have h' : ∀ᶠ n in (u : Filter ℕ), x n ≠ y n := by
        have : ¬ ∀ᶠ n in (u : Filter ℕ), x n = y n := h
        exact Ultrafilter.eventually_not.mpr this
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h'] with n hn
      rw [hd2 _ _ hn]
  · intro a b
    by_cases h : a = b
    · subst h
      rw [hd1 _ _ rfl, hd1 _ _ rfl]
    · rw [hd2 _ _ h, hd2 _ _ ?_]
      intro e
      have := (hpt _ _).mp e
      obtain ⟨n, hn⟩ := (this).exists
      exact h hn
  · refine ⟨point u id, fun a => hd2 _ _ ?_⟩
    intro e
    have h := (hpt _ _).mp e
    have h1 : ∀ᶠ n in (u : Filter ℕ), n ≠ a := hu (Set.Finite.compl_mem_cofinite (Set.finite_singleton a))
    obtain ⟨n, hn1, hn2⟩ := (h.and h1).exists
    exact hn2 hn1
