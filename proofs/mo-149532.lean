import OMAStatements.S_mo_149532
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Order.WellFounded

theorem OMA.solution : type_of% @OMA.S_mo_149532.main := by
  classical
  intro Ω inst
  have pick : ∀ S : Set Ω, ∃ x : Ω, S.Nonempty →
      x ∈ S ∧ ∀ y ∈ S, ¬ WellOrderingRel y x := by
    intro S
    by_cases h : S.Nonempty
    · obtain ⟨x, hx, hm⟩ := WellOrderingRel.isWellOrder.wf.has_min S h
      exact ⟨x, fun _ => ⟨hx, hm⟩⟩
    · exact ⟨Classical.choice inst, fun hs => (h hs).elim⟩
  let f (S : Set Ω) := Classical.choose (pick S)
  have hf (S : Set Ω) (h : S.Nonempty) :
      f S ∈ S ∧ ∀ y ∈ S, ¬ WellOrderingRel y (f S) :=
    Classical.choose_spec (pick S) h
  refine ⟨fun X S => if f S ∈ X then 1 else 0, ?_, ?_⟩
  · intro A hA
    refine ⟨?_, by simp, by simp [(hf A hA).1], by simp, ?_⟩
    · intro X
      by_cases h : f A ∈ X <;> simp [h]
    · intro X Y hd
      by_cases hx : f A ∈ X
      · have hy : f A ∉ Y := fun hy => Set.disjoint_left.mp hd hx hy
        simp [hx, hy]
      · simp [hx]
  · intro A B C hAB hBC hB hC
    by_cases hc : f C ∈ B
    · have he : f B = f C := by
        rcases trichotomous_of WellOrderingRel (f B) (f C) with h | h | h
        · exact ((hf C hC).2 _ (hBC (hf B hB).1) h).elim
        · exact h
        · exact ((hf B hB).2 _ hc h).elim
      simp [he, hc]
    · have ha : f C ∉ A := fun h => hc (hAB h)
      simp [hc, ha]
