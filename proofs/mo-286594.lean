import OMAStatements.S_mo_286594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  let f : Finset (Fin n) → Finset (Fin n) := fun a => Finset.univ \ a
  have hf : Function.Injective f := by
    intro a b hab
    ext i
    have h1 : i ∈ f a ↔ i ∈ f b := by rw [hab]
    simp [f] at h1
    exact not_iff_not.mp h1
  let t : Finset (Finset (Fin n)) := s.image f
  have ht_card : t.card = s.card := Finset.card_image_of_injective s hf
  have h_not_disj : ¬ Disjoint s t := by
    intro hdisj
    have h1 : (s ∪ t).card = s.card + t.card := Finset.card_union_of_disjoint hdisj
    have h2 : (s ∪ t).card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ (s ∪ t)
    have h3 : Fintype.card (Finset (Fin n)) = 2 ^ n := by
      simp [Fintype.card_finset, Fintype.card_fin]
    omega
  rw [Finset.not_disjoint_iff] at h_not_disj
  rcases h_not_disj with ⟨b, hb_s, hb_t⟩
  rw [Finset.mem_image] at hb_t
  rcases hb_t with ⟨a, ha_s, rfl⟩
  refine ⟨a, ha_s, f a, hb_s, ?_⟩
  intro i
  simp [f]
