import OMAStatements.S_mo_288117
import Mathlib

namespace OMA_Helpers

lemma exists_sub {G : Type} [Group G] (H : Subgroup G)
    (h : ∃ f : H →* Multiplicative ℤ, Function.Surjective f) (n : ℕ) :
    ∃ K : Subgroup G, K ≤ H ∧ K.relIndex H = n := by
  obtain ⟨f, hf⟩ := h
  refine ⟨((AddSubgroup.toSubgroup (AddSubgroup.zmultiples (n : ℤ))).comap f).map H.subtype,
    Subgroup.map_subtype_le _, ?_⟩
  rw [Subgroup.relIndex, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective,
    Subgroup.index_comap_of_surjective _ hf, AddSubgroup.index_toSubgroup, Int.index_zmultiples]
  simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_288117.main := by
  intro G _ H1 H2 g1 g2 h1 h2 hf1 hf2 hc k hk
  obtain ⟨a, rfl⟩ : ∃ a, g1 = a + 2 := ⟨g1 - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, g2 = b + 2 := ⟨g2 - 2, by omega⟩
  obtain ⟨K1, hK1, i1⟩ := OMA_Helpers.exists_sub H1 hf1 (k * (b + 2 - 1))
  obtain ⟨K2, hK2, i2⟩ := OMA_Helpers.exists_sub H2 hf2 (k * (a + 2 - 1))
  have e1 : a + 2 - 1 = a + 1 := rfl
  have e2 : b + 2 - 1 = b + 1 := rfl
  refine ⟨K1, K2, hK1, hK2, i1, i2, ?_, ?_, ?_, ?_⟩
  · rw [i1]; ring
  · rw [i2]
  · rw [e1, e2]; nlinarith [Nat.zero_le (k * a), Nat.zero_le (k * b), Nat.zero_le (k * a * b)]
  · intro γ hγ
    have n1 : K1.relIndex H1 ≠ 0 := by rw [i1, e2]; positivity
    have n2 : K1.relIndex (H2.map (MulAut.conj γ).toMonoidHom) ≠ 0 := by
      rw [← hγ, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj γ).injective, i2, e1]
      positivity
    have l2 : K1 ≤ H2.map (MulAut.conj γ).toMonoidHom := hγ ▸ Subgroup.map_mono hK2
    exact hc γ ⟨fun h => n2 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_of_le_left _ hK1)),
      fun h => n1 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_of_le_left _ l2))⟩
