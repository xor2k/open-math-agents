import OMAStatements.S_mo_369917

open scoped Pointwise

namespace OMA.S_mo_369917

private theorem swapFamilies {G : Type*} [Group G] {m n : ℕ} (h : P G m n) : P G n m := by
  obtain ⟨A, x, y, hnonempty, hdisjoint, hunion, hleft, hright⟩ := h
  let e := Equiv.sumComm (Fin n) (Fin m)
  refine ⟨A ∘ e, y, x, fun k => hnonempty (e k), ?_, ?_, hright, hleft⟩
  · intro a _ b _ hab
    exact hdisjoint (Set.mem_univ _) (Set.mem_univ _) (e.injective.ne hab)
  · rw [← hunion]
    exact e.surjective.iUnion_comp A

private theorem two_le_left {G : Type*} [Group G] {m n : ℕ} (h : P G m n) : 2 ≤ m := by
  obtain ⟨A, x, y, hnonempty, hdisjoint, _, hleft, hright⟩ := h
  have coverLeft (g : G) : ∃ i, g ∈ x i • A (Sum.inl i) := by
    apply Set.mem_iUnion.mp
    rw [hleft]
    exact Set.mem_univ _
  obtain ⟨i, _⟩ := coverLeft 1
  have hone : (1 : G) ∈ ⋃ j, y j • A (Sum.inr j) := by
    rw [hright]
    exact Set.mem_univ _
  obtain ⟨j, _⟩ := Set.mem_iUnion.mp hone
  obtain ⟨g, hg⟩ := hnonempty (Sum.inr j)
  by_contra! hsmall
  obtain ⟨i', hgi⟩ := coverLeft (x i • g)
  have heq : i' = i := by
    apply Fin.ext
    have hi := i.isLt
    have hi' := i'.isLt
    omega
  subst i'
  have hg' : g ∈ A (Sum.inl i) := by
    simpa only [Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul] using hgi
  have hsep : Disjoint (A (Sum.inl i)) (A (Sum.inr j)) :=
    hdisjoint (Set.mem_univ _) (Set.mem_univ _) (by simp)
  exact Set.disjoint_left.mp hsep hg' hg

end OMA.S_mo_369917

open OMA.S_mo_369917

theorem OMA.solution : type_of% @OMA.S_mo_369917.main := by
  intro G _ h
  obtain ⟨m, n, hsum, hP⟩ := h.1
  have hm := two_le_left hP
  have hn := two_le_left (swapFamilies hP)
  have hsizes : (m = 2 ∧ n = 5) ∨ (m = 3 ∧ n = 4) ∨
      (m = 4 ∧ n = 3) ∨ (m = 5 ∧ n = 2) := by omega
  rcases hsizes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hP
  · exact Or.inr hP
  · exact Or.inr (swapFamilies hP)
  · exact Or.inl (swapFamilies hP)
