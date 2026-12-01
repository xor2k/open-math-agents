import OMAStatements.S_arxiv_2512_23478

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_23478.main := by
  classical
  intro V _ _ _ roots S hS α _ hα hcover
  let C : Set (Submodule ℂ V) := {P | P ∈ S ∧ α ∈ P}
  have hchain : IsChain (· ≤ ·) C := by
    intro P hP Q hQ hne
    by_contra h
    have hPQ : ¬ P ≤ Q := fun hle => h (Or.inl hle)
    have hQP : ¬ Q ≤ P := fun hle => h (Or.inr hle)
    have hsub : ({P, Q} : Finset (Submodule ℂ V)) ⊆ S := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact hP.1
      · exact hQ.1
    have hindep := (hS {P, Q} hsub (by
      intro A hA B hB hAB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact (hAB rfl).elim
      · exact ⟨hPQ, hQP⟩
      · exact ⟨hQP, hPQ⟩
      · exact (hAB rfl).elim)).1
    have hdisjoint : Disjoint P Q := (Finset.supIndep_pair hne).mp hindep
    exact hα (Submodule.disjoint_def.mp hdisjoint α hP.2 hQ.2)
  have hfinite : C.Finite := S.finite_toSet.subset fun _ hP => hP.1
  have hnonempty : C.Nonempty := by
    obtain ⟨P, hPS, hPα⟩ := hcover
    exact ⟨P, hPS, hPα⟩
  obtain ⟨P, hP⟩ := hfinite.exists_minimal hnonempty
  have hleast : IsLeast C P := by
    refine ⟨hP.prop, ?_⟩
    intro Q hQ
    exact (hchain.total hP.prop hQ).elim id (hP.le_of_le hQ)
  exact ⟨hchain, P, hleast, fun _ hQ => hQ.unique hleast⟩
