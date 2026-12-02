import OMAStatements.S_mo_133747
import Mathlib

namespace OMA.S_mo_133747

noncomputable def partitionMatroid {α β : Type*} [Finite α] (E : Set α) (f : α → β) :
    Matroid α :=
  (IndepMatroid.ofFinite (Set.toFinite E) (fun I => I ⊆ E ∧ Set.InjOn f I)
    ⟨Set.empty_subset _, Set.injOn_empty _⟩
    (fun _ _ hJ hIJ => ⟨hIJ.trans hJ.1, hJ.2.mono hIJ⟩)
    (fun I J hI hJ hcard => by
      have hIfin : I.Finite := Set.toFinite I
      have hIcard : (f '' I).ncard = I.ncard := Set.InjOn.ncard_image hI.2
      have hJcard : (f '' J).ncard = J.ncard := Set.InjOn.ncard_image hJ.2
      have hnot : ¬ (f '' J ⊆ f '' I) := by
        intro hsub
        have hle : (f '' J).ncard ≤ (f '' I).ncard :=
          Set.ncard_le_ncard hsub (hIfin.image f)
        omega
      rw [Set.not_subset] at hnot
      obtain ⟨y, ⟨e, heJ, rfl⟩, hyI⟩ := hnot
      have heI : e ∉ I := fun h => hyI ⟨e, h, rfl⟩
      refine ⟨e, heJ, heI, Set.insert_subset (hJ.1 heJ) hI.1, ?_⟩
      intro x hx y hy hxy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact absurd ⟨y, hy, hxy.symm⟩ hyI
      · exact absurd ⟨x, hx, hxy⟩ hyI
      · exact hI.2 hx hy hxy)
    (fun _ hI => hI.1)).matroid

theorem partitionMatroid_E {α β : Type*} [Finite α] (E : Set α) (f : α → β) :
    (partitionMatroid E f).E = E := rfl

theorem partitionMatroid_indep_iff {α β : Type*} [Finite α] (E : Set α) (f : α → β)
    (I : Set α) : (partitionMatroid E f).Indep I ↔ I ⊆ E ∧ Set.InjOn f I := by
  simp [partitionMatroid]

end OMA.S_mo_133747

theorem OMA.solution : type_of% @OMA.S_mo_133747.main := by
  intro n _ region allowed
  refine ⟨![OMA.S_mo_133747.partitionMatroid allowed Prod.fst,
            OMA.S_mo_133747.partitionMatroid allowed (fun e => (e.1.1, e.2)),
            OMA.S_mo_133747.partitionMatroid allowed (fun e => (e.1.2, e.2)),
            OMA.S_mo_133747.partitionMatroid allowed (fun e => (region e.1, e.2))], ?_, ?_⟩
  · intro j
    fin_cases j <;> rfl
  · intro I
    constructor
    · rintro ⟨hsurj, hind⟩
      have h0 := (OMA.S_mo_133747.partitionMatroid_indep_iff allowed Prod.fst I).mp (hind 0)
      have h1 := (OMA.S_mo_133747.partitionMatroid_indep_iff allowed
        (fun e : OMA.S_mo_133747.Entry n => (e.1.1, e.2)) I).mp (hind 1)
      have h2 := (OMA.S_mo_133747.partitionMatroid_indep_iff allowed
        (fun e : OMA.S_mo_133747.Entry n => (e.1.2, e.2)) I).mp (hind 2)
      have h3 := (OMA.S_mo_133747.partitionMatroid_indep_iff allowed
        (fun e : OMA.S_mo_133747.Entry n => (region e.1, e.2)) I).mp (hind 3)
      have hcell : ∀ c : OMA.S_mo_133747.Cell n, ∃ s : Fin n, (c, s) ∈ I := by
        intro c
        obtain ⟨⟨c', s⟩, hmem, hc⟩ := hsurj (Set.mem_univ c)
        dsimp at hc
        subst hc
        exact ⟨s, hmem⟩
      choose g hg using hcell
      refine ⟨g, ⟨fun c => h0.1 (hg c), ?_, ?_, ?_⟩, ?_⟩
      · intro c₁ c₂ h
        exact (Prod.ext_iff.mp (h1.2 (hg c₁) (hg c₂) h)).1
      · intro c₁ c₂ h
        exact (Prod.ext_iff.mp (h2.2 (hg c₁) (hg c₂) h)).1
      · intro c₁ c₂ h
        exact (Prod.ext_iff.mp (h3.2 (hg c₁) (hg c₂) h)).1
      · ext ⟨c, s⟩
        constructor
        · intro hmem
          have heq := h0.2 hmem (hg c) rfl
          exact ⟨c, heq.symm⟩
        · rintro ⟨c', h⟩
          rw [← h]
          exact hg c'
    · rintro ⟨g, ⟨hg_allowed, hg_row, hg_col, hg_reg⟩, rfl⟩
      refine ⟨fun c _ => ⟨(c, g c), Set.mem_range_self c, rfl⟩, fun j => ?_⟩
      fin_cases j <;> dsimp <;> rw [OMA.S_mo_133747.partitionMatroid_indep_iff]
      · refine ⟨?_, ?_⟩
        · rintro _ ⟨c, rfl⟩
          exact hg_allowed c
        · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ h
          dsimp at h
          subst h
          rfl
      · refine ⟨?_, ?_⟩
        · rintro _ ⟨c, rfl⟩
          exact hg_allowed c
        · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ h
          cases hg_row h
          rfl
      · refine ⟨?_, ?_⟩
        · rintro _ ⟨c, rfl⟩
          exact hg_allowed c
        · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ h
          cases hg_col h
          rfl
      · refine ⟨?_, ?_⟩
        · rintro _ ⟨c, rfl⟩
          exact hg_allowed c
        · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ h
          cases hg_reg h
          rfl
