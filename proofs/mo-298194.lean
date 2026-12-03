import OMAStatements.S_mo_298194
import Mathlib

open OMA.S_mo_298194
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_298194.main := by
  intro L instCL instMS μ instProb J instCount hSup hTop hm
  by_contra hnot
  have hnull : ∀ a : J, μ (Set.Ici (a : L))ᶜ = 0 := by
    intro a
    let s : Set L := Set.Ici (a : L)
    have hs : MeasurableSet s := hm (a : L) a.2
    have hnot_lt : ¬ μ s < 1 := fun hlt => hnot ⟨(a : L), ⟨a.2, hlt⟩⟩
    have hge : 1 ≤ μ s := not_lt.mp hnot_lt
    have hs_le : μ s ≤ 1 := calc
      μ s ≤ μ Set.univ := measure_mono (Set.subset_univ s)
      _ = 1 := measure_univ
    have hs_eq : μ s = 1 := le_antisymm hs_le hge
    have hsc_le : μ sᶜ ≤ 1 := calc
      μ sᶜ ≤ μ Set.univ := measure_mono (Set.subset_univ sᶜ)
      _ = 1 := measure_univ
    have hone_ne_top : (1 : ENNReal) ≠ ⊤ := by simp
    have hsc_ne_top : μ sᶜ ≠ ⊤ := by
      intro htop
      rw [htop] at hsc_le
      exact hone_ne_top (top_le_iff.mp hsc_le)
    have huniv : s ∪ sᶜ = Set.univ := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    have hadd : (1 : ENNReal) + μ sᶜ = 1 := calc
      (1 : ENNReal) + μ sᶜ = μ s + μ sᶜ := by rw [hs_eq]
      _ = μ (s ∪ sᶜ) := Eq.symm (measure_union disjoint_compl_right hs.compl)
      _ = μ Set.univ := by rw [huniv]
      _ = 1 := measure_univ
    have hreal : ENNReal.toReal ((1 : ENNReal) + μ sᶜ) = ENNReal.toReal 1 :=
      congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hone_ne_top hsc_ne_top] at hreal
    have htoReal_zero : ENNReal.toReal (μ sᶜ) = 0 := by linarith
    have hsc_zero : μ sᶜ = 0 := by
      rw [← ENNReal.ofReal_toReal hsc_ne_top, htoReal_zero]
      simp
    exact hsc_zero
  have hU : μ (⋃ a : J, (Set.Ici (a : L))ᶜ) = 0 := measure_iUnion_null hnull
  have hsub : (Set.univ : Set L) ⊆ ({⊤} : Set L) ∪ ⋃ a : J, (Set.Ici (a : L))ᶜ := by
    intro x _
    rw [Set.mem_union]
    by_cases hx : x = ⊤
    · exact Or.inl (Set.mem_singleton_iff.mpr hx)
    · refine Or.inr (Set.mem_iUnion.mpr ?_)
      by_contra hall
      have hle : ∀ a ∈ J, a ≤ x := by
        intro a ha
        by_contra hna
        exact hall ⟨⟨a, ha⟩, hna⟩
      have htop_le : (⊤ : L) ≤ x := by
        rw [← hSup]
        exact sSup_le hle
      exact hx (top_le_iff.mp htop_le)
  have h1 : (1 : ENNReal) ≤ 0 := calc
    (1 : ENNReal) = μ Set.univ := Eq.symm measure_univ
    _ ≤ μ (({⊤} : Set L) ∪ ⋃ a : J, (Set.Ici (a : L))ᶜ) := measure_mono hsub
    _ ≤ μ ({⊤} : Set L) + μ (⋃ a : J, (Set.Ici (a : L))ᶜ) := measure_union_le _ _
    _ = 0 + 0 := by rw [hTop, hU]
    _ = 0 := zero_add 0
  have h01 : (0 : ENNReal) ≤ 1 := by simp
  exact one_ne_zero (le_antisymm h1 h01)
