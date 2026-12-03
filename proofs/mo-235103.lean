import OMAStatements.S_mo_235103
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b hab hcont hfa
  constructor
  · intro hne t ht
    by_contra hle
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    have h0 : (0 : ℝ) ∈ Set.Icc (f t) (f a) := ⟨not_lt.mp hle, hfa.le⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.1 (hcont.mono hsub) h0
    exact hne c (hsub hc) hfc
  · intro hpos t ht
    exact (hpos t ht).ne'
