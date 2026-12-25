import OMAStatements.S_mo_353618
import Mathlib

open OMA.S_mo_353618

theorem OMA.solution : type_of% @OMA.S_mo_353618.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Identity, composition, and monotonicity of k-connectedness
    intro k πA πB πC f g
    refine ⟨⟨fun _ _ => Function.bijective_id, Function.surjective_id⟩,
      fun ⟨hf1, hf2⟩ ⟨hg1, hg2⟩ => ⟨fun i hi => (hg1 i hi).comp (hf1 i hi), hg2.comp hf2⟩,
      fun l hl ⟨h1, h2⟩ => ⟨fun i hi => h1 i (lt_of_lt_of_le hi hl), ?_⟩⟩
    rcases eq_or_lt_of_le hl with rfl | hlt
    · exact h2
    · exact (h1 l hlt).2
  · -- (2) Long exact sequence criterion for 3-connectedness
    intro F A B _ _ _ ι f δ h1 h2 h3
    constructor
    · intro hF
      have hsurj : ∀ i ≤ 2, Function.Surjective (f (i + 1)) := by
        intro i hi b
        have h0 : δ i b = 0 := hF i hi (δ i b)
        exact (h2 i b).mp h0
      have hinj : ∀ i ≤ 2, Function.Injective (f i) := by
        intro i hi
        rw [injective_iff_map_eq_zero]
        intro a ha
        obtain ⟨x, hx⟩ := (h1 i a).mp ha
        rw [hF i hi x, map_zero] at hx
        exact hx.symm
      refine ⟨hinj 0 (by omega), fun i hi1 hi2 => ⟨hinj i hi2, ?_⟩, hsurj 2 le_rfl⟩
      cases i with
      | zero => omega
      | succ j => exact hsurj j (by omega)
    · intro i hsurj hinj x
      obtain ⟨b, hb⟩ := (h3 i x).mp (hinj (by rw [map_zero]; exact (h1 i (ι i x)).mpr ⟨x, rfl⟩))
      obtain ⟨a, ha⟩ := hsurj b
      rw [← ha, (h2 i (f (i + 1) a)).mpr ⟨a, rfl⟩] at hb
      exact hb.symm
  · -- (3) Quinn handle co-core dimensions
    intro j hj
    exact ⟨by omega, by omega⟩
