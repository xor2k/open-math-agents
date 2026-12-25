import OMAStatements.S_mo_277713

/-!
Source: https://mathoverflow.net/questions/277713
Credit: @Kay0k1

Exact criterion for vanishing of boundary H¹ from the four adjacent maps in the stated long exact sequence. No geometric computation of the maps.
-/

open OMA.S_mo_277713

theorem OMA.solution : type_of% @OMA.S_mo_277713.main := by
  intro A B C D E _ _ _ _ _ f g h k exB exC exD
  constructor
  · intro hc
    refine ⟨fun b => (exB b).mp (hc.elim _ _), ?_⟩
    intro x y he
    obtain ⟨c, eq⟩ := (exD (x-y)).mp (by rw [map_sub, he, sub_self])
    rw [hc.elim c 0, map_zero] at eq
    exact sub_eq_zero.mp eq.symm
  · rintro ⟨sur, inj⟩
    have hz (c : C) : c = 0 := by
      have hh : h c = 0 := inj (by rw [map_zero]; exact (exD _).mpr ⟨c, rfl⟩)
      obtain ⟨b, rfl⟩ := (exC c).mp hh
      exact (exB b).mpr (sur b)
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
