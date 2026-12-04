import OMAStatements.S_mo_409999

open OMA.S_mo_409999
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_409999.main := by
  intro k hk C hC hA hL G hG hgen hendo χ hχ
  refine ⟨G, hG, ?_⟩
  intro z
  obtain ⟨a, ha⟩ := hendo (z.app G)
  have hz : z = scalar a := by
    ext X
    change z.app X = a • 𝟙 X
    apply hgen X X
    intro h
    calc
      h ≫ z.app X = z.app G ≫ h := z.naturality h
      _ = h ≫ (a • 𝟙 X) := by rw [ha]; simp
  calc
    z.app G = a • 𝟙 G := ha
    _ = χ z • 𝟙 G := by rw [hz, hχ]
