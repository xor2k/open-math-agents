import OMAStatements.S_mo_295000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295000.main := by
  constructor
  · intro PicS CHX H2S H2X _ _ _ _ clS clX p pH hcomm
    have hle : clS.ker.map p ≤ clX.ker := by
      rintro _ ⟨x, hx, rfl⟩
      change clX (p x) = 0
      rw [hcomm x, show clS x = 0 from hx, map_zero]
    refine ⟨hle, fun hsurj hinj ↦ le_antisymm hle ?_⟩
    intro γ hγ
    obtain ⟨x, rfl⟩ := hsurj γ
    refine ⟨x, ?_, rfl⟩
    change clS x = 0
    apply hinj
    rw [← hcomm x, show clX (p x) = 0 from hγ, map_zero]
  · refine ⟨AddMonoidHom.id ℤ, 0, AddMonoidHom.id ℤ, 0, fun _ ↦ rfl,
      Function.surjective_id, rfl, ?_⟩
    rintro ⟨x, hx, hx1⟩
    have hx0 : x = 0 := hx
    have h10 : (0 : ℤ) = 1 := hx0 ▸ hx1
    omega
