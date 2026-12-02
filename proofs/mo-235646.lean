import OMAStatements.S_mo_235646

open OMA.S_mo_235646

private theorem mem_ker_iff_double :
    ∀ x : ZMod 2 × ZMod 4, x ∈ reduceSecond.ker ↔
      ∃ y : ZMod 2 × ZMod 4, x = y + y := by
  decide

private theorem second_eq_zero_of_double_eq_zero :
    ∀ x : ZMod 2 × ZMod 4, x + x = 0 → (reduceSecond x).2 = 0 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_235646.main := by
  constructor
  · intro A B _ _ ψ
    exact ⟨(MulEquiv.refl A).prodCongr ψ, fun _ => rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨b, hb⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) x.2
    exact ⟨(x.1, b), Prod.ext rfl hb⟩
  · rw [AddSubgroup.characteristic_iff_le_comap]
    intro φ x hx
    obtain ⟨y, rfl⟩ := (mem_ker_iff_double x).mp hx
    change φ (y + y) ∈ reduceSecond.ker
    exact (mem_ker_iff_double _).mpr ⟨φ y, map_add φ y y⟩
  · rintro ⟨φ, hφ⟩
    let e : ZMod 2 × ZMod 4 := (1, 0)
    have he : e + e = 0 := by decide
    have hd : φ e + φ e = 0 := by rw [← map_add, he, map_zero]
    have hz := second_eq_zero_of_double_eq_zero (φ e) hd
    rw [hφ e] at hz
    exact (by decide : (1 : ZMod 2) ≠ 0) hz
