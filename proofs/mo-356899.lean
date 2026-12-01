import OMAStatements.S_mo_356899

open OMA.S_mo_356899

theorem OMA.solution : type_of% @OMA.S_mo_356899.main := by
  rintro ⟨e⟩
  have hdiag : (3 : Module.End ℤ (middlePullback ⧸ killedInBaerSum true)) = 0 := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (killedInBaerSum true).mkQ_surjective q
    change (3 : ℕ) • (killedInBaerSum true).mkQ x = 0
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change reduceThree ((3 : ℕ) • x.val.1) = 0 ∧ (3 : ℕ) • x.val.2 = 3 • x.val.1
    constructor
    · rw [map_nsmul, nsmul_eq_mul]
      change (3 : ZMod 3) * reduceThree x.val.1 = 0
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
    · have h : reduceThree x.val.1 = reduceThree x.val.2 := x.property
      have hval := congrArg ZMod.val h
      simp only [reduceThree, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] at hval
      apply ZMod.val_injective 9
      simp only [nsmul_eq_mul, ZMod.val_mul]
      change (3 * x.val.2.val) % 9 = (3 * x.val.1.val) % 9
      omega
  have hanti : (3 : Module.End ℤ (middlePullback ⧸ killedInBaerSum false)) ≠ 0 := by
    intro h
    let x : middlePullback := ⟨(1, 1), rfl⟩
    have hx := LinearMap.congr_fun h ((killedInBaerSum false).mkQ x)
    change (3 : ℕ) • (killedInBaerSum false).mkQ x = 0 at hx
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact (by decide : (3 : ZMod 9) ≠ -(3 : ZMod 9)) hx.2
  exact hanti (e.injective (by simpa only [map_ofNat, map_zero] using hdiag))
