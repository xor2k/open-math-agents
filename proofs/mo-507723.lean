import OMAStatements.S_mo_507723

open OMA.S_mo_507723 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_507723.main := by
  intro m n k h
  let e := ZMod.chineseRemainder h
  have pair (x : ZMod (m * n)) :
      e x = (ZMod.castHom (dvd_mul_right m n) (ZMod m) x,
        ZMod.castHom (dvd_mul_left n m) (ZMod n) x) :=
    RingHom.congr_fun (Subsingleton.elim e.toRingHom
      ((ZMod.castHom (dvd_mul_right m n) (ZMod m)).prod
        (ZMod.castHom (dvd_mul_left n m) (ZMod n)))) x
  have joint {X Y : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n))}
      (hl : redL m n k X = redL m n k Y)
      (hr : redR m n k X = redR m n k Y) : X = Y := by
    ext i j
    apply e.injective
    rw [pair, pair]
    exact Prod.ext (congrArg (fun M => M i j) hl) (congrArg (fun M => M i j) hr)
  refine ⟨fun A B => ⟨Matrix.map_mul, Matrix.map_mul⟩, ?_, ?_⟩
  · intro A hA
    exact ⟨SymplecticGroup.map_mem hA (ZMod.castHom (dvd_mul_right m n) (ZMod m)),
      SymplecticGroup.map_mem hA (ZMod.castHom (dvd_mul_left n m) (ZMod n))⟩
  intro B hB C hC
  let A := Matrix.of fun i j => e.symm (B i j, C i j)
  have hl : redL m n k A = B := by
    ext i j
    exact congrArg Prod.fst ((pair _).symm.trans (e.apply_symm_apply (B i j, C i j)))
  have hr : redR m n k A = C := by
    ext i j
    exact congrArg Prod.snd ((pair _).symm.trans (e.apply_symm_apply (B i j, C i j)))
  refine ⟨A, ⟨?_, hl, hr⟩, fun X hx => joint (hx.2.1.trans hl.symm) (hx.2.2.trans hr.symm)⟩
  apply SymplecticGroup.mem_iff.mpr
  apply joint
  · unfold redL at hl ⊢
    rw [Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, hl]
    exact SymplecticGroup.mem_iff.mp hB
  · unfold redR at hr ⊢
    rw [Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, hr]
    exact SymplecticGroup.mem_iff.mp hC
