import OMAStatements.S_mo_44966

open OMA.S_mo_44966

theorem OMA.solution : type_of% @OMA.S_mo_44966.main := by
  intro hAC k _ _ n d P f hAct hConn hRed x hx hOrb
  have hG : (P.baseChange f).groupPoints (RingHom.id (AlgebraicClosure k)) = P.groupPoints f := by
    ext g
    simp [Presentation.baseChange, Presentation.groupPoints, zeros]
  have hV : (P.baseChange f).varietyPoints (RingHom.id (AlgebraicClosure k)) = P.varietyPoints f := by
    ext y
    simp [Presentation.baseChange, Presentation.varietyPoints, zeros]
  have hA : (P.baseChange f).act (RingHom.id (AlgebraicClosure k)) = P.act f := by
    funext g y i
    simp [Presentation.baseChange, Presentation.act, MvPolynomial.eval₂_map]
  have hAct' : (P.baseChange f).IsAction (RingHom.id (AlgebraicClosure k)) := by
    exact
      { one_mem := by simpa [hG] using hAct.one_mem
        mul_mem := by simpa [hG] using hAct.mul_mem
        inv_mem := by simpa [hG] using hAct.inv_mem
        act_mem := by simpa [hG, hV, hA] using hAct.act_mem
        one_act := by simpa [hV, hA] using hAct.one_act
        mul_act := by simpa [hG, hV, hA] using hAct.mul_act }
  have hfx : f ∘ x ∈ (P.baseChange f).varietyPoints (RingHom.id (AlgebraicClosure k)) := by
    rw [hV]
    intro p hp
    change p.eval₂ f (fun i => f (x i)) = 0
    have h0 : p.eval₂ (RingHom.id k) x = 0 := hx p hp
    simpa [h0] using (MvPolynomial.hom_eval₂ p (RingHom.id k) f x).symm
  have hOrb' : zariskiClosed id ((P.baseChange f).orbit (RingHom.id (AlgebraicClosure k)) (f ∘ x)) := by
    simpa [Presentation.orbit, hG, hA] using hOrb
  have hRes := hAC (AlgebraicClosure k) n d (P.baseChange f) hAct'
    (by simpa [hG] using hConn) (by simpa [hG] using hRed) (f ∘ x) hfx hOrb'
  simpa [Presentation.stabilizer, hG, hA] using hRes
