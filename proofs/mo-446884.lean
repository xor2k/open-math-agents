import OMAStatements.S_mo_446884

namespace OMA.S_mo_446884.Helper

private theorem twistedK0_ext {X : SmallGroupoid} {A : AbGrp} {P : Twist X A}
    {s t : TwistedK0 X A P} (h : ∀ x, s.sec x = t.sec x) : s = t := by
  cases s
  cases t
  congr
  funext x
  exact h x

private def homotopySymm {X Y : SmallGroupoid} {f g : GrpdMap X Y}
    (H : Homotopy f g) : Homotopy g f where
  path x := Y.inv (H.path x)
  natural {x y} γ := by
    have e := congrArg
      (fun k => Y.comp (Y.inv (H.path y)) (Y.comp k (Y.inv (H.path x))))
      (H.natural γ).symm
    rw [← Y.comp_assoc (g.map γ), Y.comp_inv, Y.comp_id,
        ← Y.comp_assoc (H.path y), Y.comp_assoc (Y.inv (H.path y)) (H.path y),
        Y.inv_comp, Y.id_comp] at e
    exact e

private theorem transport_pullback {X Y : SmallGroupoid} {A : AbGrp}
    {f g : GrpdMap X Y} (H : Homotopy f g) (P : Twist Y A)
    (s : TwistedK0 Y A P) :
    transportK0 (homotopyTransport H P) (pullbackK0 f P s) = pullbackK0 g P s :=
  twistedK0_ext fun x => s.flat (H.path x)

private def loopHomotopy : Homotopy basepointMap basepointMap where
  path _ := (1 : Int)
  natural _ := rfl

private def oneSection :
    TwistedK0 pointGrpd intAbGrp (pullbackTwist basepointMap mobiusTwist) where
  sec _ := (1 : Int)
  flat _ := rfl

private theorem loop_ne_refl :
    transportK0 (homotopyTransport (Homotopy.refl basepointMap) mobiusTwist) oneSection ≠
    transportK0 (homotopyTransport loopHomotopy mobiusTwist) oneSection := by
  intro h
  have hx := congrArg (fun t => t.sec ()) h
  change (1 : Int) = -1 at hx
  exact absurd hx (by decide)

end OMA.S_mo_446884.Helper

open OMA.S_mo_446884 OMA.S_mo_446884.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_446884.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y A f g P H
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact twistedK0_ext fun x => (P.act (H.path x)).map_zero
    · intro s t
      exact twistedK0_ext fun x => (P.act (H.path x)).map_add (s.sec x) (t.sec x)
    · refine ⟨transportK0 (homotopyTransport (homotopySymm H) P), ?_, ?_⟩
      · intro s
        refine twistedK0_ext fun x => ?_
        change (P.act (Y.inv (H.path x))).toFun ((P.act (H.path x)).toFun (s.sec x)) = s.sec x
        rw [← P.act_comp, Y.inv_comp, P.act_id]
      · intro t
        refine twistedK0_ext fun x => ?_
        change (P.act (H.path x)).toFun ((P.act (Y.inv (H.path x))).toFun (t.sec x)) = t.sec x
        rw [← P.act_comp, Y.comp_inv, P.act_id]
    · intro s
      exact transport_pullback H P s
  · intro X Y A f g h P H₁ H₂
    refine ⟨?_, ?_⟩
    · intro s
      exact twistedK0_ext fun x => P.act_id (f.obj x) (s.sec x)
    · intro s
      exact twistedK0_ext fun x => P.act_comp (H₂.path x) (H₁.path x) (s.sec x)
  · intro X Y A f g P H₁ H₂
    refine ⟨?_, ?_⟩
    · intro s
      rw [transport_pullback H₁ P s, transport_pullback H₂ P s]
    · constructor
      · intro h s x
        have hx := congrArg (fun t => t.sec x) (h s)
        change (P.act (H₁.path x)).toFun (s.sec x) =
               (P.act (H₂.path x)).toFun (s.sec x) at hx
        rw [P.act_comp, hx, ← P.act_comp, Y.inv_comp, P.act_id]
      · intro h s
        refine twistedK0_ext fun x => ?_
        have hx := congrArg (P.act (H₂.path x)).toFun (h s x)
        rw [← P.act_comp, Y.comp_assoc, Y.comp_inv, Y.id_comp] at hx
        exact hx
  · refine ⟨?_, ?_, ?_⟩
    · exact ⟨Homotopy.refl basepointMap, loopHomotopy, oneSection, loop_ne_refl⟩
    · rintro ⟨ψ, hψ⟩
      exact loop_ne_refl ((hψ (Homotopy.refl basepointMap) oneSection).symm.trans
        (hψ loopHomotopy oneSection))
    · intro s
      let a : Int := s.sec ()
      have h := s.flat (x := ()) (y := ()) (1 : Int)
      change -a = a at h
      change a = 0
      omega
  · intro X Y A f g P H₁ H₂ hcond s
    refine twistedK0_ext fun x => ?_
    change (P.act (H₁.path x)).toFun (s.sec x) = (P.act (H₂.path x)).toFun (s.sec x)
    rcases hcond with hSC | htriv
    · rw [hSC (H₁.path x) (H₂.path x)]
    · obtain ⟨φ⟩ := htriv
      have h1 := congrArg (φ.iso (g.obj x)).invFun (φ.natural (H₁.path x) (s.sec x))
      have h2 := congrArg (φ.iso (g.obj x)).invFun (φ.natural (H₂.path x) (s.sec x))
      rw [(φ.iso (g.obj x)).left_inv] at h1 h2
      exact h1.trans h2.symm
