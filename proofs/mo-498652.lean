import OMAStatements.S_mo_498652

namespace OMA.S_mo_498652_Sol

open OMA.S_mo_498652

private def qIsoSymm {C : QLinCat} {X Y : C.Obj} (iso : QIso C X Y) : QIso C Y X where
  toFun := iso.invFun
  invFun := iso.toFun
  left_inv := iso.right_inv
  right_inv := iso.left_inv

private def qIsoTrans {C : QLinCat} {X Y Z : C.Obj}
    (iso1 : QIso C X Y) (iso2 : QIso C Y Z) : QIso C X Z where
  toFun := C.comp iso2.toFun iso1.toFun
  invFun := C.comp iso1.invFun iso2.invFun
  left_inv := by
    rw [C.comp_assoc, ← C.comp_assoc iso2.invFun iso2.toFun iso1.toFun,
      iso2.left_inv, C.id_comp, iso1.left_inv]
  right_inv := by
    rw [C.comp_assoc, ← C.comp_assoc iso1.toFun iso1.invFun iso2.invFun,
      iso1.right_inv, C.id_comp, iso2.right_inv]

private def qIsoMap {C D : QLinCat} (F : QLinFunctor C D) {X Y : C.Obj}
    (iso : QIso C X Y) : QIso D (F.obj X) (F.obj Y) where
  toFun := F.map iso.toFun
  invFun := F.map iso.invFun
  left_inv := by
    rw [← F.map_comp, iso.left_inv, F.map_id]
  right_inv := by
    rw [← F.map_comp, iso.right_inv, F.map_id]

private theorem part1 (Ck CL : QLinCat) (d : Nat) (T : TracePair Ck CL d)
    (hd : 1 ≤ d) (M : Ck.Obj) :
    IsDirectSummand Ck M (T.res.obj (T.bc.obj M)) ∧
    ∃ (e : Ck.Hom (T.res.obj (T.bc.obj M)) (T.res.obj (T.bc.obj M)))
      (s : Ck.Hom M (T.res.obj (T.bc.obj M)))
      (r : Ck.Hom (T.res.obj (T.bc.obj M)) M),
      Ck.comp e e = e ∧ Ck.comp r s = Ck.id M ∧ Ck.comp s r = e := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  let s := T.unit M
  let r := Ck.smul (d : ℚ)⁻¹ (T.trace M)
  let e := Ck.comp s r
  have hrs : Ck.comp r s = Ck.id M := by
    dsimp only [s, r]
    rw [Ck.comp_smul_left, T.trace_comp_unit, Ck.smul_mul, inv_mul_cancel₀ hd0, Ck.smul_one]
  have hee : Ck.comp e e = e := by
    dsimp only [e]
    rw [Ck.comp_assoc, ← Ck.comp_assoc r s r, hrs, Ck.id_comp]
  exact ⟨⟨s, r, hrs⟩, ⟨e, s, r, hee, hrs, rfl⟩⟩

private theorem part2 (C D : QLinCat) (F : QLinFunctor C D)
    (hFF : IsFullyFaithful F) :
    (∀ (X Y : C.Obj), Nonempty (QIso D (F.obj X) (F.obj Y)) → Nonempty (QIso C X Y)) ∧
    (∀ (X : C.Obj) (e : D.Hom (F.obj X) (F.obj X)),
      D.comp e e = e →
      ∃ eC : C.Hom X X,
        F.map eC = e ∧ C.comp eC eC = eC ∧
        ∀ eC' : C.Hom X X, F.map eC' = e → eC' = eC) := by
  rcases hFF with ⟨hfull, hfaith⟩
  refine ⟨?_, ?_⟩
  · intro X Y ⟨iso⟩
    rcases hfull iso.toFun with ⟨f, hf⟩
    rcases hfull iso.invFun with ⟨g, hg⟩
    refine ⟨⟨f, g, ?_, ?_⟩⟩
    · apply hfaith
      rw [F.map_comp, hg, hf, iso.left_inv, F.map_id]
    · apply hfaith
      rw [F.map_comp, hf, hg, iso.right_inv, F.map_id]
  · intro X e he
    rcases hfull e with ⟨eC, heC⟩
    refine ⟨eC, heC, ?_, ?_⟩
    · apply hfaith
      rw [F.map_comp, heC, he]
    · intro eC' heC'
      apply hfaith
      rw [heC', heC]

private theorem part3 (AVk AVL Motk MotL : QLinCat) (d : Nat)
    (h1k : QLinFunctor AVk Motk) (h1L : QLinFunctor AVL MotL)
    (T : TracePair Motk MotL d)
    (bcAV : QLinFunctor AVk AVL) (resAV : QLinFunctor AVL AVk)
    (hd : 1 ≤ d)
    (hIdemp : IsIdempotentComplete AVk)
    (hh1k : IsFullyFaithful h1k)
    (hh1L : IsFullyFaithful h1L)
    (hbc : ∀ X : AVk.Obj, Nonempty (QIso MotL (h1L.obj (bcAV.obj X)) (T.bc.obj (h1k.obj X))))
    (hres : ∀ A : AVL.Obj, Nonempty (QIso Motk (h1k.obj (resAV.obj A)) (T.res.obj (h1L.obj A))))
    (M : Motk.Obj) (A : AVL.Obj)
    (hMA : Nonempty (QIso MotL (T.bc.obj M) (h1L.obj A))) :
    IsDirectSummand Motk M (h1k.obj (resAV.obj A)) ∧
    ∃ A0 : AVk.Obj,
      Nonempty (QIso Motk (h1k.obj A0) M) ∧
      Nonempty (QIso AVL (bcAV.obj A0) A) := by
  rcases hMA with ⟨isoM⟩
  rcases hres A with ⟨isoResA⟩
  rcases (part1 Motk MotL d T hd M).1 with ⟨s0, r0, hrs0⟩
  let iso1 : QIso Motk (T.res.obj (T.bc.obj M)) (h1k.obj (resAV.obj A)) :=
    qIsoTrans (qIsoMap T.res isoM) (qIsoSymm isoResA)
  let s : Motk.Hom M (h1k.obj (resAV.obj A)) := Motk.comp iso1.toFun s0
  let r : Motk.Hom (h1k.obj (resAV.obj A)) M := Motk.comp r0 iso1.invFun
  have hrs : Motk.comp r s = Motk.id M := by
    dsimp only [r, s]
    rw [Motk.comp_assoc, ← Motk.comp_assoc iso1.invFun iso1.toFun s0,
      iso1.left_inv, Motk.id_comp, hrs0]
  refine ⟨⟨s, r, hrs⟩, ?_⟩
  let e := Motk.comp s r
  have hee : Motk.comp e e = e := by
    dsimp only [e]
    rw [Motk.comp_assoc, ← Motk.comp_assoc r s r, hrs, Motk.id_comp]
  rcases (part2 AVk Motk h1k hh1k).2 (resAV.obj A) e hee with ⟨eA, heA_map, heA_idemp, _⟩
  rcases hIdemp eA heA_idemp with ⟨A0, sA, rA, hrAsA, hsArA⟩
  let isoA0M : QIso Motk (h1k.obj A0) M :=
    { toFun := Motk.comp r (h1k.map sA)
      invFun := Motk.comp (h1k.map rA) s
      left_inv := by
        rw [Motk.comp_assoc, ← Motk.comp_assoc s r (h1k.map sA)]
        change Motk.comp (h1k.map rA) (Motk.comp e (h1k.map sA)) = Motk.id (h1k.obj A0)
        rw [← heA_map, ← h1k.map_comp, ← h1k.map_comp, ← hsArA,
          AVk.comp_assoc sA rA sA, hrAsA, AVk.comp_id, hrAsA, h1k.map_id]
      right_inv := by
        rw [Motk.comp_assoc, ← Motk.comp_assoc (h1k.map sA) (h1k.map rA) s,
          ← h1k.map_comp, hsArA, heA_map]
        change Motk.comp r (Motk.comp (Motk.comp s r) s) = Motk.id M
        rw [Motk.comp_assoc s r s, hrs, Motk.comp_id s, hrs] }
  rcases hbc A0 with ⟨isoBcA0⟩
  let isoL : QIso MotL (h1L.obj (bcAV.obj A0)) (h1L.obj A) :=
    qIsoTrans (qIsoTrans isoBcA0 (qIsoMap T.bc isoA0M)) isoM
  exact ⟨A0, ⟨isoA0M⟩, (part2 AVL MotL h1L hh1L).1 (bcAV.obj A0) A ⟨isoL⟩⟩

private theorem ratSum_go_diagVec (d : Nat) (v : ℚ) (k : Nat) (hk : k ≤ d) :
    ratSum.go d (diagVec d v) k hk = (k : ℚ) * v := by
  induction k with
  | zero => simp [ratSum.go]
  | succ k ih =>
    rw [ratSum.go, ih (Nat.le_of_succ_le hk), Nat.cast_succ, add_mul, one_mul, diagVec]

private theorem part4 (d : Nat) (hd : 1 ≤ d) :
    (∀ v : ℚ, avgTrace d (diagVec d v) = v) ∧
    (∀ f : Fin d → ℚ, diagVec d (avgTrace d (diagVec d (avgTrace d f))) = diagVec d (avgTrace d f)) := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have havg : ∀ v : ℚ, avgTrace d (diagVec d v) = v := by
    intro v
    dsimp only [avgTrace, ratSum]
    rw [ratSum_go_diagVec d v d (Nat.le_refl d), ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
  exact ⟨havg, fun f => congrArg (diagVec d) (havg (avgTrace d f))⟩

end OMA.S_mo_498652_Sol

theorem OMA.solution : type_of% @OMA.S_mo_498652.main :=
  ⟨OMA.S_mo_498652_Sol.part1, OMA.S_mo_498652_Sol.part2,
   OMA.S_mo_498652_Sol.part3, OMA.S_mo_498652_Sol.part4⟩
