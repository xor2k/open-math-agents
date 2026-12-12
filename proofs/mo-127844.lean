import OMAStatements.S_mo_127844
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Quot
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

open OMA.S_mo_127844

namespace OMA127844

private theorem bij_ext {A : Type} {a b : Bijection A A} (h : a.toFun = b.toFun) : a = b := by
  have hi : a.invFun = b.invFun := by
    funext x
    apply (Function.LeftInverse.injective a.left_inv)
    rw [a.right_inv, h, b.right_inv]
  cases a
  cases b
  cases h
  cases hi
  rfl

private theorem gb_ext {G : Groupoid} {a b : GroupoidBisection G}
    (h : a.sectionMap = b.sectionMap) : a = b := by
  have ht : a.tgtBijection = b.tgtBijection := bij_ext (funext fun x => by
    rw [← a.tgt_eq, ← b.tgt_eq, h])
  cases a
  cases b
  cases h
  cases ht
  rfl

private theorem leftUnit (G : Groupoid) (f : G.Arr) (x : G.Obj) (h : G.tgt f = x) :
    G.comp (G.unit x) f ((G.src_unit x).trans h.symm) = f := by
  subst x
  exact G.comp_unit_left f

private theorem rightUnit (G : Groupoid) (f : G.Arr) (x : G.Obj) (h : G.src f = x) :
    G.comp f (G.unit x) (h.trans (G.tgt_unit x).symm) = f := by
  subst x
  exact G.comp_unit_right f

private theorem invLeft (G : Groupoid) (f : G.Obj → G.Arr) (y x : G.Obj) (e : y = x)
    (h : G.src (G.inv (f y)) = G.tgt (f x)) :
    G.comp (G.inv (f y)) (f x) h = G.unit (G.src (f x)) := by
  subst y
  exact G.comp_inv_left _

private def classicalGroup (G : Groupoid) : GroupStruct (GroupoidBisection G) where
  mul := groupoidBisMul G
  one := groupoidBisOne G
  inv := groupoidBisInv G
  mul_assoc a b c := gb_ext (funext fun x => G.comp_assoc _ _ _ _ _)
  one_mul a := gb_ext (funext fun x => leftUnit G _ _ (a.tgt_eq x))
  mul_one a := gb_ext (funext fun x => rightUnit G _ _ (a.src_eq x))
  mul_left_inv a := gb_ext (funext fun x => by
    change G.comp (G.inv (a.sectionMap (a.tgtBijection.invFun (a.tgtBijection.toFun x))))
      (a.sectionMap x) _ = G.unit x
    exact (invLeft G a.sectionMap _ _ (a.tgtBijection.left_inv x) _).trans
      (congrArg G.unit (a.src_eq x)))
  mul_right_inv a := gb_ext (funext fun x => by
    change G.comp (a.sectionMap (a.tgtBijection.invFun x))
      (G.inv (a.sectionMap (a.tgtBijection.invFun x))) _ = G.unit x
    exact (G.comp_inv_right _).trans (congrArg G.unit
      ((a.tgt_eq _).trans (a.tgtBijection.right_inv x))))

private abbrev d {X : SimplicialSet} {n : Nat} (i : Fin (n+2)) (v : X.obj (n+1)) :=
  X.face n i v

private abbrev vId (X : SimplicialSet) (x : X.obj 0) := X.degen 0 0 x

private def Tri (X : SimplicialSet) (a b c : X.obj 1) : Prop :=
  ∃ t : X.obj 2, d (X := X) 2 t = a ∧ d (X := X) 0 t = b ∧ d (X := X) 1 t = c

private theorem facePair {X : SimplicialSet} {n : Nat} (t : X.obj (n+2))
    (i j : Fin (n+2)) (h : i.val ≤ j.val) :
    d (X := X) i (d (X := X) j.succ t) =
      d (X := X) j (d (X := X) i.castSucc t) :=
  X.face_face n i j h t

private theorem triSrc {X : SimplicialSet} {a b c : X.obj 1} (h : Tri X a b c) :
    d (X := X) 1 c = d (X := X) 1 a := by
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  exact (facePair t 1 1 (by decide)).symm

private theorem triTgt {X : SimplicialSet} {a b c : X.obj 1} (h : Tri X a b c) :
    d (X := X) 0 c = d (X := X) 0 b := by
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  exact facePair t 0 0 (by decide)

private theorem triMid {X : SimplicialSet} {a b c : X.obj 1} (h : Tri X a b c) :
    d (X := X) 0 a = d (X := X) 1 b := by
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  exact facePair t 0 1 (by decide)

private theorem triIdFirst (X : SimplicialSet) (a : X.obj 1) :
    Tri X (vId X (d (X := X) 1 a)) a a :=
  ⟨X.degen 1 0 a, X.face_degen_gt 0 0 0 (by decide) a,
    X.face_degen_eq_left 1 0 a, X.face_degen_eq_right 1 0 a⟩

private theorem triIdLast (X : SimplicialSet) (a : X.obj 1) :
    Tri X a (vId X (d (X := X) 0 a)) a :=
  ⟨X.degen 1 1 a, X.face_degen_eq_right 1 1 a,
    X.face_degen_lt 0 0 0 (by decide) a, X.face_degen_eq_left 1 1 a⟩

private def triFill1 (X : KanComplex) (a b : X.obj 1)
    (e : d (X := X.toSimplicialSet) 0 a = d (X := X.toSimplicialSet) 1 b) :
    {c : X.obj 1 // Tri X.toSimplicialSet a b c} := by
  let F : Fin 3 → X.obj 1 := fun i => if i = 2 then a else b
  let H : Horn X.toSimplicialSet 1 1 :=
    ⟨fun i _ => F i, by
      intro i j hij hi hj
      fin_cases i <;> fin_cases j <;> first | contradiction | exact e⟩
  let T := X.fill 1 1 H
  exact ⟨d (X := X.toSimplicialSet) 1 T.simplex, T.simplex, T.fills 2 (by decide),
    T.fills 0 (by decide), rfl⟩

private def triFill0 (X : KanComplex) (a c : X.obj 1)
    (e : d (X := X.toSimplicialSet) 1 a = d (X := X.toSimplicialSet) 1 c) :
    {b : X.obj 1 // Tri X.toSimplicialSet a b c} := by
  let F : Fin 3 → X.obj 1 := fun i => if i = 2 then a else c
  let H : Horn X.toSimplicialSet 1 0 :=
    ⟨fun i _ => F i, by
      intro i j hij hi hj
      fin_cases i <;> fin_cases j <;> first | contradiction | exact e⟩
  let T := X.fill 1 0 H
  exact ⟨d (X := X.toSimplicialSet) 0 T.simplex, T.simplex, T.fills 2 (by decide),
    rfl, T.fills 1 (by decide)⟩

private theorem tetra0 (X : KanComplex) {a b c d e f : X.obj 1}
    (h1 : Tri X.toSimplicialSet d c f)
    (h2 : Tri X.toSimplicialSet a e f)
    (h3 : Tri X.toSimplicialSet a b d) :
    Tri X.toSimplicialSet b c e := by
  obtain ⟨t1, p1, q1, r1⟩ := h1
  obtain ⟨t2, p2, q2, r2⟩ := h2
  obtain ⟨t3, p3, q3, r3⟩ := h3
  let F : Fin 4 → X.obj 2 := fun i =>
    if i = 1 then t1 else if i = 2 then t2 else t3
  let H : Horn X.toSimplicialSet 2 0 :=
    ⟨fun i _ => F i, by
      intro i j hij hi hj
      fin_cases i <;> fin_cases j <;> first | contradiction | skip
      all_goals first
        | exact r2.trans r1.symm
        | exact r3.trans p1.symm
        | exact p3.trans p2.symm⟩
  let T := X.fill 2 0 H
  have E1 : X.face 2 1 T.simplex = t1 := T.fills 1 (by decide)
  have E2 : X.face 2 2 T.simplex = t2 := T.fills 2 (by decide)
  have E3 : X.face 2 3 T.simplex = t3 := T.fills 3 (by decide)
  refine ⟨X.face 2 0 T.simplex, ?_, ?_, ?_⟩
  · have H' : X.face 1 0 (X.face 2 3 T.simplex) =
        X.face 1 2 (X.face 2 0 T.simplex) := facePair T.simplex 0 2 (by decide)
    exact H'.symm.trans ((congrArg (X.face 1 0) E3).trans q3)
  · have H' : X.face 1 0 (X.face 2 1 T.simplex) =
        X.face 1 0 (X.face 2 0 T.simplex) := facePair T.simplex 0 0 (by decide)
    exact H'.symm.trans ((congrArg (X.face 1 0) E1).trans q1)
  · have H' : X.face 1 0 (X.face 2 2 T.simplex) =
        X.face 1 1 (X.face 2 0 T.simplex) := facePair T.simplex 0 1 (by decide)
    exact H'.symm.trans ((congrArg (X.face 1 0) E2).trans q2)

private theorem tetra1 (X : KanComplex) {a b c d e f : X.obj 1}
    (h0 : Tri X.toSimplicialSet b c e)
    (h2 : Tri X.toSimplicialSet a e f)
    (h3 : Tri X.toSimplicialSet a b d) :
    Tri X.toSimplicialSet d c f := by
  obtain ⟨t0, p0, q0, r0⟩ := h0
  obtain ⟨t2, p2, q2, r2⟩ := h2
  obtain ⟨t3, p3, q3, r3⟩ := h3
  let F : Fin 4 → X.obj 2 := fun i =>
    if i = 0 then t0 else if i = 2 then t2 else t3
  let H : Horn X.toSimplicialSet 2 1 :=
    ⟨fun i _ => F i, by
      intro i j hij hi hj
      fin_cases i <;> fin_cases j <;> first | contradiction | skip
      all_goals first
        | exact q2.trans r0.symm
        | exact q3.trans p0.symm
        | exact p3.trans p2.symm⟩
  let T := X.fill 2 1 H
  have E0 : X.face 2 0 T.simplex = t0 := T.fills 0 (by decide)
  have E2 : X.face 2 2 T.simplex = t2 := T.fills 2 (by decide)
  have E3 : X.face 2 3 T.simplex = t3 := T.fills 3 (by decide)
  refine ⟨X.face 2 1 T.simplex, ?_, ?_, ?_⟩
  · have H' : X.face 1 1 (X.face 2 3 T.simplex) =
        X.face 1 2 (X.face 2 1 T.simplex) := facePair T.simplex 1 2 (by decide)
    exact H'.symm.trans ((congrArg (X.face 1 1) E3).trans r3)
  · have H' : X.face 1 0 (X.face 2 1 T.simplex) =
        X.face 1 0 (X.face 2 0 T.simplex) := facePair T.simplex 0 0 (by decide)
    exact H'.trans ((congrArg (X.face 1 0) E0).trans q0)
  · have H' : X.face 1 1 (X.face 2 2 T.simplex) =
        X.face 1 1 (X.face 2 1 T.simplex) := facePair T.simplex 1 1 (by decide)
    exact H'.symm.trans ((congrArg (X.face 1 1) E2).trans r2)

private theorem tetra2 (X : KanComplex) {a b c d e f : X.obj 1}
    (h0 : Tri X.toSimplicialSet b c e)
    (h1 : Tri X.toSimplicialSet d c f)
    (h3 : Tri X.toSimplicialSet a b d) :
    Tri X.toSimplicialSet a e f := by
  obtain ⟨t0, p0, q0, r0⟩ := h0
  obtain ⟨t1, p1, q1, r1⟩ := h1
  obtain ⟨t3, p3, q3, r3⟩ := h3
  let F : Fin 4 → X.obj 2 := fun i =>
    if i = 0 then t0 else if i = 1 then t1 else t3
  let H : Horn X.toSimplicialSet 2 2 :=
    ⟨fun i _ => F i, by
      intro i j hij hi hj
      fin_cases i <;> fin_cases j <;> first | contradiction | skip
      all_goals first
        | exact q1.trans q0.symm
        | exact q3.trans p0.symm
        | exact r3.trans p1.symm⟩
  let T := X.fill 2 2 H
  have E0 : X.face 2 0 T.simplex = t0 := T.fills 0 (by decide)
  have E1 : X.face 2 1 T.simplex = t1 := T.fills 1 (by decide)
  have E3 : X.face 2 3 T.simplex = t3 := T.fills 3 (by decide)
  refine ⟨X.face 2 2 T.simplex, ?_, ?_, ?_⟩
  · have H' : X.face 1 2 (X.face 2 3 T.simplex) =
        X.face 1 2 (X.face 2 2 T.simplex) := facePair T.simplex 2 2 (by decide)
    exact H'.symm.trans ((congrArg (X.face 1 2) E3).trans p3)
  · have H' : X.face 1 0 (X.face 2 2 T.simplex) =
        X.face 1 1 (X.face 2 0 T.simplex) := facePair T.simplex 0 1 (by decide)
    exact H'.trans ((congrArg (X.face 1 1) E0).trans r0)
  · have H' : X.face 1 1 (X.face 2 2 T.simplex) =
        X.face 1 1 (X.face 2 1 T.simplex) := facePair T.simplex 1 1 (by decide)
    exact H'.trans ((congrArg (X.face 1 1) E1).trans r1)

private theorem bsrc {X : SimplicialSet} (a : KanBisection X) (x : X.obj 0) :
    d (X := X) 1 (a.sectionMap x) = x := a.src_eq x

private theorem btgt {X : SimplicialSet} (a : KanBisection X) (x : X.obj 0) :
    d (X := X) 0 (a.sectionMap x) = a.tgtBijection.toFun x := a.tgt_eq x

private theorem idSrc (X : SimplicialSet) (x : X.obj 0) : d (X := X) 1 (vId X x) = x :=
  X.face_degen_eq_right 0 0 x

private theorem htri {X : SimplicialSet} {a b : KanBisection X} (x : X.obj 0) :
    (∃ t : X.obj 2, X.face 1 2 t = vId X x ∧ X.face 1 1 t = a.sectionMap x ∧
      X.face 1 0 t = b.sectionMap x) ↔ Tri X (vId X x) (b.sectionMap x) (a.sectionMap x) := by
  constructor <;> rintro ⟨t, p, q, r⟩ <;> exact ⟨t, p, r, q⟩

private theorem bisRefl {X : SimplicialSet} (a : KanBisection X) : BisHomotopic X a a :=
  fun x => (htri x).mpr (by simpa only [bsrc] using triIdFirst X (a.sectionMap x))

private theorem bisSymm {X : KanComplex} {a b : KanBisection X.toSimplicialSet}
    (h : BisHomotopic X.toSimplicialSet a b) : BisHomotopic X.toSimplicialSet b a := by
  intro x
  apply (htri x).mpr
  exact tetra2 X ((htri x).mp (h x)) ((htri x).mp (bisRefl b x))
    (by simpa only [idSrc] using triIdFirst X.toSimplicialSet (vId X.toSimplicialSet x))

private theorem bisTrans {X : KanComplex} {a b c : KanBisection X.toSimplicialSet}
    (h : BisHomotopic X.toSimplicialSet a b) (j : BisHomotopic X.toSimplicialSet b c) :
    BisHomotopic X.toSimplicialSet a c := by
  intro x
  apply (htri x).mpr
  exact tetra1 X ((htri x).mp (j x)) ((htri x).mp (h x))
    (by simpa only [idSrc] using triIdFirst X.toSimplicialSet (vId X.toSimplicialSet x))

private theorem bisTarget {X : SimplicialSet} {a b : KanBisection X}
    (h : BisHomotopic X a b) : a.tgtBijection = b.tgtBijection :=
  bij_ext (funext fun x => (a.tgt_eq x).symm.trans ((triTgt ((htri x).mp (h x))).trans (b.tgt_eq x)))

private def bisMul (X : KanComplex) (a b : KanBisection X.toSimplicialSet) :
    KanBisection X.toSimplicialSet :=
  let c := fun x => triFill1 X (b.sectionMap x) (a.sectionMap (b.tgtBijection.toFun x))
    ((b.tgt_eq x).trans (a.src_eq _).symm)
  { sectionMap := fun x => (c x).val
    src_eq := fun x => (triSrc (c x).property).trans (b.src_eq x)
    tgtBijection := (autGroupStruct (X.obj 0)).mul a.tgtBijection b.tgtBijection
    tgt_eq := fun x => (triTgt (c x).property).trans (a.tgt_eq _) }

private theorem bisMul_comp (X : KanComplex) (a b : KanBisection X.toSimplicialSet) :
    IsComposite X.toSimplicialSet a b (bisMul X a b) :=
  fun x => (triFill1 X _ _ ((b.tgt_eq x).trans (a.src_eq _).symm)).property

private theorem bisCongr {X : KanComplex} {a a' b b' c c' : KanBisection X.toSimplicialSet}
    (ha : BisHomotopic X.toSimplicialSet a a') (hb : BisHomotopic X.toSimplicialSet b b')
    (hc : IsComposite X.toSimplicialSet a b c) (hc' : IsComposite X.toSimplicialSet a' b' c') :
    BisHomotopic X.toSimplicialSet c c' := by
  intro x
  apply (htri x).mpr
  have H := (htri (b.tgtBijection.toFun x)).mp (ha (b.tgtBijection.toFun x))
  have old := hc x
  have new := hc' x
  rw [← bisTarget hb] at new
  have unit := triIdLast X.toSimplicialSet (b.sectionMap x)
  rw [btgt] at unit
  exact tetra2 X new (tetra1 X H old unit) ((htri x).mp (hb x))

private def bisInv (X : KanComplex) (a : KanBisection X.toSimplicialSet) :
    KanBisection X.toSimplicialSet :=
  let c := fun x => triFill0 X (a.sectionMap (a.tgtBijection.invFun x))
    (vId X.toSimplicialSet (a.tgtBijection.invFun x))
    ((a.src_eq _).trans (X.face_degen_eq_right 0 0 _).symm)
  { sectionMap := fun x => (c x).val
    src_eq := fun x => (triMid (c x).property).symm.trans
      ((a.tgt_eq _).trans (a.tgtBijection.right_inv x))
    tgtBijection := (autGroupStruct (X.obj 0)).inv a.tgtBijection
    tgt_eq := fun x => (triTgt (c x).property).symm.trans (X.face_degen_eq_left 0 0 _) }

private theorem bisInv_comp (X : KanComplex) (a : KanBisection X.toSimplicialSet) :
    IsComposite X.toSimplicialSet (bisInv X a) a (kanBisOne X.toSimplicialSet) := by
  intro x
  have H := (triFill0 X (a.sectionMap (a.tgtBijection.invFun (a.tgtBijection.toFun x)))
    (vId X.toSimplicialSet (a.tgtBijection.invFun (a.tgtBijection.toFun x)))
    ((a.src_eq _).trans (X.face_degen_eq_right 0 0 _).symm)).property
  change Tri X.toSimplicialSet (a.sectionMap (a.tgtBijection.invFun (a.tgtBijection.toFun x)))
    ((bisInv X a).sectionMap (a.tgtBijection.toFun x)) _ at H
  rwa [a.tgtBijection.left_inv] at H

private abbrev cls {X : KanComplex} (a : KanBisection X.toSimplicialSet) : BisGroup X :=
  Quot.mk _ a

private def qMul (X : KanComplex) : BisGroup X → BisGroup X → BisGroup X :=
  fun a b => Quot.liftOn₂ a b (fun x y => cls (bisMul X x y))
    (fun x y z h => Quot.sound (bisCongr (bisRefl x) h (bisMul_comp X x y) (bisMul_comp X x z)))
    (fun x y z h => Quot.sound (bisCongr h (bisRefl z) (bisMul_comp X x z) (bisMul_comp X y z)))

private theorem qComp {X : KanComplex} {a b c : KanBisection X.toSimplicialSet}
    (h : IsComposite X.toSimplicialSet a b c) : qMul X (cls a) (cls b) = cls c :=
  Quot.sound (bisCongr (bisRefl a) (bisRefl b) (bisMul_comp X a b) h)

private def qOne (X : KanComplex) : BisGroup X := cls (kanBisOne X.toSimplicialSet)

private theorem qAssoc (X : KanComplex) (a b c : BisGroup X) :
    qMul X (qMul X a b) c = qMul X a (qMul X b c) := by
  induction a using Quot.inductionOn with | _ a =>
  induction b using Quot.inductionOn with | _ b =>
  induction c using Quot.inductionOn with | _ c =>
  change qMul X (cls (bisMul X a b)) (cls c) = qMul X (cls a) (cls (bisMul X b c))
  apply qComp
  intro x
  have H0 := bisMul_comp X a b (c.tgtBijection.toFun x)
  have H1 := bisMul_comp X a (bisMul X b c) x
  have H3 := bisMul_comp X b c x
  exact tetra2 X H0 H1 H3

private theorem qOneMul (X : KanComplex) (a : BisGroup X) : qMul X (qOne X) a = a := by
  induction a using Quot.inductionOn with | _ a =>
  exact qComp (fun x => by
    change Tri X.toSimplicialSet (a.sectionMap x)
      (vId X.toSimplicialSet (a.tgtBijection.toFun x)) (a.sectionMap x)
    simpa only [btgt] using triIdLast X.toSimplicialSet (a.sectionMap x))

private theorem qMulOne (X : KanComplex) (a : BisGroup X) : qMul X a (qOne X) = a := by
  induction a using Quot.inductionOn with | _ a =>
  exact qComp (fun x => by
    change Tri X.toSimplicialSet (vId X.toSimplicialSet x) (a.sectionMap x) (a.sectionMap x)
    simpa only [bsrc] using triIdFirst X.toSimplicialSet (a.sectionMap x))

private theorem qLeftExists (X : KanComplex) (a : BisGroup X) : ∃ b, qMul X b a = qOne X := by
  induction a using Quot.inductionOn with | _ a =>
  exact ⟨cls (bisInv X a), qComp (bisInv_comp X a)⟩

private noncomputable def kanGroup (X : KanComplex) : GroupStruct (BisGroup X) where
  mul := qMul X
  one := qOne X
  inv := fun a => Classical.choose (qLeftExists X a)
  mul_assoc := qAssoc X
  one_mul := qOneMul X
  mul_one := qMulOne X
  mul_left_inv := fun a => Classical.choose_spec (qLeftExists X a)
  mul_right_inv a := by
    let b := Classical.choose (qLeftExists X a)
    change qMul X a b = qOne X
    have e : qMul X b a = qOne X := Classical.choose_spec (qLeftExists X a)
    obtain ⟨c, hc⟩ := qLeftExists X b
    have h : c = a := by rw [← qMulOne X c, ← e, ← qAssoc, hc, qOneMul]
    simpa only [h] using hc

private noncomputable def kanHom (X : KanComplex) :
    GroupHom (kanGroup X) (autGroupStruct (X.obj 0)) where
  toFun := Quot.lift KanBisection.tgtBijection (fun _ _ => bisTarget)
  map_mul a b := by
    induction a using Quot.inductionOn with | _ a =>
    induction b using Quot.inductionOn with | _ b =>
    rfl
  map_one := rfl

private abbrev Mono {m n : Nat} (f : Fin (m+1) → Fin (n+1)) :=
  ∀ i j, i.val ≤ j.val → (f i).val ≤ (f j).val

private theorem faceVal {n : Nat} (r : Fin (n+2)) (i : Fin (n+1)) :
    (cosimpFace n r i).val = (if i.val < r.val then i.val else i.val + 1) := by
  unfold cosimpFace
  split <;> rfl

private theorem degenVal {n : Nat} (r : Fin (n+1)) (i : Fin (n+2)) :
    (cosimpDegen n r i).val = (if i.val ≤ r.val then i.val else i.val - 1) := by
  unfold cosimpDegen
  split <;> rfl

private theorem faceMono (n : Nat) (r : Fin (n+2)) : Mono (cosimpFace n r) := by
  intro i j h
  simp only [faceVal]
  (repeat' split) <;> omega

private theorem degenMono (n : Nat) (r : Fin (n+1)) : Mono (cosimpDegen n r) := by
  intro i j h
  simp only [degenVal]
  (repeat' split) <;> omega

private theorem faceFace (n : Nat) (i j : Fin (n+2)) (h : i.val ≤ j.val) (u : Fin (n+1)) :
    cosimpFace (n+1) j.succ (cosimpFace n i u) = cosimpFace (n+1) i.castSucc (cosimpFace n j u) := by
  apply Fin.ext
  simp only [faceVal, Fin.val_castSucc, Fin.val_succ]
  (repeat' split) <;> omega

private theorem degenDegen (n : Nat) (i j : Fin (n+1)) (h : i.val ≤ j.val) (u : Fin (n+3)) :
    cosimpDegen n j (cosimpDegen (n+1) i.castSucc u) = cosimpDegen n i (cosimpDegen (n+1) j.succ u) := by
  apply Fin.ext
  simp only [degenVal, Fin.val_castSucc, Fin.val_succ]
  (repeat' split) <;> omega

private theorem faceDegenLT (n : Nat) (i j : Fin (n+1)) (h : i.val ≤ j.val) (u : Fin (n+2)) :
    cosimpDegen (n+1) j.succ (cosimpFace (n+1) i.castSucc.castSucc u) = cosimpFace n i.castSucc (cosimpDegen n j u) := by
  apply Fin.ext
  simp only [faceVal, degenVal, Fin.val_castSucc, Fin.val_succ]
  (repeat' split) <;> omega

private theorem faceDegenL (n : Nat) (i : Fin (n+1)) (u : Fin (n+1)) :
    cosimpDegen n i (cosimpFace n i.castSucc u) = u := by
  apply Fin.ext
  simp only [faceVal, degenVal, Fin.val_castSucc]
  (repeat' split) <;> omega

private theorem faceDegenR (n : Nat) (i : Fin (n+1)) (u : Fin (n+1)) :
    cosimpDegen n i (cosimpFace n i.succ u) = u := by
  apply Fin.ext
  simp only [faceVal, degenVal, Fin.val_succ]
  (repeat' split) <;> omega

private theorem faceDegenGT (n : Nat) (i j : Fin (n+1)) (h : j.val ≤ i.val) (u : Fin (n+2)) :
    cosimpDegen (n+1) j.castSucc (cosimpFace (n+1) i.succ.succ u) = cosimpFace n i.succ (cosimpDegen n j u) := by
  apply Fin.ext
  simp only [faceVal, degenVal, Fin.val_castSucc, Fin.val_succ]
  (repeat' split) <;> omega

private abbrev simplices (D : Nat → Type)
    (res : ∀ {m n}, (f : Fin (m+1) → Fin (n+1)) → Mono f → D n → D m)
    (rid : ∀ n (x : D n), res id (fun _ _ h => h) x = x)
    (rcomp : ∀ {l m n} (f : Fin (l+1) → Fin (m+1)) (g : Fin (m+1) → Fin (n+1))
      (hf : Mono f) (hg : Mono g) (x : D n),
      res f hf (res g hg x) = res (g ∘ f) (fun i j h => hg _ _ (hf i j h)) x) :
    SimplicialSet where
  obj := D
  face n r := res (cosimpFace n r) (faceMono n r)
  degen n r := res (cosimpDegen n r) (degenMono n r)
  face_face n i j h x := by rw [rcomp, rcomp]; congr 1; exact funext (faceFace n i j h)
  degen_degen n i j h x := by rw [rcomp, rcomp]; congr 1; exact funext (degenDegen n i j h)
  face_degen_lt n i j h x := by rw [rcomp, rcomp]; congr 1; exact funext (faceDegenLT n i j h)
  face_degen_eq_left n i x := by
    rw [rcomp]
    have e : cosimpDegen n i ∘ cosimpFace n i.castSucc = id := funext (faceDegenL n i)
    simp only [e, rid]
  face_degen_eq_right n i x := by
    rw [rcomp]
    have e : cosimpDegen n i ∘ cosimpFace n i.succ = id := funext (faceDegenR n i)
    simp only [e, rid]
  face_degen_gt n i j h x := by rw [rcomp, rcomp]; congr 1; exact funext (faceDegenGT n i j h)

private theorem skip_ne {n : Nat} (r : Fin (n+2)) (i : Fin (n+1)) :
    cosimpFace n r i ≠ r := by
  intro h
  have e := congrArg Fin.val h
  unfold cosimpFace at e
  split at e
  · simp_all
  · simp_all
    omega

private def unskip {n : Nat} (r z : Fin (n+2)) (h : z ≠ r) : Fin (n+1) :=
  if hz : z.val < r.val then ⟨z.val, by omega⟩ else
    ⟨z.val - 1, by
      have ne : z.val ≠ r.val := fun e => h (Fin.ext e)
      omega⟩

private theorem skip_unskip {n : Nat} {r z : Fin (n+2)} (h : z ≠ r) :
    cosimpFace n r (unskip r z h) = z := by
  have ne : z.val ≠ r.val := fun e => h (Fin.ext e)
  apply Fin.ext
  unfold unskip cosimpFace
  (repeat' split) <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

private theorem skip_le {n : Nat} {r : Fin (n+2)} {i j : Fin (n+1)} :
    (cosimpFace n r i).val ≤ (cosimpFace n r j).val ↔ i.val ≤ j.val := by
  simp only [faceVal]
  (repeat' split) <;> omega

private theorem skip_inj {n : Nat} (r : Fin (n+2)) : Function.Injective (cosimpFace n r) := by
  intro i j h
  apply Fin.ext
  exact Nat.le_antisymm (skip_le.mp (le_of_eq (congrArg Fin.val h)))
    (skip_le.mp (le_of_eq (congrArg Fin.val h.symm)))

private theorem overlap {n : Nat} {r s z : Fin (n+3)} (hrs : r.val < s.val)
    (hr : z ≠ r) (hs : z ≠ s) :
    ∃ (i j : Fin (n+2)) (u : Fin (n+1)), i.castSucc = r ∧ j.succ = s ∧
      cosimpFace n j u = unskip r z hr ∧ cosimpFace n i u = unskip s z hs := by
  let i : Fin (n+2) := ⟨r.val, by omega⟩
  let j : Fin (n+2) := ⟨s.val - 1, by omega⟩
  have hi : i.castSucc = r := Fin.ext rfl
  have hj : j.succ = s := Fin.ext (by dsimp [j]; omega)
  have he : cosimpFace (n+1) r j = s := by
    apply Fin.ext
    unfold cosimpFace
    split
    · simp_all [j]
      omega
    · simp_all [j]
  have hn : unskip r z hr ≠ j := by
    intro e
    apply hs
    rw [← skip_unskip hr, e, he]
  let u := unskip j (unskip r z hr) hn
  refine ⟨i, j, u, hi, hj, skip_unskip hn, ?_⟩
  apply skip_inj s
  rw [skip_unskip hs, ← hj, faceFace n i j (by dsimp [i,j]; omega), hi, skip_unskip hn,
    skip_unskip hr]

private theorem avoidTwo {n : Nat} (k z : Fin (n+3)) :
    ∃ r : Fin (n+3), r ≠ k ∧ z ≠ r := by
  let a : Fin (n+3) := ⟨0, by omega⟩
  let b : Fin (n+3) := ⟨1, by omega⟩
  let c : Fin (n+3) := ⟨2, by omega⟩
  by_cases ha : a ≠ k ∧ z ≠ a
  · exact ⟨a, ha⟩
  by_cases hb : b ≠ k ∧ z ≠ b
  · exact ⟨b, hb⟩
  have E : k.val = 0 ∨ z.val = 0 := by
    rcases not_and_or.mp ha with h | h
    · exact Or.inl (congrArg Fin.val (not_not.mp h).symm)
    · exact Or.inr (congrArg Fin.val (not_not.mp h))
  have F : k.val = 1 ∨ z.val = 1 := by
    rcases not_and_or.mp hb with h | h
    · exact Or.inl (congrArg Fin.val (not_not.mp h).symm)
    · exact Or.inr (congrArg Fin.val (not_not.mp h))
  refine ⟨c, ?_, ?_⟩
  · intro h
    have hc : k.val = 2 := congrArg Fin.val h.symm
    omega
  · intro h
    have hc : z.val = 2 := congrArg Fin.val h
    omega

private def fillOne (X : SimplicialSet) (k : Fin 2) (H : Horn X 0 k) :
    HornFiller X 0 k H := by
  let r : Fin 2 := if k = 0 then 1 else 0
  have hr : r ≠ k := by
    fin_cases k <;> decide
  refine ⟨X.degen 0 0 (H.faceVal r hr), ?_⟩
  intro i hi
  have E : i = r := by
    fin_cases k <;> fin_cases i <;> first | contradiction | rfl
  subst i
  fin_cases k
  · exact X.face_degen_eq_right 0 0 _
  · exact X.face_degen_eq_left 0 0 _

private structure FaceLabel (X : SimplicialSet) (A : Type) where
  get : ∀ {n}, X.obj n → Fin (n+1) → Fin (n+1) → A
  restrict : ∀ n r (t : X.obj (n+1)) i j,
    get (X.face n r t) i j = get t (cosimpFace n r i) (cosimpFace n r j)

private theorem sharedLabel {X : SimplicialSet} {A : Type} (L : FaceLabel X A)
    {n : Nat} {k : Fin (n+3)} (H : Horn X (n+1) k)
    {r s x y : Fin (n+3)} (hr : r ≠ k) (hs : s ≠ k)
    (xr : x ≠ r) (yr : y ≠ r) (xs : x ≠ s) (ys : y ≠ s) :
    L.get (H.faceVal r hr) (unskip r x xr) (unskip r y yr) =
      L.get (H.faceVal s hs) (unskip s x xs) (unskip s y ys) := by
  have cmp : ∀ {r s : Fin (n+3)} (hr : r ≠ k) (hs : s ≠ k)
      (xr : x ≠ r) (yr : y ≠ r) (xs : x ≠ s) (ys : y ≠ s), r.val < s.val →
      L.get (H.faceVal r hr) (unskip r x xr) (unskip r y yr) =
        L.get (H.faceVal s hs) (unskip s x xs) (unskip s y ys) := by
    intro r s hr hs xr yr xs ys h
    obtain ⟨i,j,u,hi,hj,ex,ex'⟩ := overlap h xr xs
    obtain ⟨i',j',v,hi',hj',ey,ey'⟩ := overlap h yr ys
    have ei : i' = i := Fin.ext (congrArg (fun t : Fin (n+3) => t.val) (hi'.trans hi.symm))
    have ej : j' = j := Fin.ext (by
      have E := congrArg Fin.val (hj'.trans hj.symm)
      simp only [Fin.val_succ] at E
      omega)
    subst i'
    subst j'
    have hc := H.compat i j (by
      have E := congrArg Fin.val hi
      have F := congrArg Fin.val hj
      simp only [Fin.val_castSucc, Fin.val_succ] at E F
      omega) (hi ▸ hr) (hj ▸ hs)
    have E := congrArg (fun t => L.get t u v) hc
    change L.get (X.face n i _) u v = L.get (X.face n j _) u v at E
    rw [L.restrict, L.restrict, ex', ey', ex, ey] at E
    subst r
    subst s
    exact E.symm
  rcases Nat.lt_trichotomy r.val s.val with e | e | e
  · exact cmp hr hs xr yr xs ys e
  · have R := Fin.ext e
    subst s
    rfl
  · exact (cmp hs hr xs ys xr yr e).symm

private theorem nerveExt {G : Groupoid} {n : Nat} {s t : NerveSimplex G n}
    (hv : s.vert = t.vert) (he : ∀ i j h, s.edge i j h = t.edge i j h) : s = t := by
  have hh : s.edge = t.edge := by funext i j h; exact he i j h
  cases s
  cases t
  cases hv
  cases hh
  rfl

private def nerveRes (G : Groupoid) {m n : Nat} (f : Fin (m+1) → Fin (n+1)) (h : Mono f)
    (s : NerveSimplex G n) : NerveSimplex G m where
  vert := s.vert ∘ f
  edge i j e := s.edge (f i) (f j) (h i j e)
  src_edge _ _ _ := s.src_edge _ _ _
  tgt_edge _ _ _ := s.tgt_edge _ _ _
  edge_refl _ := s.edge_refl _
  edge_comp _ _ _ _ _ := s.edge_comp _ _ _ _ _

private abbrev nerveSet (G : Groupoid) : SimplicialSet :=
  simplices (NerveSimplex G) (nerveRes G) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)

private def Arrow (G : Groupoid) (x y : G.Obj) := {f : G.Arr // G.src f = x ∧ G.tgt f = y}

private def aid {G : Groupoid} (x : G.Obj) : Arrow G x x :=
  ⟨G.unit x, G.src_unit x, G.tgt_unit x⟩

private def ac {G : Groupoid} {x y z : G.Obj} (g : Arrow G y z) (f : Arrow G x y) :
    Arrow G x z :=
  ⟨G.comp g.val f.val (g.property.1.trans f.property.2.symm),
    (G.src_comp _ _ _).trans f.property.1, (G.tgt_comp _ _ _).trans g.property.2⟩

private def ai {G : Groupoid} {x y : G.Obj} (f : Arrow G x y) : Arrow G y x :=
  ⟨G.inv f.val, (G.src_inv _).trans f.property.2, (G.tgt_inv _).trans f.property.1⟩

private theorem acAssoc {G : Groupoid} {w x y z : G.Obj}
    (h : Arrow G y z) (g : Arrow G x y) (f : Arrow G w x) :
    ac (ac h g) f = ac h (ac g f) := Subtype.ext (G.comp_assoc _ _ _ _ _)

private theorem acLeft {G : Groupoid} {x y : G.Obj} (f : Arrow G x y) : ac (aid y) f = f :=
  Subtype.ext (leftUnit G f.val y f.property.2)

private theorem acRight {G : Groupoid} {x y : G.Obj} (f : Arrow G x y) : ac f (aid x) = f :=
  Subtype.ext (rightUnit G f.val x f.property.1)

private theorem aiLeft {G : Groupoid} {x y : G.Obj} (f : Arrow G x y) : ac (ai f) f = aid x :=
  Subtype.ext ((G.comp_inv_left f.val).trans (congrArg G.unit f.property.1))

private theorem aiRight {G : Groupoid} {x y : G.Obj} (f : Arrow G x y) : ac f (ai f) = aid y :=
  Subtype.ext ((G.comp_inv_right f.val).trans (congrArg G.unit f.property.2))

private theorem acCancel {G : Groupoid} {x y z : G.Obj} {f g : Arrow G y z} (p : Arrow G x y)
    (h : ac f p = ac g p) : f = g := by
  have E := congrArg (fun q => ac q (ai p)) h
  simp only [acAssoc, aiRight, acRight] at E
  exact E

private def ae {G : Groupoid} {n : Nat} (s : NerveSimplex G n) (i j : Fin (n+1))
    (h : i.val ≤ j.val) : Arrow G (s.vert i) (s.vert j) :=
  ⟨s.edge i j h, s.src_edge i j h, s.tgt_edge i j h⟩

private theorem aeComp {G : Groupoid} {n : Nat} (s : NerveSimplex G n) {i j l : Fin (n+1)}
    (h : i.val ≤ j.val) (e : j.val ≤ l.val) :
    ac (ae s j l e) (ae s i j h) = ae s i l (h.trans e) :=
  Subtype.ext (s.edge_comp i j l h e)

private def ray {G : Groupoid} {n : Nat} (s : NerveSimplex G n) (k i : Fin (n+1)) :
    Arrow G (s.vert k) (s.vert i) :=
  if h : k.val ≤ i.val then ae s k i h else ai (ae s i k (by omega))

private theorem rayEdge {G : Groupoid} {n : Nat} (s : NerveSimplex G n) (k i j : Fin (n+1))
    (h : i.val ≤ j.val) : ae s i j h = ac (ray s k j) (ai (ray s k i)) := by
  apply acCancel (ray s k i)
  rw [acAssoc, aiLeft, acRight]
  unfold ray
  split <;> split
  · exact aeComp s _ _
  · omega
  · rw [← aeComp s (i := i) (j := k) (l := j) (by omega) (by omega), acAssoc, aiRight, acRight]
  · apply acCancel (ae s i k (by omega))
    rw [acAssoc, aiLeft, acRight]
    rw [← aeComp s (i := i) (j := j) (l := k) h (by omega), ← acAssoc, aiLeft, acLeft]

private def raySimplex {G : Groupoid} {n : Nat} (v : Fin (n+1) → G.Obj) (o : G.Obj)
    (p : ∀ i, Arrow G o (v i)) : NerveSimplex G n where
  vert := v
  edge i j _ := (ac (p j) (ai (p i))).val
  src_edge i j _ := (ac (p j) (ai (p i))).property.1
  tgt_edge i j _ := (ac (p j) (ai (p i))).property.2
  edge_refl i := congrArg Subtype.val (aiRight (p i))
  edge_comp i j l _ _ := by
    change (ac (ac (p l) (ai (p j))) (ac (p j) (ai (p i)))).val = _
    rw [← acAssoc, acAssoc (p l), aiLeft, acRight]

private def vertLabel (G : Groupoid) : FaceLabel (nerveSet G) G.Obj where
  get t i _ := t.vert i
  restrict _ _ _ _ _ := rfl

private def rayLabel (G : Groupoid) : FaceLabel (nerveSet G) G.Arr where
  get t i j := (ray t i j).val
  restrict n r t i j := by
    change (ray (nerveRes G (cosimpFace n r) (faceMono n r) t) i j).val = _
    unfold ray
    by_cases h : i.val ≤ j.val
    · rw [dif_pos h, dif_pos (skip_le.mpr h)]
      rfl
    · rw [dif_neg h, dif_neg (fun e => h (skip_le.mp e))]
      rfl

private noncomputable def omitted {n : Nat} (k i : Fin (n+3)) := Classical.choose (avoidTwo k i)

private theorem omitOk {n : Nat} (k i : Fin (n+3)) : omitted k i ≠ k ∧ i ≠ omitted k i :=
  Classical.choose_spec (avoidTwo k i)

private noncomputable def fillVert {G : Groupoid} {n : Nat} {k : Fin (n+3)}
    (H : Horn (nerveSet G) (n+1) k) (z : Fin (n+3)) : G.Obj :=
  (H.faceVal (omitted k z) (omitOk k z).1).vert (unskip _ z (omitOk k z).2)

private theorem fillVert_eq {G : Groupoid} {n : Nat} {k r z : Fin (n+3)}
    (H : Horn (nerveSet G) (n+1) k) (hr : r ≠ k) (hz : z ≠ r) :
    fillVert H z = (H.faceVal r hr).vert (unskip r z hz) :=
  sharedLabel (vertLabel G) H (omitOk k z).1 hr (omitOk k z).2 (omitOk k z).2 hz hz

private noncomputable def fillRay {G : Groupoid} {n : Nat} {k : Fin (n+3)}
    (H : Horn (nerveSet G) (n+1) k) (z : Fin (n+3)) : Arrow G (fillVert H k) (fillVert H z) :=
  let r := omitted k z
  let a := ray (H.faceVal r (omitOk k z).1)
    (unskip r k (omitOk k z).1.symm) (unskip r z (omitOk k z).2)
  ⟨a.val, a.property.1.trans (fillVert_eq H (omitOk k z).1 (omitOk k z).1.symm).symm,
    a.property.2.trans (fillVert_eq H (omitOk k z).1 (omitOk k z).2).symm⟩

private theorem fillRay_eq {G : Groupoid} {n : Nat} {k r z : Fin (n+3)}
    (H : Horn (nerveSet G) (n+1) k) (hr : r ≠ k) (hz : z ≠ r) :
    (fillRay H z).val = (ray (H.faceVal r hr) (unskip r k hr.symm) (unskip r z hz)).val :=
  sharedLabel (rayLabel G) H (omitOk k z).1 hr (omitOk k z).1.symm (omitOk k z).2 hr.symm hz

private theorem rawAcEq (G : Groupoid) {a b c e : G.Arr} (h : a = b) (j : c = e)
    (p : G.src a = G.tgt (G.inv c)) (q : G.src b = G.tgt (G.inv e)) :
    G.comp a (G.inv c) p = G.comp b (G.inv e) q := by
  subst b
  subst e
  rfl

private noncomputable def nerveKan (G : Groupoid) : KanComplex where
  toSimplicialSet := nerveSet G
  fill n k H := by
    cases n with
    | zero => exact fillOne (nerveSet G) k H
    | succ n =>
      refine ⟨raySimplex (fillVert H) (fillVert H k) (fillRay H), ?_⟩
      intro r hr
      apply nerveExt
      · funext i
        have E : unskip r (cosimpFace (n+1) r i) (skip_ne r i) = i :=
          skip_inj r (skip_unskip (skip_ne r i))
        exact (fillVert_eq H hr (skip_ne r i)).trans (congrArg (H.faceVal r hr).vert E)
      · intro i j h
        have Ei : unskip r (cosimpFace (n+1) r i) (skip_ne r i) = i :=
          skip_inj r (skip_unskip (skip_ne r i))
        have Ej : unskip r (cosimpFace (n+1) r j) (skip_ne r j) = j :=
          skip_inj r (skip_unskip (skip_ne r j))
        have hi := fillRay_eq H hr (skip_ne r i)
        have hj := fillRay_eq H hr (skip_ne r j)
        rw [Ei] at hi
        rw [Ej] at hj
        have E := congrArg Subtype.val
          (rayEdge (H.faceVal r hr) (unskip r k hr.symm) i j h)
        exact (rawAcEq G hj hi _ _).trans E.symm

private theorem nerveReal (G : Groupoid) : IsGroupoidNerve G (nerveKan G).toSimplicialSet :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private def vertex (G : Groupoid) (x : G.Obj) : NerveSimplex G 0 :=
  raySimplex (fun _ => x) x (fun _ => aid x)

private theorem vertexEta {G : Groupoid} (s : NerveSimplex G 0) : vertex G (s.vert 0) = s := by
  apply nerveExt
  · funext i
    fin_cases i
    rfl
  · intro i j h
    fin_cases i
    fin_cases j
    exact ((vertex G (s.vert 0)).edge_refl 0).trans (s.edge_refl 0).symm

private def nEdge {G : Groupoid} (s : NerveSimplex G 1) : G.Arr := s.edge 0 1 (by decide)

private theorem edgeExt {G : Groupoid} {s t : NerveSimplex G 1} (h : nEdge s = nEdge t) :
    s = t := by
  have hv : s.vert = t.vert := by
    funext i
    fin_cases i
    · exact (s.src_edge 0 1 (by decide)).symm.trans
        ((congrArg G.src h).trans (t.src_edge 0 1 (by decide)))
    · exact (s.tgt_edge 0 1 (by decide)).symm.trans
        ((congrArg G.tgt h).trans (t.tgt_edge 0 1 (by decide)))
  apply nerveExt hv
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (s.edge_refl 0).trans ((congrArg G.unit (congrFun hv 0)).trans (t.edge_refl 0).symm)
  · exact h
  · exact (by decide : ¬ (1 : Fin 2).val ≤ (0 : Fin 2).val) hij |>.elim
  · exact (s.edge_refl 1).trans ((congrArg G.unit (congrFun hv 1)).trans (t.edge_refl 1).symm)

private theorem aiAid {G : Groupoid} (x : G.Obj) : ai (aid (G := G) x) = aid x :=
  (acRight (ai (aid x))).symm.trans (aiLeft (aid x))

private def edgeSimplex (G : Groupoid) (a : G.Arr) : NerveSimplex G 1 :=
  raySimplex (fun i => if i = 0 then G.src a else G.tgt a) (G.src a) (fun i => by
    split
    · exact aid (G.src a)
    · exact ⟨a, rfl, rfl⟩)

private theorem edgeSimplex_edge (G : Groupoid) (a : G.Arr) :
    nEdge (edgeSimplex G a) = a := by
  let f : Arrow G (G.src a) (G.tgt a) := ⟨a, rfl, rfl⟩
  change (ac f (ai (aid (G.src a)))).val = a
  rw [aiAid, acRight]

private theorem nerveSrc {G : Groupoid} (s : NerveSimplex G 1) :
    G.src (nEdge s) = ((nerveSet G).face 0 1 s).vert 0 :=
  s.src_edge 0 1 (by decide)

private theorem nerveTgt {G : Groupoid} (s : NerveSimplex G 1) :
    G.tgt (nEdge s) = ((nerveSet G).face 0 0 s).vert 0 :=
  s.tgt_edge 0 1 (by decide)

private theorem nerveId {G : Groupoid} (x : NerveSimplex G 0) :
    nEdge ((nerveSet G).degen 0 0 x) = G.unit (x.vert 0) :=
  x.edge_refl 0

private theorem nerveTri {G : Groupoid} {a b c : NerveSimplex G 1}
    (h : Tri (nerveSet G) a b c) :
    ∃ e : G.src (nEdge b) = G.tgt (nEdge a), G.comp (nEdge b) (nEdge a) e = nEdge c := by
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  exact ⟨(t.src_edge 1 2 (by decide)).trans (t.tgt_edge 0 1 (by decide)).symm,
    t.edge_comp 0 1 2 (by decide) (by decide)⟩

private abbrev NB (G : Groupoid) := KanBisection (nerveSet G)

private theorem nerveHomotopy {G : Groupoid} (a b : NB G) :
    BisHomotopic (nerveSet G) a b ↔ a.sectionMap = b.sectionMap := by
  constructor
  · intro h
    funext x
    apply edgeExt
    obtain ⟨e, he⟩ := nerveTri ((htri x).mp (h x))
    have hu := nerveId x
    have hs := (nerveSrc (b.sectionMap x)).trans
      (congrArg (fun s : NerveSimplex G 0 => s.vert 0) (b.src_eq x))
    have H (u : G.Arr) (eq : u = G.unit (x.vert 0))
        (p : G.src (nEdge (b.sectionMap x)) = G.tgt u) :
        G.comp (nEdge (b.sectionMap x)) u p = nEdge (b.sectionMap x) := by
      subst u
      exact rightUnit G _ _ hs
    exact he.symm.trans (H _ hu e)
  · intro h
    exact fun x => (htri x).mpr (by
      rw [h]
      exact (htri x).mp (bisRefl b x))

private def readBis {G : Groupoid} (a : NB G) : GroupoidBisection G where
  sectionMap x := nEdge (a.sectionMap (vertex G x))
  src_eq x := (nerveSrc _).trans
    (congrArg (fun s : NerveSimplex G 0 => s.vert 0) (a.src_eq (vertex G x)))
  tgtBijection :=
    { toFun := fun x => (a.tgtBijection.toFun (vertex G x)).vert 0
      invFun := fun x => (a.tgtBijection.invFun (vertex G x)).vert 0
      left_inv := fun x => congrArg (fun s : NerveSimplex G 0 => s.vert 0)
        ((congrArg a.tgtBijection.invFun (vertexEta (a.tgtBijection.toFun (vertex G x)))).trans
          (a.tgtBijection.left_inv (vertex G x)))
      right_inv := fun x => congrArg (fun s : NerveSimplex G 0 => s.vert 0)
        ((congrArg a.tgtBijection.toFun (vertexEta (a.tgtBijection.invFun (vertex G x)))).trans
          (a.tgtBijection.right_inv (vertex G x))) }
  tgt_eq x := (nerveTgt _).trans
    (congrArg (fun s : NerveSimplex G 0 => s.vert 0) (a.tgt_eq (vertex G x)))

private def writeBis {G : Groupoid} (a : GroupoidBisection G) : NB G where
  sectionMap x := edgeSimplex G (a.sectionMap (x.vert 0))
  src_eq x := by
    let s := (nerveSet G).face 0 1 (edgeSimplex G (a.sectionMap (x.vert 0)))
    exact (vertexEta s).symm.trans
      ((congrArg (vertex G) (a.src_eq (x.vert 0))).trans (vertexEta x))
  tgtBijection :=
    { toFun := fun x => vertex G (a.tgtBijection.toFun (x.vert 0))
      invFun := fun x => vertex G (a.tgtBijection.invFun (x.vert 0))
      left_inv := fun x => by
        change vertex G (a.tgtBijection.invFun (a.tgtBijection.toFun (x.vert 0))) = x
        exact (congrArg (vertex G) (a.tgtBijection.left_inv (x.vert 0))).trans (vertexEta x)
      right_inv := fun x => by
        change vertex G (a.tgtBijection.toFun (a.tgtBijection.invFun (x.vert 0))) = x
        exact (congrArg (vertex G) (a.tgtBijection.right_inv (x.vert 0))).trans (vertexEta x) }
  tgt_eq x := by
    let s := (nerveSet G).face 0 0 (edgeSimplex G (a.sectionMap (x.vert 0)))
    exact (vertexEta s).symm.trans (congrArg (vertex G) (a.tgt_eq (x.vert 0)))

private theorem read_write {G : Groupoid} (a : GroupoidBisection G) : readBis (writeBis a) = a :=
  gb_ext (funext fun x => edgeSimplex_edge G (a.sectionMap x))

private theorem kb_ext {X : SimplicialSet} {a b : KanBisection X}
    (h : a.sectionMap = b.sectionMap) : a = b := by
  have ht : a.tgtBijection = b.tgtBijection := bij_ext (funext fun x => by
    rw [← a.tgt_eq, ← b.tgt_eq, h])
  cases a
  cases b
  cases h
  cases ht
  rfl

private theorem write_read {G : Groupoid} (a : NB G) : writeBis (readBis a) = a := by
  apply kb_ext
  funext x
  apply edgeExt
  change nEdge (edgeSimplex G (nEdge (a.sectionMap (vertex G (x.vert 0))))) =
    nEdge (a.sectionMap x)
  exact (edgeSimplex_edge G _).trans (congrArg (fun z => nEdge (a.sectionMap z)) (vertexEta x))

private theorem readComp {G : Groupoid} {a b c : NB G}
    (h : IsComposite (nerveSet G) a b c) :
    readBis c = groupoidBisMul G (readBis a) (readBis b) := by
  apply gb_ext
  funext x
  let y := b.tgtBijection.toFun (vertex G x)
  obtain ⟨e, he⟩ := nerveTri (h (vertex G x))
  change nEdge (c.sectionMap (vertex G x)) =
    G.comp (nEdge (a.sectionMap (vertex G (y.vert 0)))) (nEdge (b.sectionMap (vertex G x))) _
  have E (z : NerveSimplex G 0) (hz : z = y)
      (p : G.src (nEdge (a.sectionMap z)) = G.tgt (nEdge (b.sectionMap (vertex G x)))) :
      G.comp (nEdge (a.sectionMap z)) (nEdge (b.sectionMap (vertex G x))) p =
        nEdge (c.sectionMap (vertex G x)) := by
    subst z
    exact he
  exact (E _ (vertexEta y) _).symm

private noncomputable def qRead (G : Groupoid) : BisGroup (nerveKan G) → GroupoidBisection G :=
  Quot.lift readBis (fun a b h => congrArg readBis (kb_ext ((nerveHomotopy a b).mp h)))

private noncomputable def qWrite (G : Groupoid) (a : GroupoidBisection G) : BisGroup (nerveKan G) :=
  cls (X := nerveKan G) (writeBis a)

private theorem qRead_write (G : Groupoid) (a : GroupoidBisection G) :
    qRead G (qWrite G a) = a := read_write a

private theorem qWrite_read (G : Groupoid) (a : BisGroup (nerveKan G)) :
    qWrite G (qRead G a) = a := by
  induction a using Quot.inductionOn with | _ a =>
  exact congrArg (cls (X := nerveKan G)) (write_read a)

private theorem qRead_mul (G : Groupoid) (a b : BisGroup (nerveKan G)) :
    qRead G (qMul (nerveKan G) a b) = groupoidBisMul G (qRead G a) (qRead G b) := by
  induction a using Quot.inductionOn with | _ a =>
  induction b using Quot.inductionOn with | _ b =>
  exact readComp (bisMul_comp (nerveKan G) a b)

private theorem qRead_one (G : Groupoid) : qRead G (qOne (nerveKan G)) = groupoidBisOne G :=
  gb_ext (funext fun x => nerveId (vertex G x))

private noncomputable def nerveIso (G : Groupoid) :
    GroupIso (classicalGroup G) (kanGroup (nerveKan G)) where
  toHom :=
    { toFun := qWrite G
      map_mul := fun a b => by
        apply (Function.LeftInverse.injective (qWrite_read G))
        change qRead G (qWrite G (groupoidBisMul G a b)) =
          qRead G (qMul (nerveKan G) (qWrite G a) (qWrite G b))
        rw [qRead_mul, qRead_write, qRead_write, qRead_write]
      map_one := by
        apply (Function.LeftInverse.injective (qWrite_read G))
        exact (qRead_write G _).trans (qRead_one G).symm }
  invHom := ⟨qRead G, qRead_mul G, qRead_one G⟩
  left_inv := qRead_write G
  right_inv := qWrite_read G

private abbrev MatrixSimplex (n : Nat) := Fin (n+1) → Fin (n+1) → Bool

private abbrev matrixSet : SimplicialSet :=
  simplices MatrixSimplex (fun f _ a i j => a (f i) (f j))
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)

private def matrixLabel : FaceLabel matrixSet Bool :=
  ⟨fun a i j => a i j, fun _ _ _ _ _ => rfl⟩

private noncomputable def matrixFill {n : Nat} {k : Fin (n+3)}
    (H : Horn matrixSet (n+1) k) (x y : Fin (n+3)) : Bool := by
  classical
  exact if h : ∃ r, r ≠ k ∧ x ≠ r ∧ y ≠ r then
    let r := Classical.choose h
    let e := Classical.choose_spec h
    H.faceVal r e.1 (unskip r x e.2.1) (unskip r y e.2.2)
  else false

private theorem matrixFill_eq {n : Nat} {k r x y : Fin (n+3)}
    (H : Horn matrixSet (n+1) k) (h : r ≠ k) (hx : x ≠ r) (hy : y ≠ r) :
    matrixFill H x y = H.faceVal r h (unskip r x hx) (unskip r y hy) := by
  have E : ∃ s, s ≠ k ∧ x ≠ s ∧ y ≠ s := ⟨r, h, hx, hy⟩
  unfold matrixFill
  rw [dif_pos E]
  have e := Classical.choose_spec E
  exact sharedLabel matrixLabel H e.1 h e.2.1 e.2.2 hx hy

private noncomputable def matrixKan : KanComplex where
  toSimplicialSet := matrixSet
  fill n k H := by
    cases n with
    | zero => exact fillOne matrixSet k H
    | succ n =>
      refine ⟨matrixFill H, ?_⟩
      intro r hr
      funext i j
      have ei : unskip r (cosimpFace (n+1) r i) (skip_ne r i) = i :=
        skip_inj r (skip_unskip (skip_ne r i))
      have ej : unskip r (cosimpFace (n+1) r j) (skip_ne r j) = j :=
        skip_inj r (skip_unskip (skip_ne r j))
      change matrixFill H (cosimpFace (n+1) r i) (cosimpFace (n+1) r j) = H.faceVal r hr i j
      rw [matrixFill_eq H hr (skip_ne r i) (skip_ne r j), ei, ej]

private def matrixEdge (b : Bool) (x : MatrixSimplex 0) : MatrixSimplex 1 :=
  fun i j => if i = j then x 0 0 else if i = 0 then b else false

private def matrixBis (b : Bool) : KanBisection matrixSet where
  sectionMap := matrixEdge b
  src_eq x := by
    funext i j
    fin_cases i
    fin_cases j
    rfl
  tgtBijection := (autGroupStruct (matrixSet.obj 0)).one
  tgt_eq x := by
    funext i j
    fin_cases i
    fin_cases j
    rfl

private def matrixTriangle (b : Bool) (x : MatrixSimplex 0) : MatrixSimplex 2 :=
  fun i j => if i = j then x 0 0 else if i = 0 ∧ j = 2 then b else false

private theorem matrixComp (b : Bool) : IsComposite matrixSet (matrixBis false) (matrixBis false)
    (matrixBis b) := by
  intro x
  refine ⟨matrixTriangle b x, ?_, ?_, ?_⟩
  all_goals
    funext i j
    fin_cases i <;> fin_cases j <;> rfl

end OMA127844

open OMA127844 in
theorem OMA.solution : type_of% @OMA.S_mo_127844.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G
    exact ⟨classicalGroup G, rfl, rfl, rfl⟩
  · intro X
    exact ⟨bisRefl, fun _ _ => bisSymm, fun _ _ _ => bisTrans, fun _ _ => bisTarget,
      fun a b => ⟨bisMul X a b, bisMul_comp X a b⟩,
      fun _ _ _ _ _ _ => bisCongr,
      kanGroup X, kanHom X, rfl, fun _ _ _ => qComp (X := X), fun _ => rfl⟩
  · intro G
    exact ⟨nerveKan G, classicalGroup G, kanGroup (nerveKan G), nerveReal G, rfl, rfl, rfl,
      nerveHomotopy, fun _ _ _ => qComp (X := nerveKan G), ⟨nerveIso G⟩⟩
  · refine ⟨matrixKan, matrixBis false, matrixBis false, matrixBis false, matrixBis true,
      matrixComp false, matrixComp true, ?_⟩
    intro h
    have e := congrArg (fun f : MatrixSimplex 0 → MatrixSimplex 1 => f (fun _ _ => false) 0 1) h
    exact (by decide : false ≠ true) e
