import OMAStatements.S_mo_401180
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Basic

namespace OMA.S_mo_401180.Helpers

open SignedGen

private def groupOf (G : GroupObj) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

private theorem mapInv {G H : GroupObj} (g : GroupHom G H) (a : G.Carrier) :
    g.toFun (G.inv a) = H.inv (g.toFun a) := by
  letI := groupOf H
  exact (inv_eq_of_mul_eq_one_right
    (show g.toFun a * g.toFun (G.inv a) = 1 from
      (g.map_mul _ _).symm.trans ((congrArg g.toFun (G.mul_right_inv a)).trans g.map_one))).symm

private def comp {G H K : GroupObj} (g : GroupHom H K) (f : GroupHom G H) :
    GroupHom G K :=
  ⟨fun x => g.toFun (f.toFun x), by rw [f.map_one, g.map_one],
    fun a b => by rw [f.map_mul, g.map_mul]⟩

private theorem fixCompletion {M : MonoidObj} {G : GroupObj}
    {η : MonoidHom M G.toMonoidObj} (h : IsGroupCompletion M G η)
    (g : GroupHom G G) (hg : ∀ a, g.toFun (η.toFun a) = η.toFun a) (x : G.Carrier) :
    g.toFun x = x := by
  obtain ⟨_, _, u⟩ := h G η
  exact (u g hg x).trans (u ⟨id, rfl, fun _ _ => rfl⟩ (fun _ => rfl) x).symm

private theorem bij {M : MonoidObj} {G : GroupObj}
    {η : MonoidHom M G.toMonoidObj} (h : IsGroupCompletion M G η) :
    IsBijective η.toFun ↔ IsGrouplike M := by
  constructor
  · rintro ⟨i, s⟩ x
    obtain ⟨y, hy⟩ := s (G.inv (η.toFun x))
    refine ⟨y, i _ _ ?_, i _ _ ?_⟩
    · rw [η.map_mul, hy, G.mul_right_inv, η.map_one]
    · rw [η.map_mul, hy, G.mul_left_inv, η.map_one]
  · intro hm
    let K : GroupObj := ⟨M, fun x => (hm x).choose,
      fun x => (hm x).choose_spec.2, fun x => (hm x).choose_spec.1⟩
    obtain ⟨f, hf, _⟩ := h K ⟨id, rfl, fun _ _ => rfl⟩
    let g : GroupHom K G := ⟨η.toFun, η.map_one, η.map_mul⟩
    exact ⟨fun a b e => (hf a).symm.trans ((congrArg f.toFun e).trans (hf b)),
      fun x => ⟨f.toFun x, fixCompletion h (comp g f)
        (fun a => congrArg η.toFun (hf a)) x⟩⟩

private theorem compareCompletions {M N : MonoidObj} {G H : GroupObj}
    {η : MonoidHom M G.toMonoidObj} {ι : MonoidHom N H.toMonoidObj}
    (e : MonoidIso M N) (h : IsGroupCompletion M G η) (k : IsGroupCompletion N H ι) :
    Nonempty (GroupIso G H) := by
  obtain ⟨f, hf, _⟩ := h H ⟨fun a => ι.toFun (e.toHom.toFun a),
    by rw [e.toHom.map_one, ι.map_one], fun a b => by rw [e.toHom.map_mul, ι.map_mul]⟩
  obtain ⟨g, hg, _⟩ := k G ⟨fun a => η.toFun (e.invHom.toFun a),
    by rw [e.invHom.map_one, η.map_one], fun a b => by rw [e.invHom.map_mul, η.map_mul]⟩
  refine ⟨⟨f, g, fixCompletion h (comp g f) ?_, fixCompletion k (comp f g) ?_⟩⟩
  · intro a
    exact (congrArg g.toFun (hf a)).trans
      ((hg (e.toHom.toFun a)).trans (congrArg η.toFun (e.left_inv a)))
  · intro a
    exact (congrArg f.toFun (hg a)).trans
      ((hf (e.invHom.toFun a)).trans (congrArg ι.toFun (e.right_inv a)))

private def cl (M : MonoidalCat) (x : M.cat.Obj) : (pi0Monoid M).Carrier :=
  Quot.mk (Pi0Rel (ordinaryNerve M.cat)) x

private theorem edge (M : MonoidalCat) {x y : M.cat.Obj} (f : M.cat.Hom x y) :
    cl M x = cl M y :=
  Quot.sound (Pi0Rel.edge (X := ordinaryNerve M.cat) ⟨x, y, f⟩)

private def gen (X : SimplicialSet3) (a : X.S1) : (pi1Reduced X).Carrier :=
  Quot.mk (Pi1Rel X) [pos a]

private def eta (M : MonoidalCat) :
    MonoidHom (pi0Monoid M) (pi1Reduced (duskinNerve M)).toMonoidObj where
  toFun := Quot.lift (gen (duskinNerve M)) (by
    intro x y h
    cases h with
    | edge e =>
      let σ : Duskin2 M := ⟨M.unit, e.src, e.tgt, M.cat.comp (M.luFwd e.src) e.hom⟩
      exact (Quot.sound (Pi1Rel.degen (X := duskinNerve M) [] [pos e.src] ())).symm.trans
        (Quot.sound (Pi1Rel.simplex2 (X := duskinNerve M) [] [] σ)))
  map_one := Quot.sound (Pi1Rel.degen (X := duskinNerve M) [] [] ())
  map_mul := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact (Quot.sound (Pi1Rel.simplex2 (X := duskinNerve M) [] []
      ⟨x, y, M.tensorObj x y, M.cat.id _⟩)).symm

private theorem pi1Ind (X : SimplicialSet3) (P : (pi1Reduced X).Carrier → Prop)
    (one : P (pi1Reduced X).one) (base : ∀ x, P (gen X x))
    (inv : ∀ a, P a → P ((pi1Reduced X).inv a))
    (mul : ∀ a b, P a → P b → P ((pi1Reduced X).mul a b)) (x) : P x := by
  induction x using Quot.ind with | _ w =>
  induction w with
  | nil => exact one
  | cons g w ih =>
    cases g with
    | pos a => exact mul _ _ (base a) ih
    | neg a => exact mul _ _ (inv _ (base a)) ih

private def ev {α : Type} (H : GroupObj) (f : α → H.Carrier) :
    List (SignedGen α) → H.Carrier
  | [] => H.one
  | pos a :: w => H.mul (f a) (ev H f w)
  | neg a :: w => H.mul (H.inv (f a)) (ev H f w)

private theorem evAppend {α : Type} (H : GroupObj) (f : α → H.Carrier)
    (u v : List (SignedGen α)) :
    ev H f (u ++ v) = H.mul (ev H f u) (ev H f v) := by
  induction u with
  | nil => exact (H.one_mul _).symm
  | cons g w ih => cases g <;> simp only [List.cons_append, ev, ih, H.mul_assoc]

private theorem completion (M : MonoidalCat) :
    IsGroupCompletion (pi0Monoid M) (pi1Reduced (duskinNerve M)) (eta M) := by
  intro H f
  let p : (duskinNerve M).S1 → H.Carrier := fun x => f.toFun (cl M x)
  have unit : ∀ x, p ((duskinNerve M).s0_0 x) = H.one := fun _ => f.map_one
  have tri : ∀ s, H.mul (p ((duskinNerve M).d2_2 s)) (p ((duskinNerve M).d0_2 s)) =
      p ((duskinNerve M).d1_2 s) := fun s =>
    (f.map_mul (cl M s.X01) (cl M s.X12)).symm.trans (congrArg f.toFun (edge M s.cell))
  have respects : ∀ u v, Pi1Rel (duskinNerve M) u v → ev H p u = ev H p v := by
    intro u v r
    cases r <;> simp only [evAppend, ev, H.mul_one, H.mul_right_inv, H.mul_left_inv, unit, tri]
  let g : GroupHom (pi1Reduced (duskinNerve M)) H :=
    ⟨Quot.lift (ev H p) respects, rfl, by
      intro a b
      induction a using Quot.ind with | _ u =>
      induction b using Quot.ind with | _ v =>
      exact evAppend H p u v⟩
  have hg : ∀ a, g.toFun ((eta M).toFun a) = f.toFun a := by
    intro a
    induction a using Quot.ind with | _ x => exact H.mul_one (p x)
  refine ⟨g, hg, ?_⟩
  intro k hk
  apply pi1Ind (duskinNerve M) (fun x => k.toFun x = g.toFun x)
  · exact k.map_one.trans g.map_one.symm
  · exact fun a => (hk (cl M a)).trans (hg (cl M a)).symm
  · intro a ha
    rw [mapInv, mapInv, ha]
  · intro a b ha hb
    rw [k.map_mul, g.map_mul, ha, hb]

private theorem streetTrivial (B : BraidedMonoidalCat)
    (x y : (pi1Reduced (streetNerve B)).Carrier) : x = y := by
  let G := pi1Reduced (streetNerve B)
  have h : ∀ a : G.Carrier, a = G.one := by
    apply pi1Ind (streetNerve B) (fun a => a = G.one)
    · rfl
    · intro a
      cases a
      exact Quot.sound (Pi1Rel.degen (X := streetNerve B) [] [] ())
    · intro a ha
      exact (G.mul_one _).symm.trans
        ((congrArg (G.mul (G.inv a)) ha.symm).trans (G.mul_left_inv a))
    · intro a b ha hb
      exact (congrArg (fun z => G.mul z b) ha).trans ((G.one_mul b).trans hb)
  exact (h x).trans (h y).symm

private def shift (B : BraidedMonoidalCat) :
    GroupIso (pi1Reduced (duskinNerve B.mon)) (pi2DoubleReduced (streetNerve B)) where
  toHom := {
    toFun := Quot.lift (Quot.mk (Pi2Rel (streetNerve B))) (by
      intro x y h
      cases h with
      | cancel_pos_neg u v a => exact Quot.sound (Pi2Rel.cancel_pos_neg (X := streetNerve B) u v a)
      | cancel_neg_pos u v a => exact Quot.sound (Pi2Rel.cancel_neg_pos (X := streetNerve B) u v a)
      | degen u v a => exact Quot.sound (Pi2Rel.degen0 (X := streetNerve B) u v ())
      | simplex2 u v s =>
        let t : Street3 B := ⟨s.X12, s.X01, s.X02, B.mon.unit,
          B.mon.cat.comp s.cell (B.mon.ruBwd s.X02)⟩
        refine (Quot.sound (Pi2Rel.simplex3 (X := streetNerve B) u v t)).trans ?_
        let w : List (SignedGen (streetNerve B).S2) := u
        let z : (streetNerve B).S2 := s.X02
        have h := Quot.sound (Pi2Rel.degen0 (X := streetNerve B) (w ++ [pos z]) v ())
        rw [List.append_assoc w [pos z] [pos ((streetNerve B).s0_1 ())]] at h
        exact h)
    map_one := rfl
    map_mul := by
      intro a b
      induction a using Quot.ind with | _ u =>
      induction b using Quot.ind with | _ v => rfl
  }
  invHom := {
    toFun := Quot.lift (Quot.mk (Pi1Rel (duskinNerve B.mon))) (by
      intro x y h
      cases h with
      | cancel_pos_neg u v a => exact Quot.sound (Pi1Rel.cancel_pos_neg (X := duskinNerve B.mon) u v a)
      | cancel_neg_pos u v a => exact Quot.sound (Pi1Rel.cancel_neg_pos (X := duskinNerve B.mon) u v a)
      | degen0 u v a | degen1 u v a =>
        exact Quot.sound (Pi1Rel.degen (X := duskinNerve B.mon) u v ())
      | simplex3 u v t =>
        let z := B.mon.tensorObj t.X013 t.X123
        let s : Duskin2 B.mon := ⟨t.X023, t.X012, z, t.cell⟩
        let r : Duskin2 B.mon := ⟨t.X013, t.X123, z, B.mon.cat.id z⟩
        exact (Quot.sound (Pi1Rel.simplex2 (X := duskinNerve B.mon) u v s)).trans
          (Quot.sound (Pi1Rel.simplex2 (X := duskinNerve B.mon) u v r)).symm)
    map_one := rfl
    map_mul := by
      intro a b
      induction a using Quot.ind with | _ u =>
      induction b using Quot.ind with | _ v => rfl
  }
  left_inv := fun a => by induction a using Quot.ind with | _ w => rfl
  right_inv := fun a => by induction a using Quot.ind with | _ w => rfl

private theorem streetComm (B : BraidedMonoidalCat)
    (a b : (pi2DoubleReduced (streetNerve B)).Carrier) :
    (pi2DoubleReduced (streetNerve B)).mul a b =
    (pi2DoubleReduced (streetNerve B)).mul b a := by
  let X := duskinNerve B.mon
  let G := pi1Reduced X
  letI := groupOf G
  have extend (x : G.Carrier) (h : ∀ y, Commute x (gen X y)) :
      ∀ y, Commute x y :=
    pi1Ind X (fun y => Commute x y) (Commute.one_right x) h
      (fun _ hu => hu.inv_right) (fun _ _ hu hv => hu.mul_right hv)
  have pair (x y : X.S1) : Commute (gen X x) (gen X y) := by
    let s : Duskin2 B.mon := ⟨x, y, B.mon.tensorObj y x, B.braidFwd x y⟩
    let r : Duskin2 B.mon := ⟨y, x, B.mon.tensorObj y x, B.mon.cat.id _⟩
    exact (Quot.sound (Pi1Rel.simplex2 (X := X) [] [] s)).trans
      (Quot.sound (Pi1Rel.simplex2 (X := X) [] [] r)).symm
  have hc (x y : G.Carrier) : G.mul x y = G.mul y x :=
    (extend x (fun z => (extend _ (pair z) x).symm) y).eq
  let e := shift B
  have hm := congrArg e.toHom.toFun (hc (e.invHom.toFun a) (e.invHom.toFun b))
  erw [e.toHom.map_mul, e.toHom.map_mul, e.right_inv, e.right_inv] at hm
  exact hm

private def transfer {B : BraidedMonoidalCat} {H : GroupObj}
    (e : GroupIso (pi1Reduced (duskinNerve B.mon)) H) :
    GroupIso (pi2DoubleReduced (streetNerve B)) H :=
  let s := shift B
  ⟨comp e.toHom s.invHom, comp s.toHom e.invHom,
    fun x => (congrArg s.toHom.toFun (e.left_inv _)).trans (s.right_inv x),
    fun y => (congrArg e.toHom.toFun (s.left_inv _)).trans (e.right_inv y)⟩

private def discreteIso (M : MonoidObj) (h : ∀ a b, M.mul a b = M.mul b a) :
    MonoidIso (pi0Monoid (discreteBraidedCat M h).mon) M where
  toHom := {
    toFun := Quot.lift id (by
      intro a b r
      cases r with
      | edge e => exact e.hom.down)
    map_one := rfl
    map_mul := by
      intro a b
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y => rfl
  }
  invHom := ⟨cl (discreteBraidedCat M h).mon, rfl, fun _ _ => rfl⟩
  left_inv := fun a => by induction a using Quot.ind with | _ x => rfl
  right_inv := fun _ => rfl

private theorem natCompletion :
    IsGroupCompletion natMonoid intGroup ⟨Int.ofNat, rfl, fun _ _ => rfl⟩ := by
  intro H f
  letI := groupOf H
  let t := f.toFun (1 : Nat)
  let power : Int → H.Carrier := fun z => t ^ z
  let g : GroupHom intGroup H := ⟨power, zpow_zero t,
    fun a b => zpow_add t a b⟩
  have hf (n : Nat) : f.toFun n = t ^ n := by
    induction n with
    | zero => exact f.map_one.trans (pow_zero t).symm
    | succ n ih =>
      exact (f.map_mul n (1 : Nat)).trans
        ((congrArg (fun z => z * t) ih).trans (pow_succ t n).symm)
  have hg (n : Nat) : g.toFun (Int.ofNat n) = f.toFun n :=
    (zpow_natCast t n).trans (hf n).symm
  refine ⟨g, hg, ?_⟩
  intro k hk x
  have eq (n : Nat) : k.toFun (Int.ofNat n) = g.toFun (Int.ofNat n) :=
    (hk n).trans (hg n).symm
  cases x with
  | ofNat n => exact eq n
  | negSucc n =>
    let a : intGroup.Carrier := Int.ofNat (n + 1)
    exact (mapInv k a).trans ((congrArg H.inv (eq (n + 1))).trans (mapInv g a).symm)

private def kOne (A : AbGroupObj) :
    SimplicialIso3 (duskinNerve (discreteBraidedCat A.toMonoidObj A.mul_comm).mon) (emK1 A) where
  f0 := id
  g0 := id
  f1 := id
  g1 := id
  f2 := fun s => ⟨s.X01, s.X12, s.X02, s.cell.down⟩
  g2 := fun s => ⟨s.a01, s.a12, s.a02, ⟨s.cocycle⟩⟩
  f3 := fun t => ⟨t.X01, t.X12, t.X23, t.X02, t.X13, t.X03,
    t.c012.down, t.c123.down, t.c023.down, t.c013.down⟩
  g3 := fun t => ⟨t.a01, t.a12, t.a23, t.a02, t.a13, t.a03,
    ⟨t.c012⟩, ⟨t.c123⟩, ⟨t.c023⟩, ⟨t.c013⟩, rfl⟩
  fg0 := fun _ => rfl
  gf0 := fun _ => rfl
  fg1 := fun _ => rfl
  gf1 := fun _ => rfl
  fg2 := fun _ => rfl
  gf2 := fun _ => rfl
  fg3 := fun _ => rfl
  gf3 := fun _ => rfl
  map_d0_1 := fun _ => rfl
  map_d1_1 := fun _ => rfl
  map_s0_0 := fun _ => rfl
  map_d0_2 := fun _ => rfl
  map_d1_2 := fun _ => rfl
  map_d2_2 := fun _ => rfl
  map_s0_1 := fun _ => rfl
  map_s1_1 := fun _ => rfl
  map_d0_3 := fun _ => rfl
  map_d1_3 := fun _ => rfl
  map_d2_3 := fun _ => rfl
  map_d3_3 := fun _ => rfl

private def kTwo (A : AbGroupObj) :
    SimplicialIso3 (streetNerve (discreteBraidedCat A.toMonoidObj A.mul_comm)) (emK2 A) where
  f0 := id
  g0 := id
  f1 := id
  g1 := id
  f2 := id
  g2 := id
  f3 := fun t => ⟨t.X012, t.X023, t.X013, t.X123, t.cell.down⟩
  g3 := fun t => ⟨t.a012, t.a023, t.a013, t.a123, ⟨t.cocycle⟩⟩
  fg0 := fun _ => rfl
  gf0 := fun _ => rfl
  fg1 := fun _ => rfl
  gf1 := fun _ => rfl
  fg2 := fun _ => rfl
  gf2 := fun _ => rfl
  fg3 := fun _ => rfl
  gf3 := fun _ => rfl
  map_d0_1 := fun _ => rfl
  map_d1_1 := fun _ => rfl
  map_s0_0 := fun _ => rfl
  map_d0_2 := fun _ => rfl
  map_d1_2 := fun _ => rfl
  map_d2_2 := fun _ => rfl
  map_s0_1 := fun _ => rfl
  map_s1_1 := fun _ => rfl
  map_d0_3 := fun _ => rfl
  map_d1_3 := fun _ => rfl
  map_d2_3 := fun _ => rfl
  map_d3_3 := fun _ => rfl

end OMA.S_mo_401180.Helpers

open OMA.S_mo_401180 OMA.S_mo_401180.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_401180.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    refine ⟨?_, eta M, completion M, bij (completion M)⟩
    intro x y
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    cases a
    cases b
    rfl
  · intro B
    refine ⟨?_, ?_, streetTrivial B, streetComm B, ⟨shift B⟩⟩
    · intro a b
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      exact edge B.mon (B.braidFwd x y)
    · intro x y
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      cases a
      cases b
      rfl
  · let C := discreteBraidedCat natMonoid Nat.add_comm
    let d := discreteIso natMonoid Nat.add_comm
    obtain ⟨e⟩ := compareCompletions d (completion C.mon) natCompletion
    refine ⟨⟨d⟩, ?_, ⟨e⟩, ⟨transfer (B := C) e⟩⟩
    intro h
    obtain ⟨y, hy, _⟩ := h (cl C.mon (1 : Nat))
    have z := (d.toHom.map_mul _ _).symm.trans
      ((congrArg d.toHom.toFun hy).trans d.toHom.map_one)
    let n : Nat := d.toHom.toFun y
    change 1 + n = 0 at z
    omega
  · intro A
    let C := discreteBraidedCat A.toMonoidObj A.mul_comm
    have self : IsGroupCompletion A.toMonoidObj A.toGroupObj ⟨id, rfl, fun _ _ => rfl⟩ := by
      intro H f
      exact ⟨⟨f.toFun, f.map_one, f.map_mul⟩, fun _ => rfl, fun _ h => h⟩
    obtain ⟨e⟩ := compareCompletions (discreteIso A.toMonoidObj A.mul_comm)
      (completion C.mon) self
    refine ⟨?_, ⟨kOne A⟩, ⟨kTwo A⟩, ⟨e⟩, ⟨transfer (B := C) e⟩⟩
    intro x
    induction x using Quot.ind with | _ a =>
    exact ⟨cl C.mon (A.inv a), congrArg (cl C.mon) (A.mul_right_inv a),
      congrArg (cl C.mon) (A.mul_left_inv a)⟩
