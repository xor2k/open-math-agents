import OMAStatements.S_mo_432305

open OMA.S_mo_432305

namespace JacobianProof

variable {G A : AbGroup}

private lemma az (H : AbGroup) (x : H.carrier) : H.add x H.zero = x := by
  rw [H.add_comm, H.zero_add]

private lemma an (H : AbGroup) (x : H.carrier) : H.add x (H.neg x) = H.zero := by
  rw [H.add_comm, H.add_left_neg]

private lemma cancel (H : AbGroup) {x y z : H.carrier}
    (h : H.add x z = H.add y z) : x = y := by
  have e := congrArg (fun t => H.add t (H.neg z)) h
  rw [H.add_assoc, H.add_assoc, an, az, az] at e
  exact e

private lemma hz (f : AbHom G A) : f.toFun G.zero = A.zero := by
  apply cancel A (z := f.toFun G.zero)
  rw [← f.map_add, G.zero_add, A.zero_add]

private lemma selfDiff (T : GmTorsor G) (x : T.carrier) : T.diff x x = G.zero := by
  have h := T.diff_act G.zero x
  rw [T.act_zero] at h
  exact h

variable {S T : GmTorsor G}

private def based (S T : GmTorsor G) (x : S.carrier) (y : T.carrier) : TorsorHom S T where
  toFun z := T.act (S.diff z x) y
  map_act g z := by
    have e : S.act g z = S.act (G.add g (S.diff z x)) x := by
      rw [S.act_add, S.act_diff]
    rw [e, S.diff_act, T.act_add]

private lemma basedAt (x : S.carrier) (y : T.carrier) :
    (based S T x y).toFun x = y := by
  dsimp only [based]
  rw [selfDiff, T.act_zero]

private lemma preservesDiff (f : TorsorHom S T) (x y : S.carrier) :
    T.diff (f.toFun x) (f.toFun y) = S.diff x y := by
  calc
    _ = T.diff (f.toFun (S.act (S.diff x y) y)) (f.toFun y) := by rw [S.act_diff]
    _ = _ := by rw [f.map_act, T.diff_act]

private lemma injective (f : TorsorHom S T) {x y : S.carrier}
    (h : f.toFun x = f.toFun y) : x = y := by
  have d := preservesDiff f x y
  rw [h, selfDiff] at d
  rw [← S.act_diff x y, ← d, S.act_zero]

private lemma homExt (f k : TorsorHom S T) (x : S.carrier)
    (h : f.toFun x = k.toFun x) : f = k := by
  have e : f.toFun = k.toFun := by
    funext y
    rw [← S.act_diff y x, f.map_act, k.map_act, h]
  cases f
  cases k
  cases e
  rfl

variable {L M : MultLineBundle G A}

private def reverseIso (i : MultLineBundleIso L M) : MultLineBundleIso M L :=
  let f := fun a => based (M.fiber a) (L.fiber a)
    ((i.fiberIso a).toFun (L.fiber a).base) (L.fiber a).base
  have r : ∀ a x, (i.fiberIso a).toFun ((f a).toFun x) = x := by
    intro a x
    dsimp only [f, based]
    rw [(i.fiberIso a).map_act, (M.fiber a).act_diff]
  { fiberIso := f
    map_mul := fun a b x y => by
      apply injective (i.fiberIso (A.add a b))
      rw [r, i.map_mul, r, r]
    map_unit := by
      apply injective (i.fiberIso A.zero)
      rw [r, i.map_unit] }

private def recover (E : AbExtension G A) : ExtCongruent (picToExt (extToPic E)) E :=
  let f : AbHom (picToExt (extToPic E)).E E.E := ⟨fun x => x.2.1, fun _ _ => rfl⟩
  let k : E.E.carrier → (picToExt (extToPic E)).E.carrier :=
    fun e => ⟨E.proj.toFun e, ⟨e, rfl⟩⟩
  have left : ∀ x, k (f.toFun x) = x := by
    rintro ⟨a, e, h⟩
    change E.proj.toFun e = a at h
    subst a
    rfl
  { toHom := f
    invHom := ⟨k, fun x y => (left ((picToExt (extToPic E)).E.add (k x) (k y)))⟩
    left_inv := left
    right_inv := fun _ => rfl
    comm_incl := fun g => az E.E (E.incl.toFun g)
    comm_proj := fun x => x.2.2 }

-- A multiplicative family over the projection is equivariant once it agrees
-- with the inclusion on the fiber of zero.
private def over (L : MultLineBundle G A) (E : AbExtension G A)
    (f : ∀ a, (L.fiber a).carrier → E.E.carrier)
    (p : ∀ a x, E.proj.toFun (f a x) = a)
    (m : ∀ a b x y, f (A.add a b) (L.mul a b x y) = E.E.add (f a x) (f b y))
    (i : ∀ g, f A.zero ((L.fiber A.zero).act g L.unit) = E.incl.toFun g) :
    MultLineBundleIso L (extToPic E) where
  fiberIso a :=
    { toFun := fun x => ⟨f a x, p a x⟩
      map_act := fun g x => by
        apply Subtype.ext
        change f a ((L.fiber a).act g x) = E.E.add (E.incl.toFun g) (f a x)
        have tr : ∀ {u v : A.carrier} (h : u = v) (z : (L.fiber u).carrier),
            f u ((L.fiber u).act g z) = f v ((L.fiber v).act g (h ▸ z)) := by
          intro u v h z
          cases h
          rfl
        rw [← i, ← m, L.mul_act_left, tr (A.zero_add a), L.mul_unit_left] }
  map_mul a b x y := Subtype.ext (m a b x y)
  map_unit := by
    have h := i G.zero
    rw [(L.fiber A.zero).act_zero, hz] at h
    exact Subtype.ext h

private def bundleBack (L : MultLineBundle G A) :
    MultLineBundleIso (extToPic (picToExt L)) L :=
  reverseIso (over L (picToExt L) (fun a x => ⟨a, x⟩)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl))

private def baer (E F : AbExtension G A) :
    MultLineBundleIso (extToPic (BaerSum E F)) (TensorMult (extToPic E) (extToPic F)) := by
  apply reverseIso
  let f : ∀ a, ((TensorMult (extToPic E) (extToPic F)).fiber a).carrier →
      (BaerSum E F).E.carrier := fun a =>
    Quot.lift (fun p => Quot.mk (BaerRel E F) ⟨(p.1.1, p.2.1), p.1.2.trans p.2.2.symm⟩)
      (by
        intro x y h
        cases h with
        | step g s t =>
          exact Quot.sound (BaerRel.step (E₁ := E) (E₂ := F) g
            ⟨(s.1, t.1), s.2.trans t.2.symm⟩))
  refine over _ _ f ?_ ?_ ?_
  · intro a x
    induction x using Quot.ind with
    | _ p => exact p.1.2
  · intro a b x y
    induction x using Quot.ind with
    | _ p =>
      induction y using Quot.ind with
      | _ q => rfl
  · intro g
    apply congrArg (Quot.mk (BaerRel E F))
    exact Subtype.ext (Prod.ext (az E.E (E.incl.toFun g)) rfl)

private lemma splits (E : AbExtension G A) :
    ExtSplits E ↔ Nonempty (MultLineBundleIso (extToPic E) (TrivialMultLineBundle G A)) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨reverseIso (over (TrivialMultLineBundle G A) E
      (fun a x => E.E.add (E.incl.toFun x) (s.toFun a)) ?_ ?_ ?_)⟩
    · intro a x
      change G.carrier at x
      rw [E.proj.map_add, E.proj_incl, A.zero_add, hs]
    · intro a b x y
      change G.carrier at x y
      dsimp only [TrivialMultLineBundle]
      rw [E.incl.map_add, s.map_add, E.E.add_assoc, E.E.add_assoc,
        ← E.E.add_assoc (E.incl.toFun y), E.E.add_comm (E.incl.toFun y), E.E.add_assoc]
    · intro g
      dsimp only [TrivialMultLineBundle]
      rw [az, hz, az]
  · rintro ⟨i⟩
    let j := reverseIso i
    refine ⟨⟨fun a => ((j.fiberIso a).toFun G.zero).1, ?_⟩,
      fun a => ((j.fiberIso a).toFun G.zero).2⟩
    intro a b
    have h := j.map_mul a b G.zero G.zero
    dsimp only [TrivialMultLineBundle] at h
    rw [G.zero_add] at h
    exact congrArg Subtype.val h

private def pairing (S T : GmTorsor G) :
    (TensorTorsor S (DualTorsor T)).carrier → TorsorHom T S :=
  Quot.lift (fun p => based T S p.2 p.1) (by
    intro x y h
    cases h with
    | step g s t =>
      change T.carrier at t
      change based T S t (S.act g s) = based T S (T.act (G.neg g) t) s
      apply homExt _ _ (T.act (G.neg g) t)
      rw [(based T S t _).map_act, basedAt, basedAt, ← S.act_add,
        G.add_left_neg, S.act_zero])

variable (D : SmoothCurveJacobianData) (p q : D.X)

private lemma conjugation (a : D.JX.carrier) (u : D.Gm.carrier)
    (f : TorsorHom ((D.P q).fiber a) ((D.P p).fiber a)) :
    conjGluing D p q a u f = f := by
  apply homExt _ _ ((D.P q).fiber a).base
  dsimp only [conjGluing]
  rw [f.map_act, ← ((D.P p).fiber a).act_add, an, ((D.P p).fiber a).act_zero]

private lemma glueMul (a b : D.JX.carrier)
    (f : TorsorHom ((D.P q).fiber a) ((D.P p).fiber a))
    (k : TorsorHom ((D.P q).fiber b) ((D.P p).fiber b))
    (x : ((D.P q).fiber a).carrier) (y : ((D.P q).fiber b).carrier) :
    (mulGluing D p q a b f k).toFun ((D.P q).mul a b x y) =
      (D.P p).mul a b (f.toFun x) (k.toFun y) := by
  dsimp only [mulGluing]
  rw [← ((D.P q).fiber a).act_diff x ((D.P q).fiber a).base,
    ← ((D.P q).fiber b).act_diff y ((D.P q).fiber b).base,
    (D.P q).mul_act_left, (D.P q).mul_act_right,
    ← ((D.P q).fiber (D.JX.add a b)).act_add,
    ((D.P q).fiber (D.JX.add a b)).diff_act,
    f.map_act, k.map_act, (D.P p).mul_act_left, (D.P p).mul_act_right,
    ((D.P p).fiber (D.JX.add a b)).act_add]

private def nodal :
    MultLineBundleIso (extToPic (NodalJacExt D p q))
      (TensorMult (D.P p) (DualMult (D.P q))) := by
  apply reverseIso
  refine over _ _ (fun a z => ⟨a, pairing ((D.P p).fiber a) ((D.P q).fiber a) z⟩)
    (fun _ _ => rfl) ?_ ?_
  · intro a b x y
    induction x using Quot.ind with
    | _ s =>
      induction y using Quot.ind with
      | _ t =>
        change ((D.P p).fiber a).carrier × ((D.P q).fiber a).carrier at s
        change ((D.P p).fiber b).carrier × ((D.P q).fiber b).carrier at t
        rcases s with ⟨s₁, s₂⟩
        rcases t with ⟨t₁, t₂⟩
        apply congrArg (Sigma.mk (D.JX.add a b))
        apply homExt _ _ ((D.P q).mul a b s₂ t₂)
        dsimp only [pairing, TensorMult, DualMult]
        rw [glueMul, basedAt, basedAt, basedAt]
  · intro g
    apply congrArg (Sigma.mk D.JX.zero)
    apply homExt _ _ (D.P q).unit
    dsimp only [pairing, TensorMult, TensorTorsor, DualMult, NodalJacExt, unitGluing]
    rw [basedAt, selfDiff, az]

private lemma formula :
    ajDualMap D (extToPic (NodalJacExt D p q)) =
      D.JX.add (D.aj p) (D.JX.neg (D.aj q)) := by
  unfold ajDualMap
  rw [D.classX_iso (D.pullbackAJ_iso (nodal D p q)), D.pullbackAJ_tensor,
    D.pullbackAJ_dual, D.classX_iso (D.poincare_symmetry p), D.poincareSlice_class,
    D.classX_iso (D.poincare_symmetry q), D.poincareSlice_class]

private lemma shift (H : AbGroup) (x y z : H.carrier) :
    H.add (H.add x z) (H.neg (H.add y z)) = H.add x (H.neg y) := by
  apply cancel H (z := H.add y z)
  rw [H.add_assoc, H.add_left_neg, az, H.add_assoc x (H.neg y),
    ← H.add_assoc (H.neg y), H.add_left_neg, H.zero_add]

private lemma criterion : ExtSplits (NodalJacExt D p q) ↔ D.aj p = D.aj q := by
  rw [splits]
  have h := formula D p q
  unfold ajDualMap at h
  constructor
  · rintro ⟨i⟩
    rw [D.classX_iso (D.pullbackAJ_iso i), D.pullbackAJ_triv] at h
    apply cancel D.JX (z := D.JX.neg (D.aj q))
    rw [← h, an]
  · intro e
    apply D.pullbackAJ_inj
    rw [h, e, an, D.pullbackAJ_triv]

-- Over the group of order two, a bundle is determined by the square
-- of any lift of the nonzero element.
private abbrev B : AbGroup where
  carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide

private abbrev U : GmTorsor B where
  carrier := Bool
  act := xor
  diff := xor
  base := false
  act_zero := by decide
  act_add := by decide
  act_diff := by decide
  diff_act := by decide

private def twisted : MultLineBundle B B where
  fiber := fun _ => U
  mul := fun a b x y => xor (xor x y) (a && b)
  unit := false
  mul_act_left := by decide
  mul_act_right := by decide
  mul_assoc := by decide
  mul_comm := by decide
  mul_unit_left := by decide

private def square (K : MultLineBundle B B) : Bool :=
  (K.fiber false).diff (K.mul true true (K.fiber true).base (K.fiber true).base) K.unit

private lemma squareAt (K : MultLineBundle B B) (x : (K.fiber true).carrier) :
    (K.fiber false).diff (K.mul true true x x) K.unit = square K := by
  let g := (K.fiber true).diff x (K.fiber true).base
  have e : x = (K.fiber true).act g (K.fiber true).base :=
    ((K.fiber true).act_diff _ _).symm
  have gg : B.add g g = B.zero := B.add_left_neg g
  unfold square
  rw [e, K.mul_act_left, K.mul_act_right, ← (K.fiber (B.add true true)).act_add,
    gg, (K.fiber (B.add true true)).act_zero]

private lemma squareIso {K N : MultLineBundle B B} (i : MultLineBundleIso K N) :
    square K = square N := by
  rw [← squareAt N ((i.fiberIso true).toFun (K.fiber true).base),
    ← i.map_mul, ← i.map_unit]
  exact (preservesDiff (i.fiberIso false) _ _).symm

private lemma testMul (f : ∀ a, TorsorHom (L.fiber a) (M.fiber a))
    (a b : A.carrier) (s : (L.fiber a).carrier) (t : (L.fiber b).carrier)
    (h : (f (A.add a b)).toFun (L.mul a b s t) =
      M.mul a b ((f a).toFun s) ((f b).toFun t)) (x : (L.fiber a).carrier)
    (y : (L.fiber b).carrier) :
    (f (A.add a b)).toFun (L.mul a b x y) =
      M.mul a b ((f a).toFun x) ((f b).toFun y) := by
  rw [← (L.fiber a).act_diff x s, ← (L.fiber b).act_diff y t,
    L.mul_act_left, L.mul_act_right, (f (A.add a b)).map_act, (f (A.add a b)).map_act,
    (f a).map_act, (f b).map_act, M.mul_act_left, M.mul_act_right, h]

private def point (K : MultLineBundle B B) : ∀ a : Bool, (K.fiber a).carrier
  | false => K.unit
  | true => (K.fiber true).base

private lemma pointMul (K : MultLineBundle B B) (a b : Bool) :
    K.mul a b (point K a) (point K b) =
      (K.fiber (B.add a b)).act (if a && b then square K else false)
        (point K (B.add a b)) := by
  cases a <;> cases b
  · exact (K.mul_unit_left false K.unit).trans ((K.fiber false).act_zero K.unit).symm
  · exact (K.mul_unit_left true _).trans ((K.fiber true).act_zero (point K true)).symm
  · exact (K.mul_comm true false (point K true) K.unit).trans
      ((K.mul_unit_left true _).trans ((K.fiber true).act_zero (point K true)).symm)
  · exact ((K.fiber false).act_diff _ K.unit).symm

private def classify {K N : MultLineBundle B B} (h : square K = square N) :
    MultLineBundleIso K N :=
  let f := fun a => based (K.fiber a) (N.fiber a) (point K a) (point N a)
  have e : ∀ a, (f a).toFun (point K a) = point N a := fun _ => basedAt _ _
  { fiberIso := f
    map_unit := e false
    map_mul := fun a b => testMul f a b (point K a) (point K b) (by
      rw [pointMul, (f (B.add a b)).map_act, e, e, e, pointMul, h]) }

private def curve : SmoothCurveJacobianData where
  Gm := B
  X := Bool
  p0 := false
  JX := B
  aj := id
  aj_p0 := rfl
  P := fun q => if q then twisted else TrivialMultLineBundle B B
  P_p0_triv := classify rfl
  LineBundleOnX := Bool
  IsoX := Eq
  classX := id
  classX_iso := id
  pullbackAJ := square
  pullbackAJ_iso := squareIso
  pullbackAJ_tensor := fun _ _ => rfl
  pullbackAJ_dual := fun _ => rfl
  pullbackAJ_triv := rfl
  pullbackAJ_inj := fun h => ⟨classify h⟩
  poincareSlice := id
  poincareSlice_class := fun _ => rfl
  poincare_symmetry := by intro x; cases x <;> rfl

end JacobianProof

open JacobianProof

theorem OMA.solution : type_of% @OMA.S_mo_432305.main := by
  refine ⟨fun _ _ E => ⟨recover E⟩, fun _ _ L => ⟨bundleBack L⟩,
    fun _ _ E F => ⟨baer E F⟩, fun _ _ E => splits E, conjugation,
    fun D p q => ⟨nodal D p q⟩, formula,
    fun D p q r => shift D.JX (D.aj p) (D.aj q) (D.JX.neg (D.aj r)), criterion, ?_⟩
  have h : curve.aj true ≠ curve.aj false := by
    change true ≠ false
    decide
  exact ⟨curve, true, false, h, fun s => h ((criterion curve true false).mp s),
    (criterion curve true true).mpr rfl⟩
