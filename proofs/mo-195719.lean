import OMAStatements.S_mo_195719

namespace OMA.S_mo_195719.Proof
open OMA.S_mo_195719

variable {k : FieldK}

theorem add_zero' (M : KtMod k) (a : M.Carrier) : M.add a M.zero = a := by
  rw [M.add_comm]; exact M.zero_add a

theorem add_neg' (M : KtMod k) (a : M.Carrier) : M.add a (M.neg a) = M.zero := by
  rw [M.add_comm]; exact M.add_left_neg a

theorem add_lcancel (M : KtMod k) {a b c : M.Carrier} (h : M.add a b = M.add a c) : b = c := by
  have h2 := congrArg (M.add (M.neg a)) h
  rwa [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2

theorem eq_of_sub (M : KtMod k) {a b : M.Carrier} (h : M.add a (M.neg b) = M.zero) : a = b := by
  have h2 : M.add (M.add a (M.neg b)) b = M.add M.zero b := by rw [h]
  rwa [M.add_assoc, M.add_left_neg, add_zero', M.zero_add] at h2

theorem smul_zero' (M : KtMod k) (c : k.Carrier) : M.smul c M.zero = M.zero := by
  apply add_lcancel M (a := M.smul c M.zero)
  rw [← M.smul_add, M.zero_add, add_zero']

theorem tAct_zero' (M : KtMod k) : M.tAct M.zero = M.zero := by
  apply add_lcancel M (a := M.tAct M.zero)
  rw [← M.tAct_add, M.zero_add, add_zero']

theorem neg_eq' (M : KtMod k) {a b : M.Carrier} (h : M.add a b = M.zero) : M.neg a = b := by
  apply add_lcancel M (a := a)
  rw [add_neg', h]

theorem neg_zero' (M : KtMod k) : M.neg M.zero = M.zero := neg_eq' M (M.zero_add _)

theorem hom_zero {A B : KtMod k} (f : KtHom A B) : f.toFun A.zero = B.zero := by
  apply add_lcancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, add_zero']

theorem hom_neg {A B : KtMod k} (f : KtHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) :=
  (neg_eq' B (by rw [← f.map_add, add_neg', hom_zero])).symm

theorem smul_neg' (M : KtMod k) (c : k.Carrier) (a : M.Carrier) :
    M.smul c (M.neg a) = M.neg (M.smul c a) :=
  (neg_eq' M (by rw [← M.smul_add, add_neg', smul_zero'])).symm

theorem tAct_neg' (M : KtMod k) (a : M.Carrier) :
    M.tAct (M.neg a) = M.neg (M.tAct a) :=
  (neg_eq' M (by rw [← M.tAct_add, add_neg', tAct_zero'])).symm

theorem add4 (M : KtMod k) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc a c]

theorem neg_add' (M : KtMod k) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  apply neg_eq'
  rw [add4, add_neg', add_neg', M.zero_add]

theorem tPow_add (M : KtMod k) (m n : Nat) (x : M.Carrier) :
    tPow M (m + n) x = tPow M m (tPow M n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; show M.tAct _ = M.tAct _; rw [ih]

theorem hom_tPow {A B : KtMod k} (f : KtHom A B) (n : Nat) (x : A.Carrier) :
    f.toFun (tPow A n x) = tPow B n (f.toFun x) := by
  induction n with
  | zero => rfl
  | succ n ih => show f.toFun (A.tAct _) = B.tAct _; rw [f.map_tAct, ih]

theorem tPow_zero' (M : KtMod k) (n : Nat) : tPow M n M.zero = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih => show M.tAct _ = _; rw [ih, tAct_zero']

theorem split_ker {B C : KtMod k} (p : KtHom B C) (s : KtHom C B)
    (hs : ∀ c, p.toFun (s.toFun c) = c) (b : B.Carrier) :
    p.toFun (B.add b (B.neg (s.toFun (p.toFun b)))) = C.zero := by
  rw [p.map_add, hom_neg, hs, add_neg']

noncomputable def rr {A B C : KtMod k} (i : KtHom A B) (p : KtHom B C) (h : IsShortExact i p)
    (s : KtHom C B) (hs : ∀ c, p.toFun (s.toFun c) = c) (b : B.Carrier) : A.Carrier :=
  Classical.choose ((h.2.2 _).1 (split_ker p s hs b))

theorem rr_spec {A B C : KtMod k} (i : KtHom A B) (p : KtHom B C) (h : IsShortExact i p)
    (s : KtHom C B) (hs : ∀ c, p.toFun (s.toFun c) = c) (b : B.Carrier) :
    i.toFun (rr i p h s hs b) = B.add b (B.neg (s.toFun (p.toFun b))) :=
  Classical.choose_spec ((h.2.2 _).1 (split_ker p s hs b))

noncomputable def splitIso {A B C : KtMod k} (i : KtHom A B) (p : KtHom B C) (h : IsShortExact i p)
    (s : KtHom C B) (hs : ∀ c, p.toFun (s.toFun c) = c) : KtIso B (DirectSum A C) where
  toHom :=
    { toFun := fun b => (rr i p h s hs b, p.toFun b)
      map_add := fun x y => Prod.ext (h.1 _ _ (by
          show i.toFun (rr i p h s hs (B.add x y)) = i.toFun (A.add (rr i p h s hs x) (rr i p h s hs y))
          rw [i.map_add, rr_spec, rr_spec, rr_spec, p.map_add, s.map_add, neg_add', add4]))
        (p.map_add x y)
      map_smul := fun c x => Prod.ext (h.1 _ _ (by
          show i.toFun (rr i p h s hs (B.smul c x)) = i.toFun (A.smul c (rr i p h s hs x))
          rw [i.map_smul, rr_spec, rr_spec, p.map_smul, s.map_smul, B.smul_add, smul_neg']))
        (p.map_smul c x)
      map_tAct := fun x => Prod.ext (h.1 _ _ (by
          show i.toFun (rr i p h s hs (B.tAct x)) = i.toFun (A.tAct (rr i p h s hs x))
          rw [i.map_tAct, rr_spec, rr_spec, p.map_tAct, s.map_tAct, B.tAct_add, tAct_neg']))
        (p.map_tAct x) }
  invHom :=
    { toFun := fun q => B.add (i.toFun q.1) (s.toFun q.2)
      map_add := fun x y => by
        show B.add (i.toFun (A.add x.1 y.1)) (s.toFun (C.add x.2 y.2)) =
          B.add (B.add (i.toFun x.1) (s.toFun x.2)) (B.add (i.toFun y.1) (s.toFun y.2))
        rw [i.map_add, s.map_add, add4]
      map_smul := fun c x => by
        show B.add (i.toFun (A.smul c x.1)) (s.toFun (C.smul c x.2)) =
          B.smul c (B.add (i.toFun x.1) (s.toFun x.2))
        rw [i.map_smul, s.map_smul, B.smul_add]
      map_tAct := fun x => by
        show B.add (i.toFun (A.tAct x.1)) (s.toFun (C.tAct x.2)) =
          B.tAct (B.add (i.toFun x.1) (s.toFun x.2))
        rw [i.map_tAct, s.map_tAct, B.tAct_add] }
  left_inv := fun b => by
    show B.add (i.toFun (rr i p h s hs b)) (s.toFun (p.toFun b)) = b
    rw [rr_spec, B.add_assoc, B.add_left_neg, add_zero']
  right_inv := fun q => by
    have hp : p.toFun (B.add (i.toFun q.1) (s.toFun q.2)) = q.2 := by
      rw [p.map_add, (h.2.2 (i.toFun q.1)).2 ⟨q.1, rfl⟩, hs, C.zero_add]
    refine Prod.ext ?_ hp
    apply h.1
    show i.toFun (rr i p h s hs _) = i.toFun q.1
    rw [rr_spec, hp, B.add_assoc, add_neg', add_zero']

def iMap (E : TwoColDoubleComplex k) : KtHom (EInf10 E) (H1Tot E) where
  toFun q := Quotient.liftOn q
    (fun z => (Quotient.mk _ ⟨(E.E01.zero, z.1), hom_zero E.dv01, by
        have hz : E.dv10.toFun z.1 = E.E11.zero := z.2
        show E.dv10.toFun z.1 = E.dh1.toFun E.E01.zero
        rw [hz, hom_zero]⟩ : (H1Tot E).Carrier))
    (by
      intro a b hab
      obtain ⟨x, hx1, hx2⟩ := hab
      apply Quotient.sound
      refine ⟨x, ?_, hx2⟩
      show E.dv00.toFun x = E.E01.add E.E01.zero (E.E01.neg E.E01.zero)
      rw [neg_zero', add_zero']; exact hx1)
  map_add x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (E.E01.zero_add _).symm rfl))
  map_smul c x := by
    refine Quotient.inductionOn x ?_
    intro a
    exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (smul_zero' E.E01 c).symm rfl))
  map_tAct x := by
    refine Quotient.inductionOn x ?_
    intro a
    exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (tAct_zero' E.E01).symm rfl))

def pMap (E : TwoColDoubleComplex k) : KtHom (H1Tot E) (EInf01 E) where
  toFun q := Quotient.liftOn q
    (fun r => (Quotient.mk _ ⟨r.1.1, r.2.1, r.1.2, r.2.2⟩ : (EInf01 E).Carrier))
    (by
      intro a b hab
      obtain ⟨x, hx1, _⟩ := hab
      exact Quotient.sound ⟨x, hx1⟩)
  map_add x y := Quotient.inductionOn₂ x y (fun _ _ => rfl)
  map_smul c x := Quotient.inductionOn x (fun _ => rfl)
  map_tAct x := Quotient.inductionOn x (fun _ => rfl)

theorem part1 (E : TwoColDoubleComplex k) : IsShortExact (iMap E) (pMap E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b hab
    obtain ⟨x, hx1, hx2⟩ := Quotient.exact hab
    apply Quotient.sound
    refine ⟨x, ?_, hx2⟩
    have : E.dv00.toFun x = E.E01.add E.E01.zero (E.E01.neg E.E01.zero) := hx1
    rw [this, neg_zero', add_zero']
  · intro z
    refine Quotient.inductionOn z ?_
    rintro ⟨y, hv, w, hw⟩
    exact ⟨Quotient.mk _ ⟨(y, w), hv, hw⟩, rfl⟩
  · intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨⟨y, z⟩, hy, hz⟩
    have hz' : E.dv10.toFun z = E.dh1.toFun y := hz
    constructor
    · intro h0
      obtain ⟨x, hx⟩ := Quotient.exact h0
      have hx' : E.dv00.toFun x = y := by
        have : E.dv00.toFun x = E.E01.add y (E.E01.neg E.E01.zero) := hx
        rw [this, neg_zero', add_zero']
      have hw : E.dv10.toFun (E.E10.add z (E.E10.neg (E.dh0.toFun x))) = E.E11.zero := by
        rw [E.dv10.map_add, hom_neg, ← E.comm0, hx', hz', add_neg']
      refine ⟨Quotient.mk _ ⟨E.E10.add z (E.E10.neg (E.dh0.toFun x)), hw⟩, ?_⟩
      apply Quotient.sound
      refine ⟨E.E00.neg x, ?_, ?_⟩
      · show E.dv00.toFun (E.E00.neg x) = E.E01.add E.E01.zero (E.E01.neg y)
        rw [hom_neg, hx', E.E01.zero_add]
      · show E.dh0.toFun (E.E00.neg x) =
          E.E10.add (E.E10.add z (E.E10.neg (E.dh0.toFun x))) (E.E10.neg z)
        rw [hom_neg, E.E10.add_comm z, E.E10.add_assoc, add_neg', add_zero']
    · rintro ⟨w, hw⟩
      rw [← hw]
      clear hw
      refine Quotient.inductionOn w ?_
      intro a
      rfl

def zeroHom (A B : KtMod k) : KtHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm
  map_smul c _ := (smul_zero' B c).symm
  map_tAct _ := (tAct_zero' B).symm

def idHom (A : KtMod k) : KtHom A A where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_tAct _ := rfl

def redHom (k : FieldK) : KtHom (ModKt2 k) (ModKt1 k) where
  toFun q := q.1
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_tAct _ := rfl

def Eext (k : FieldK) : TwoColDoubleComplex k where
  E00 := ModKt1 k
  E01 := ModKt1 k
  E02 := ModKt1 k
  E10 := ModKt2 k
  E11 := ModKt1 k
  E12 := ModKt1 k
  dv00 := zeroHom _ _
  dv01 := zeroHom _ _
  dv10 := redHom k
  dv11 := zeroHom _ _
  dh0 := zeroHom _ _
  dh1 := idHom _
  dh2 := zeroHom _ _
  dv0_sq _ := rfl
  dv1_sq _ := rfl
  comm0 _ := rfl
  comm1 _ := rfl

def Esplit (k : FieldK) : TwoColDoubleComplex k where
  E00 := ModKt1 k
  E01 := ModKt1 k
  E02 := ModKt1 k
  E10 := ModKt1 k
  E11 := ModKt1 k
  E12 := ModKt1 k
  dv00 := zeroHom _ _
  dv01 := zeroHom _ _
  dv10 := zeroHom _ _
  dv11 := zeroHom _ _
  dh0 := zeroHom _ _
  dh1 := zeroHom _ _
  dh2 := zeroHom _ _
  dv0_sq _ := rfl
  dv1_sq _ := rfl
  comm0 _ := rfl
  comm1 _ := rfl

def quotIso {M : KtMod k} (N : KtSubmod M) (hN : ∀ x, N.mem x → x = M.zero) {T : KtMod k}
    (e : KtIso M T) : KtIso (QuotMod M N) T where
  toHom :=
    { toFun := fun q => Quotient.liftOn q e.toHom.toFun
        (fun _ _ hab => congrArg _ (eq_of_sub M (hN _ hab)))
      map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => e.toHom.map_add a b)
      map_smul := fun c x => Quotient.inductionOn x (fun a => e.toHom.map_smul c a)
      map_tAct := fun x => Quotient.inductionOn x (fun a => e.toHom.map_tAct a) }
  invHom :=
    { toFun := fun t => Quotient.mk _ (e.invHom.toFun t)
      map_add := fun x y => congrArg (Quotient.mk _) (e.invHom.map_add x y)
      map_smul := fun c x => congrArg (Quotient.mk _) (e.invHom.map_smul c x)
      map_tAct := fun x => congrArg (Quotient.mk _) (e.invHom.map_tAct x) }
  left_inv := fun x => Quotient.inductionOn x (fun a => congrArg (Quotient.mk _) (e.left_inv a))
  right_inv := fun t => e.right_inv t

def isoSymm {A B : KtMod k} (e : KtIso A B) : KtIso B A :=
  ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

def homComp {A B C : KtMod k} (g : KtHom B C) (f : KtHom A B) : KtHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul c x := by rw [f.map_smul, g.map_smul]
  map_tAct x := by rw [f.map_tAct, g.map_tAct]

def isoTrans {A B C : KtMod k} (e : KtIso A B) (e' : KtIso B C) : KtIso A C where
  toHom := homComp e'.toHom e.toHom
  invHom := homComp e.invHom e'.invHom
  left_inv x := by
    show e.invHom.toFun (e'.invHom.toFun (e'.toHom.toFun (e.toHom.toFun x))) = x
    rw [e'.left_inv, e.left_inv]
  right_inv x := by
    show e'.toHom.toFun (e.toHom.toFun (e.invHom.toFun (e'.invHom.toFun x))) = x
    rw [e.right_inv, e'.right_inv]

theorem noIso (k : FieldK) (ψ : KtIso (ModKt2 k) (DirectSum (ModKt1 k) (ModKt1 k))) : False := by
  have h1 := (ψ.toHom.map_tAct ((k.one, k.zero) : k.Carrier × k.Carrier)).trans
    (ψ.toHom.map_tAct ((k.zero, k.zero) : k.Carrier × k.Carrier)).symm
  have h2 := congrArg ψ.invHom.toFun h1
  rw [ψ.left_inv, ψ.left_inv] at h2
  exact k.one_ne_zero (congrArg Prod.snd h2)

def isoA (k : FieldK) : KtIso (EInf10 (Eext k)) (ModKt1 k) := by
  refine quotIso _ ?_ ?_
  · rintro z ⟨_, _, h⟩; exact Subtype.ext h.symm
  exact
    { toHom := { toFun := fun r => r.1.2, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl,
                 map_tAct := fun r => r.2 }
      invHom := { toFun := fun b => ⟨(k.zero, b), rfl⟩,
                  map_add := fun _ _ => Subtype.ext (Prod.ext (k.zero_add k.zero).symm rfl),
                  map_smul := fun c _ => Subtype.ext (Prod.ext (smul_zero' (ModKt1 k) c).symm rfl),
                  map_tAct := fun _ => rfl }
      left_inv := fun r => Subtype.ext (Prod.ext r.2.symm rfl)
      right_inv := fun _ => rfl }

def isoB (k : FieldK) : KtIso (EInf01 (Eext k)) (ModKt1 k) := by
  refine quotIso _ ?_ ?_
  · rintro z ⟨_, h⟩; exact Subtype.ext h.symm
  exact
    { toHom := { toFun := fun r => r.1, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl,
                 map_tAct := fun _ => rfl }
      invHom := { toFun := fun b => ⟨b, rfl, (b, k.zero), rfl⟩,
                  map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl, map_tAct := fun _ => rfl }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def isoC (k : FieldK) : KtIso (EInf10 (Esplit k)) (ModKt1 k) := by
  refine quotIso _ ?_ ?_
  · rintro z ⟨_, _, h⟩; exact Subtype.ext h.symm
  exact
    { toHom := { toFun := fun r => r.1, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl,
                 map_tAct := fun _ => rfl }
      invHom := { toFun := fun b => ⟨b, rfl⟩,
                  map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl, map_tAct := fun _ => rfl }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def isoD (k : FieldK) : KtIso (EInf01 (Esplit k)) (ModKt1 k) := by
  refine quotIso _ ?_ ?_
  · rintro z ⟨_, h⟩; exact Subtype.ext h.symm
  exact
    { toHom := { toFun := fun r => r.1, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl,
                 map_tAct := fun _ => rfl }
      invHom := { toFun := fun b => ⟨b, rfl, k.zero, rfl⟩,
                  map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl, map_tAct := fun _ => rfl }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def isoE (k : FieldK) : KtIso (H1Tot (Eext k)) (ModKt2 k) := by
  refine quotIso _ ?_ ?_
  · rintro z ⟨_, h1, h2⟩; exact Subtype.ext (Prod.ext h1.symm h2.symm)
  exact
    { toHom := { toFun := fun r => (r.1.1, r.1.2.2), map_add := fun _ _ => rfl,
                 map_smul := fun _ _ => rfl, map_tAct := fun r => Prod.ext rfl r.2.2 }
      invHom := { toFun := fun q => ⟨(q.1, (q.1, q.2)), rfl, rfl⟩,
                  map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl, map_tAct := fun _ => rfl }
      left_inv := fun r => Subtype.ext (Prod.ext rfl (Prod.ext r.2.2.symm rfl))
      right_inv := fun _ => rfl }

def isoF (k : FieldK) : KtIso (H1Tot (Esplit k)) (DirectSum (ModKt1 k) (ModKt1 k)) := by
  refine quotIso _ ?_ ?_
  · rintro z ⟨_, h1, h2⟩; exact Subtype.ext (Prod.ext h1.symm h2.symm)
  exact
    { toHom := { toFun := fun r => r.1, map_add := fun _ _ => rfl,
                 map_smul := fun _ _ => rfl, map_tAct := fun _ => rfl }
      invHom := { toFun := fun q => ⟨q, rfl, rfl⟩,
                  map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl, map_tAct := fun _ => rfl }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end OMA.S_mo_195719.Proof

open OMA.S_mo_195719 OMA.S_mo_195719.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_195719.main := by
  intro k
  refine ⟨fun E => ⟨iMap E, pMap E, part1 E⟩, fun A B C i p h => ⟨fun s hs => ⟨splitIso i p h s hs⟩, ?_⟩,
    Eext k, Esplit k, ⟨isoA k⟩, ⟨isoB k⟩, ⟨isoC k⟩, ⟨isoD k⟩, ⟨isoE k⟩, ⟨isoF k⟩, ?_⟩
  · intro m n hA hC b
    obtain ⟨a, ha⟩ := (h.2.2 (tPow B n b)).1 (by rw [hom_tPow]; exact hC _)
    rw [tPow_add, ← ha, ← hom_tPow, hA, hom_zero]
  · rintro ⟨φ⟩
    exact noIso k (isoTrans (isoTrans (isoSymm (isoE k)) φ) (isoF k))
