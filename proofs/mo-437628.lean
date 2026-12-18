import OMAStatements.S_mo_437628
import Mathlib.RingTheory.PowerSeries.Basic

namespace OMA.Relative

open OMA.S_mo_437628

private theorem baseChange (C : PushoutCat) (T : AugmentedPushoutFunctor C)
    {A B D : C.Obj} (u : C.Hom A B) (f : C.Hom A D) :
    Nonempty (CatIso (C := C.toCat) (C.pushout (relTHHUnit T u) f).pt
      (relTHH T (C.pushout u f).inr)) := by
  let P := C.pushout u f
  let S := C.pushout (T.map u) (T.map f)
  let e := T.preservesPushout u f
  let U := relTHHPushout T u
  let Q := C.pushout (relTHHUnit T u) f
  let V := relTHHPushout T P.inr
  have qc : C.comp Q.inl U.inr = C.comp Q.inr f := Q.comm
  have el : C.comp e.hom S.inl = T.map P.inl := T.preservesPushout_inl u f
  have er : C.comp e.hom S.inr = T.map P.inr := T.preservesPushout_inr u f
  have il : C.comp e.inv (T.map P.inl) = S.inl := by
    rw [← el, ← C.comp_assoc, e.inv_hom, C.id_comp]
  have ir : C.comp e.inv (T.map P.inr) = S.inr := by
    rw [← er, ← C.comp_assoc, e.inv_hom, C.id_comp]
  have w : C.comp (C.comp V.inl (T.map P.inl)) (T.map u) =
      C.comp (C.comp V.inr f) (T.aug A) := by
    rw [C.comp_assoc, ← T.map_comp, P.comm, T.map_comp, ← C.comp_assoc,
      V.comm, C.comp_assoc, T.aug_nat, C.comp_assoc]
  let g := U.desc (C.comp V.inl (T.map P.inl)) (C.comp V.inr f) w
  have gl : C.comp g U.inl = C.comp V.inl (T.map P.inl) := U.desc_inl _ _ w
  have gr : C.comp g U.inr = C.comp V.inr f := U.desc_inr _ _ w
  let h := Q.desc g V.inr gr
  have hl : C.comp h Q.inl = g := Q.desc_inl _ _ gr
  have hr : C.comp h Q.inr = V.inr := Q.desc_inr _ _ gr
  have z : C.comp (C.comp Q.inl U.inl) (T.map u) =
      C.comp (C.comp Q.inr (T.aug D)) (T.map f) := by
    rw [C.comp_assoc, U.comm, ← C.comp_assoc, qc, C.comp_assoc,
      C.comp_assoc, T.aug_nat]
  let k := S.desc (C.comp Q.inl U.inl) (C.comp Q.inr (T.aug D)) z
  have kl : C.comp k S.inl = C.comp Q.inl U.inl := S.desc_inl _ _ z
  have kr : C.comp k S.inr = C.comp Q.inr (T.aug D) := S.desc_inr _ _ z
  have t : C.comp (C.comp k e.inv) (T.map P.inr) = C.comp Q.inr (T.aug D) := by
    rw [C.comp_assoc, ir, kr]
  let j := V.desc (C.comp k e.inv) Q.inr t
  have jl : C.comp j V.inl = C.comp k e.inv := V.desc_inl _ _ t
  have jr : C.comp j V.inr = Q.inr := V.desc_inr _ _ t
  have hk : C.comp h k = C.comp V.inl e.hom := by
    apply S.desc_uniq
    · rw [C.comp_assoc, kl, ← C.comp_assoc, hl, gl, C.comp_assoc, el]
    · rw [C.comp_assoc, kr, ← C.comp_assoc, hr, C.comp_assoc, er, V.comm]
  refine ⟨⟨h, j, ?_, ?_⟩⟩
  · apply Q.desc_uniq
    · rw [C.id_comp, C.comp_assoc, hl]
      apply U.desc_uniq
      · rw [C.comp_assoc, gl, ← C.comp_assoc, jl, C.comp_assoc, il, kl]
      · rw [C.comp_assoc, gr, ← C.comp_assoc, jr, qc]
    · rw [C.id_comp, C.comp_assoc, hr, jr]
  · apply V.desc_uniq
    · rw [C.id_comp, C.comp_assoc, jl, ← C.comp_assoc, hk, C.comp_assoc,
        e.hom_inv, C.comp_id]
    · rw [C.id_comp, C.comp_assoc, jr, hr]

private theorem transitivity (C : PushoutCat) (T : AugmentedPushoutFunctor C)
    {A B E : C.Obj} (u : C.Hom A B) (v : C.Hom B E) :
    Nonempty (CatIso (C := C.toCat)
      (C.pushout (relTHHMap T u v) (relTHHAug T u)).pt (relTHH T v)) := by
  let U := relTHHPushout T u
  let W := relTHHPushout T (C.comp v u)
  let V := relTHHPushout T v
  let Q := C.pushout (relTHHMap T u v) (relTHHAug T u)
  have ml : C.comp (relTHHMap T u v) U.inl = C.comp W.inl (T.map v) :=
    U.desc_inl _ _ _
  have mr : C.comp (relTHHMap T u v) U.inr = W.inr := U.desc_inr _ _ _
  have al : C.comp (relTHHAug T u) U.inl = T.aug B := U.desc_inl _ _ _
  have ar : C.comp (relTHHAug T u) U.inr = u := U.desc_inr _ _ _
  have w : C.comp V.inl (T.map (C.comp v u)) =
      C.comp (C.comp V.inr u) (T.aug A) := by
    rw [T.map_comp, ← C.comp_assoc, V.comm, C.comp_assoc, T.aug_nat, C.comp_assoc]
  let g := W.desc V.inl (C.comp V.inr u) w
  have gl : C.comp g W.inl = V.inl := W.desc_inl _ _ w
  have gr : C.comp g W.inr = C.comp V.inr u := W.desc_inr _ _ w
  have z : C.comp g (relTHHMap T u v) = C.comp V.inr (relTHHAug T u) := by
    apply U.desc_uniq
    · rw [C.comp_assoc, C.comp_assoc, ml, al, ← C.comp_assoc, gl, V.comm]
    · rw [C.comp_assoc, C.comp_assoc, mr, ar, gr]
  let h := Q.desc g V.inr z
  have hl : C.comp h Q.inl = g := Q.desc_inl _ _ z
  have hr : C.comp h Q.inr = V.inr := Q.desc_inr _ _ z
  have t : C.comp (C.comp Q.inl W.inl) (T.map v) = C.comp Q.inr (T.aug B) := by
    rw [C.comp_assoc, ← ml, ← C.comp_assoc, Q.comm, C.comp_assoc, al]
  let j := V.desc (C.comp Q.inl W.inl) Q.inr t
  have jl : C.comp j V.inl = C.comp Q.inl W.inl := V.desc_inl _ _ t
  have jr : C.comp j V.inr = Q.inr := V.desc_inr _ _ t
  refine ⟨⟨h, j, ?_, ?_⟩⟩
  · apply Q.desc_uniq
    · rw [C.id_comp, C.comp_assoc, hl]
      apply W.desc_uniq
      · rw [C.comp_assoc, gl, jl]
      · rw [C.comp_assoc, gr, ← C.comp_assoc, jr, ← mr, ← C.comp_assoc,
          Q.comm, C.comp_assoc, ar]
    · rw [C.id_comp, C.comp_assoc, hr, jr]
  · apply V.desc_uniq
    · rw [C.id_comp, C.comp_assoc, jl, ← C.comp_assoc, hl, gl]
    · rw [C.id_comp, C.comp_assoc, jr, hr]

section Algebra

variable {R : CommRingData} {p : R.carrier} {M : GradedAlg R}
  (B : BocksteinBokstedtData R p M)

private lemma cancelNeg {G : Type} (add : G → G → G) (neg : G → G) (z : G)
    (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (comm : ∀ a b, add a b = add b a)
    (zero : ∀ a, add z a = a) (inv : ∀ a, add a (neg a) = z)
    (a b : G) : add (add a (neg b)) b = a := by
  rw [assoc, comm (neg b), inv, comm, zero]

private lemma restore {d : Nat} (a b : M.deg d) :
    M.add (M.add a (M.neg b)) b = a :=
  cancelNeg (@M.add d) (@M.neg d) _ M.add_assoc M.add_comm M.zero_add M.add_neg a b

private lemma eqZeroDiff {d : Nat} {a b : M.deg d}
    (h : M.add a (M.neg b) = M.zero d) : a = b := by
  exact (restore a b).symm.trans ((congrArg (fun x => M.add x b) h).trans (M.zero_add b))

private lemma preserveNeg {d : Nat} {G : Type} (add : G → G → G)
    (neg : G → G) (z : G) (inv : ∀ a, add a (neg a) = z)
    (zero : ∀ a, add z a = a) (f : G → M.deg d)
    (hf : ∀ a b, f (add a b) = M.add (f a) (f b)) (x : G) :
    f (neg x) = M.neg (f x) := by
  have H (a b c : M.deg d) (h : M.add a b = M.add a c) : b = c := by
    have e := congrArg (M.add (M.neg a)) h
    rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg a), M.add_neg,
      M.zero_add, M.zero_add] at e
    exact e
  have fz : f z = M.zero d := by
    apply H (f z)
    rw [← hf, zero, M.add_comm, M.zero_add]
  apply H (f x)
  rw [← hf, inv, fz, M.add_neg]

private lemma smulNeg {d : Nat} (r : R.carrier) (x : M.deg d) :
    M.smul r (M.neg x) = M.neg (M.smul r x) :=
  preserveNeg (@M.add d) (@M.neg d) _ M.add_neg M.zero_add (M.smul r) (M.smul_add r) x

private lemma smulZero (M : GradedAlg R) (d : Nat) (r : R.carrier) :
    M.smul r (M.zero d) = M.zero d := by
  have e := M.smul_add r (M.zero d) (M.neg (M.zero d))
  rw [M.add_neg, smulNeg, M.add_neg] at e
  exact e

private lemma negSmul {d : Nat} (r : R.carrier) (x : M.deg d) :
    M.smul (R.neg r) x = M.neg (M.smul r x) :=
  preserveNeg R.add R.neg _ R.add_neg R.zero_add (fun a => M.smul a x)
    (fun a b => M.add_smul a b x) r

private lemma nextPow (R : CommRingData) (p : R.carrier) (m : Nat) :
    R.mul (ringPow R p m) p = ringPow R p (m + 1) :=
  R.mul_comm _ _

private lemma mapPower {u : M.deg 2} (hu : B.q 2 u = B.u) :
    ∀ n : Nat, B.q (2 * n) (powDeg2 M u n) = powDeg2 B.K B.u n
  | 0 => B.q_one
  | n + 1 => by
    change B.q (2 * n + 2) (M.mul (powDeg2 M u n) u) =
      B.K.mul (powDeg2 B.K B.u n) B.u
    rw [B.q_mul, mapPower hu n, hu]

include B in
private lemma oddVanish (sep : IsPiSeparatedMod M p) (n : Nat)
    (x : M.deg (2 * n + 1)) : x = M.zero (2 * n + 1) := by
  apply sep
  intro m
  induction m with
  | zero => exact ⟨x, (M.one_smul x).symm⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := (B.exact_q_pi _ y).mp (B.K_odd_zero n _)
    exact ⟨z, by rw [hy, hz, ← M.mul_smul, nextPow]⟩

include B in
private lemma injectPi (n : Nat) (x y : M.deg (2 * n))
    (h : M.smul p x = M.smul p y) : x = y := by
  have e : M.smul p (M.add x (M.neg y)) = M.zero (2 * n) := by
    rw [M.smul_add, smulNeg, h, M.add_neg]
  obtain ⟨w, hw⟩ := (B.exact_pi_bdry _ _).mp e
  rw [B.K_odd_zero n w, B.bdry_zero] at hw
  exact eqZeroDiff hw.symm

private lemma injectPower (sep : IsPiSeparatedRing R p) {u : M.deg 2}
    (hu : B.q 2 u = B.u) (n : Nat) (r s : R.carrier)
    (h : M.smul r (powDeg2 M u n) = M.smul s (powDeg2 M u n)) : r = s := by
  have hd : M.smul (R.add r (R.neg s)) (powDeg2 M u n) = M.zero (2 * n) := by
    rw [M.add_smul, negSmul, h, M.add_neg]
  have div (m : Nat) : ∃ a : R.carrier, R.add r (R.neg s) = R.mul (ringPow R p m) a ∧
      M.smul a (powDeg2 M u n) = M.zero (2 * n) := by
    induction m with
    | zero => exact ⟨_, (R.one_mul _).symm, hd⟩
    | succ m ih =>
      obtain ⟨a, ha, haz⟩ := ih
      have e : B.K.smul a (powDeg2 B.K B.u n) = B.K.zero (2 * n) := by
        rw [← mapPower B hu n, ← B.q_smul, haz, B.q_zero]
      obtain ⟨b, hb⟩ := B.K_even_free n a e
      refine ⟨b, by rw [ha, hb, ← R.mul_assoc, nextPow], ?_⟩
      apply injectPi B n
      rw [← M.mul_smul, ← hb, haz, smulZero]
  have hz := sep (R.add r (R.neg s)) (fun m => (div m).imp fun _ h => h.1)
  have e := cancelNeg R.add R.neg _ R.add_assoc R.add_comm R.zero_add R.add_neg r s
  rw [hz, R.zero_add] at e
  exact e.symm

private lemma expansion {u : M.deg 2} (hu : B.q 2 u = B.u) (n : Nat)
    (x : M.deg (2 * n)) :
    ∃ c : Nat → R.carrier, ∀ m : Nat, ∃ y : M.deg (2 * n),
      x = M.add (M.smul (piPartialSum R p c m) (powDeg2 M u n))
        (M.smul (ringPow R p m) y) := by
  let a := powDeg2 M u n
  have digit (w : M.deg (2 * n)) :
      ∃ r : R.carrier, ∃ z, w = M.add (M.smul r a) (M.smul p z) := by
    obtain ⟨r, hr⟩ := B.K_even_gen n (B.q _ w)
    have hq : B.q _ (M.smul r a) = B.q _ w := by
      rw [B.q_smul, show B.q _ a = _ from mapPower B hu n, ← hr]
    have hn (t : M.deg (2 * n)) : B.q _ (M.neg t) = B.K.neg (B.q _ t) :=
      preserveNeg (@M.add (2 * n)) (@M.neg (2 * n)) _ M.add_neg M.zero_add
        (B.q _) (B.q_add _) t
    have hd : B.q _ (M.add w (M.neg (M.smul r a))) = B.K.zero (2 * n) := by
      rw [B.q_add, hn, hq, B.K.add_neg]
    obtain ⟨z, hz⟩ := (B.exact_q_pi _ _).mp hd
    exact ⟨r, z, by rw [← hz, M.add_comm, restore]⟩
  choose r step hs using digit
  let y : Nat → M.deg (2 * n) := Nat.rec x (fun _ z => step z)
  let c := fun m => r (y m)
  refine ⟨c, fun m => ⟨y m, ?_⟩⟩
  change x = M.add (M.smul (piPartialSum R p c m) a) (M.smul (ringPow R p m) (y m))
  induction m with
  | zero =>
    have hz := M.add_smul R.one (R.neg R.one) a
    rw [R.add_neg, negSmul, M.add_neg] at hz
    change x = M.add (M.smul R.zero a) (M.smul R.one x)
    rw [hz, M.zero_add, M.one_smul]
  | succ m ih =>
    change x = M.add (M.smul (R.add (piPartialSum R p c m)
      (R.mul (r (y m)) (ringPow R p m))) a) (M.smul (ringPow R p (m + 1)) (step (y m)))
    rw [ih]
    conv_lhs => rw [hs (y m)]
    rw [M.smul_add, ← M.mul_smul, ← M.mul_smul, nextPow,
      ← M.add_assoc, ← M.add_smul, R.mul_comm (ringPow R p m)]

private lemma complete (sep : IsPiSeparatedMod M p) {u : M.deg 2}
    (hu : B.q 2 u = B.u) (L : PiCompleteLift B) (n : Nat) (x : M.deg (2 * n)) :
    ∃ r, x = M.smul r (powDeg2 M u n) := by
  obtain ⟨c, hc⟩ := expansion B hu n x
  refine ⟨L.piSum c, eqZeroDiff (sep _ _ ?_)⟩
  intro m
  obtain ⟨y, hy⟩ := hc m
  obtain ⟨t, ht⟩ := L.piSum_approx c m
  let a := powDeg2 M u n
  refine ⟨M.add y (M.neg (M.smul t a)), ?_⟩
  have diff (b d e : M.deg (2 * n)) :
      M.add (M.add b d) (M.neg (M.add b e)) = M.add d (M.neg e) := by
    have h : M.add b (M.neg (M.add b e)) = M.neg e := by
      have h' : M.add (M.add b (M.neg (M.add b e))) e = M.zero _ := by
        rw [M.add_comm b (M.neg _), M.add_assoc, M.add_comm, M.add_neg]
      rw [← M.zero_add (M.neg e), ← h', M.add_assoc, M.add_neg, M.add_comm _ (M.zero _), M.zero_add]
    rw [M.add_comm b d, M.add_assoc, h]
  rw [hy, ht, M.add_smul, M.mul_smul, diff, M.smul_add, smulNeg]

end Algebra

private abbrev logicCat : Cat where
  Obj := Prop
  Hom a b := PLift (a → b)
  id _ := ⟨fun h => h⟩
  comp g f := ⟨fun h => g.down (f.down h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private abbrev logicPush : PushoutCat where
  toCat := logicCat
  pushout := fun {A B D} _ _ =>
    { pt := B ∨ D
      inl := ⟨Or.inl⟩
      inr := ⟨Or.inr⟩
      comm := rfl
      desc := fun g h _ => ⟨fun e => Or.elim e g.down h.down⟩
      desc_inl := fun _ _ _ => rfl
      desc_inr := fun _ _ _ => rfl
      desc_uniq := fun _ _ _ _ => Subsingleton.elim _ _ }

private def bottom : AugmentedPushoutFunctor logicPush where
  obj _ := False
  map _ := ⟨id⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  aug _ := ⟨False.elim⟩
  aug_nat _ := rfl
  preservesPushout _ _ := ⟨⟨fun h => h.elim id id⟩, ⟨Or.inl⟩, rfl, rfl⟩
  preservesPushout_inl _ _ := rfl
  preservesPushout_inr _ _ := rfl

private lemma nonCollapse :
    ∃ (C : PushoutCat) (T : AugmentedPushoutFunctor C) (A B : C.Obj) (u : C.Hom A B),
      ¬ Nonempty (CatIso (C := C.toCat) (relTHH T u) B) := by
  refine ⟨logicPush, bottom, False, True, ⟨False.elim⟩, ?_⟩
  rintro ⟨e⟩
  exact Or.elim (e.inv.down trivial) id id

noncomputable section

open PowerSeries

private abbrev PS := PowerSeries ℤ

private abbrev ringPS : CommRingData where
  carrier := PS
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := left_distrib

private lemma powerX (m : Nat) : ringPow ringPS X m = (X : PS) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (X : PS) * ringPow ringPS X m = X ^ (m + 1)
    rw [ih, pow_succ']

private lemma separated : IsPiSeparatedRing ringPS X := by
  intro r hr
  change (r : PS) = 0
  ext n
  obtain ⟨s, hs⟩ := hr (n + 1)
  rw [powerX] at hs
  rw [map_zero]
  exact (X_pow_dvd_iff.mp (show (X : PS) ^ (n + 1) ∣ r from ⟨s, hs⟩)) n (by omega)

private abbrev evenAlg {S : Type} [CommRing S] (f : PS →+* S) : GradedAlg ringPS where
  deg d := { x : S // d % 2 = 1 → x = 0 }
  zero _ := ⟨0, fun _ => rfl⟩
  add x y := ⟨x.1 + y.1, fun h => by rw [x.2 h, y.2 h, add_zero]⟩
  neg x := ⟨-x.1, fun h => by rw [x.2 h, neg_zero]⟩
  smul r x := ⟨f r * x.1, fun h => by rw [x.2 h, mul_zero]⟩
  add_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (zero_add x.1)
  add_comm x y := Subtype.ext (add_comm x.1 y.1)
  add_neg x := Subtype.ext (add_neg_cancel x.1)
  one_smul x := Subtype.ext (show f 1 * x.1 = x.1 by rw [map_one, one_mul])
  mul_smul r s x := Subtype.ext (show f (r * s) * x.1 = f r * (f s * x.1) by
    rw [map_mul, mul_assoc])
  smul_add r x y := Subtype.ext (left_distrib (f r) x.1 y.1)
  add_smul r s x := Subtype.ext (show f (r + s) * x.1 = f r * x.1 + f s * x.1 by
    rw [map_add, right_distrib])
  one := ⟨1, by intro h; omega⟩
  mul := fun {i j} x y => ⟨x.1 * y.1, fun h => by
    by_cases hi : i % 2 = 1
    · rw [x.2 hi, zero_mul]
    · rw [y.2 (by omega), mul_zero]⟩
  smul_mul r x y := Subtype.ext (mul_assoc (f r) x.1 y.1)

private abbrev series := evenAlg (RingHom.id PS)
private abbrev residue := evenAlg (constantCoeff (R := ℤ))
private def gen : residue.deg 2 := ⟨1, by intro h; omega⟩

private lemma powerGen (n : Nat) : (powDeg2 residue gen n).1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (powDeg2 residue gen n).1 * 1 = 1
    rw [ih, mul_one]

private lemma genSpec (n : Nat) (y : residue.deg (2 * n)) :
    y = residue.smul (C y.1) (powDeg2 residue gen n) := by
  apply Subtype.ext
  change y.1 = constantCoeff (C y.1) * (powDeg2 residue gen n).1
  rw [constantCoeff_C, powerGen, mul_one]

private def dataPS : BocksteinBokstedtData ringPS X series where
  K := residue
  q _ x := ⟨constantCoeff x.1, fun h => by rw [x.2 h, map_zero]⟩
  q_zero _ := Subtype.ext (map_zero constantCoeff)
  q_add _ x y := Subtype.ext (map_add constantCoeff x.1 y.1)
  q_smul _ r x := Subtype.ext (map_mul constantCoeff r x.1)
  q_one := Subtype.ext (map_one constantCoeff)
  q_mul _ _ x y := Subtype.ext (map_mul constantCoeff x.1 y.1)
  bdry d _ := series.zero d
  bdry_zero _ := rfl
  exact_q_pi d x := by
    constructor
    · intro h
      have h0 : constantCoeff x.1 = 0 := congrArg Subtype.val h
      by_cases hd : d % 2 = 1
      · exact ⟨series.zero d, Subtype.ext ((x.2 hd).trans (mul_zero (X : PS)).symm)⟩
      obtain ⟨s, hs⟩ := X_dvd_iff.mpr h0
      exact ⟨⟨s, fun e => (hd e).elim⟩, Subtype.ext hs⟩
    · rintro ⟨y, hy⟩
      apply Subtype.ext
      change constantCoeff x.1 = 0
      exact X_dvd_iff.mp ⟨y.1, congrArg Subtype.val hy⟩
  exact_bdry_q d y := by
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    exact ⟨⟨C y.1, fun h => by rw [y.2 h, map_zero]⟩, Subtype.ext (constantCoeff_C y.1)⟩
  exact_pi_bdry d x := by
    constructor
    · intro h
      refine ⟨residue.zero (d + 1), Subtype.ext ?_⟩
      have hx : (X : PS) * x.1 = 0 := congrArg Subtype.val h
      change (0 : PS) = x.1
      ext k
      have e := congrArg (coeff (k + 1)) hx
      rw [coeff_succ_X_mul, map_zero] at e
      rw [map_zero, e]
    · rintro ⟨_, hy⟩
      rw [← hy]
      exact Subtype.ext (mul_zero (X : PS))
  q0_surj y := ⟨⟨C y.1, by intro h; omega⟩, Subtype.ext (constantCoeff_C y.1)⟩
  K_odd_zero n y := Subtype.ext (y.2 (by omega))
  u := gen
  K_even_gen n y := ⟨C y.1, genSpec n y⟩
  K_even_free n r hr := by
    have e := congrArg Subtype.val hr
    change constantCoeff r * (powDeg2 residue gen n).1 = 0 at e
    rw [powerGen, mul_one] at e
    exact X_dvd_iff.mpr e

private lemma seriesSep : IsPiSeparatedMod series X := by
  intro d x hx
  apply Subtype.ext
  apply separated
  intro m
  obtain ⟨y, hy⟩ := hx m
  exact ⟨y.1, congrArg Subtype.val hy⟩

private abbrev partialPS (c : Nat → PS) (m : Nat) : PS := piPartialSum ringPS X c m

private def sumPS (c : Nat → PS) : PS := mk (fun k => coeff k (partialPS c (k + 1)))

private lemma stable (c : Nat → PS) (k m : Nat) (h : k < m) :
    coeff k (partialPS c m) = coeff k (sumPS c) := by
  induction m, h using Nat.le_induction with
  | base => rw [sumPS, coeff_mk]
  | succ m h ih =>
    change coeff k (partialPS c m + c m * ringPow ringPS X m) = _
    rw [map_add, powerX, coeff_mul_X_pow', if_neg (by omega), add_zero, ih]

private lemma approx (c : Nat → PS) (m : Nat) :
    ∃ t : PS, sumPS c = partialPS c m + ringPow ringPS X m * t := by
  have hd : (X : PS) ^ m ∣ sumPS c - partialPS c m := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [map_sub, stable c k m hk, sub_self]
  obtain ⟨t, ht⟩ := hd
  exact ⟨t, by rw [powerX, ← ht, add_sub_cancel]⟩

private def liftPS : PiCompleteLift dataPS where
  piSum := sumPS
  piSum_approx := approx
  resLift _ y := C y.1
  resLift_spec := genSpec
  divPi d x h := Classical.indefiniteDescription _ ((dataPS.exact_q_pi d x).mp h)

end

end OMA.Relative

open OMA.S_mo_437628 OMA.Relative

theorem OMA.solution : type_of% @OMA.S_mo_437628.main := by
  refine ⟨baseChange, transitivity, ?_, nonCollapse,
    ringPS, PowerSeries.X, series, dataPS, PowerSeries.X_ne_zero, separated, seriesSep, ⟨liftPS⟩⟩
  intro R p M B hR hM
  have surj (n : Nat) (y : B.K.deg (2 * n)) : ∃ x, B.q (2 * n) x = y := by
    cases n with
    | zero => exact B.q0_surj y
    | succ k => exact (B.exact_bdry_q (2 * k + 1) y).mp (oddVanish B hM k _)
  obtain ⟨u, hu⟩ := surj 1 B.u
  refine ⟨oddVanish B hM, injectPi B, surj, u, hu, injectPower B hR hu, ?_, complete B hM hu⟩
  intro n x m
  obtain ⟨c, hc⟩ := expansion B hu n x
  exact ⟨piPartialSum R p c m, hc m⟩
