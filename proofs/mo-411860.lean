import OMAStatements.S_mo_411860

open OMA.S_mo_411860

namespace DihedralProof

lemma extC {X : Type} {T : TopSpace X} {f g : ContQ T}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact funext h

lemma extH {M N : DMod} {f g : DModHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact funext h

lemma mc (a b : Q) : Q.mul a b = Q.mul b a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  show x.num * y.num * Int.ofNat (y.den * x.den) =
    y.num * x.num * Int.ofNat (x.den * y.den)
  rw [Int.mul_comm y.num, Nat.mul_comm]

lemma mz (a : Q) : Q.mul a Q.zero = Q.zero := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  show x.num * 0 * 1 = 0 * Int.ofNat (x.den * 1)
  simp

lemma zm (a : Q) : Q.mul Q.zero a = Q.zero := (mc _ _).trans (mz _)
lemma om (a : Q) : Q.mul Q.one a = a := QRing.one_mul _
lemma mo (a : Q) : Q.mul a Q.one = a := QRing.mul_one _
lemma nz : Q.one ≠ Q.zero := by
  intro h
  have t : (1 : Int) * 1 = 0 * 1 := Quotient.exact h
  contradiction

abbrev R := ContQRing DTop
abbrev B := ContQRing DOpenTop
abbrev F := ContQ DTop
abbrev G := ContQ DOpenTop

def con (q : Q) : F := ⟨fun _ => q, fun _ h => ⟨0, fun _ _ => h⟩⟩
def ev (f : F) (n : Nat) := f.toFun (.dih n)
lemma ee (n : Nat) : ev (eDih n) n = Q.one := by simp [ev, eDih]
lemma rc (a b : F) : R.mul a b = R.mul b a := extC fun _ => mc _ _
lemma cut (n : Nat) (a b : F) (h : ev a n = ev b n) :
    R.mul a (eDih n) = R.mul b (eDih n) := by
  apply extC
  intro x
  change Q.mul (a.toFun x) ((eDih n).toFun x) = Q.mul (b.toFun x) ((eDih n).toFun x)
  cases x with
  | o2 => exact (mz _).trans (mz _).symm
  | dih m =>
    by_cases t : m = n
    · subst m; unfold ev at h; rw [h]
    · simp [eDih, t, mz]

def reverseIso {A D : RingData} (f : RingHom A D) (g : D.carrier → A.carrier)
    (l : ∀ x, g (f.toFun x) = x) (r : ∀ y, f.toFun (g y) = y) : RingIso D A :=
  ⟨⟨g, by rw [← f.map_zero, l], by rw [← f.map_one, l],
    fun x y => by
      exact (congrArg g (show D.add x y = f.toFun (A.add (g x) (g y)) by
        rw [f.map_add, r, r])).trans (l _),
    fun x y => by
      exact (congrArg g (show D.mul x y = f.toFun (A.mul (g x) (g y)) by
        rw [f.map_mul, r, r])).trans (l _)⟩, f, r, l⟩

section Abstract
variable {C : PreAddCat.{0}} (M : DihedralStableModel C)
abbrev i (n : Nat) := (M.split n).incl
abbrev p (n : Nat) := (M.split n).retr
abbrev j (n : Nat) := M.EF.inj n
abbrev t := M.tomDieck.toHom.toFun
abbrev u := M.tomDieck.invHom.toFun
lemma tj (n : Nat) : C.comp M.toSphere (j M n) = i M n :=
  M.EF.desc_inj _ _
lemma tm (a b : C.Hom M.S M.S) :
    t M (C.comp a b) = R.mul (t M a) (t M b) := M.tomDieck.toHom.map_mul _ _
lemma ti (n : Nat) : t M (C.comp (i M n) (p M n)) = eDih n := by
  rw [(M.split n).incl_retr]; exact M.tomDieck.right_inv _
lemma tinj {a b : C.Hom M.S M.S} (h : t M a = t M b) : a = b :=
  (M.tomDieck.left_inv a).symm.trans ((congrArg (u M) h).trans (M.tomDieck.left_inv b))
lemma central (a b : C.Hom M.S M.S) : C.comp a b = C.comp b a :=
  tinj M (by rw [tm, tm]; exact rc _ _)
lemma cancelP (n : Nat) {Y : C.Obj} {a b : C.Hom (M.split n).obj Y}
    (h : C.comp a (p M n) = C.comp b (p M n)) : a = b := by
  have k := congrArg (fun z => C.comp z (i M n)) h
  simpa only [C.comp_assoc, i, p, (M.split n).retr_incl, C.comp_id] using k

lemma off (n m : Nat) (hne : n ≠ m)
    (a : C.Hom (M.split n).obj (M.split m).obj) :
    a = C.zero _ _ := by
  let b := C.comp (C.comp (i M m) a) (p M n)
  have hl : C.comp (C.comp (i M m) (p M m)) b = b := by
    unfold b
    rw [← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (i M m) (p M m),
      (M.split m).retr_incl, C.comp_id]
  have hr : C.comp b (C.comp (i M n) (p M n)) = b := by
    unfold b
    rw [C.comp_assoc, ← C.comp_assoc (p M n), (M.split n).retr_incl, C.id_comp]
  have hz : C.comp (C.comp (i M m) (p M m)) (C.comp (i M n) (p M n)) = C.zero _ _ := by
    apply tinj M
    rw [tm, ti, ti, cut n _ (con Q.zero) (by simp [ev, eDih, hne, con])]
    exact (extC fun x => zm ((eDih n).toFun x)).trans M.tomDieck.toHom.map_zero.symm
  have hb : b = C.zero _ _ := by
    calc
      b = C.comp (C.comp (i M m) (p M m)) b := hl.symm
      _ = C.comp (C.comp (i M m) (p M m)) (C.comp (C.comp (i M n) (p M n)) b) := by
        rw [central M (C.comp (i M n) _) b, hr]
      _ = _ := by rw [← C.comp_assoc, hz, C.zero_comp]
  apply cancelP M n
  have k := congrArg (fun z => C.comp (p M m) z) hb
  dsimp only [b] at k
  rw [← C.comp_assoc, ← C.comp_assoc, (M.split m).retr_incl, C.id_comp, C.comp_zero] at k
  exact k.trans (C.zero_comp _).symm

lemma recover (n : Nat) (a : C.Hom (M.split n).obj M.EF.coprod) :
    C.comp (j M n) (C.comp (p M n) (C.comp M.toSphere a)) = a := by
  obtain ⟨N,c,h⟩ := M.EF.compact n a
  rw [h]
  clear h
  induction N with
  | zero => simp [C.comp_zero]
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      C.comp_add, C.comp_add, C.comp_add, ih]
    by_cases e : n = N
    · subst N
      rw [← C.comp_assoc M.toSphere, tj, ← C.comp_assoc (p M n),
        (M.split n).retr_incl, C.id_comp]
    · rw [off M n N e (c N), C.comp_zero, C.comp_zero, C.comp_zero, C.comp_zero]

abbrev E := C.Hom M.EF.coprod M.EF.coprod
def degree (a : E M) : G :=
  ⟨fun n => ev (t M (C.comp (C.comp M.toSphere (C.comp a (j M n))) (p M n))) n,
    fun _ => trivial⟩
def liftD (f : G) : E M :=
  M.EF.desc fun n => C.comp (j M n)
    (C.comp (p M n) (C.comp (u M (con (f.toFun n))) (i M n)))
lemma lj (f : G) (n : Nat) :
    C.comp (liftD M f) (j M n) = C.comp (j M n)
      (C.comp (p M n) (C.comp (u M (con (f.toFun n))) (i M n))) :=
  M.EF.desc_inj _ _
lemma action (f : G) (n : Nat) :
    C.comp M.toSphere (C.comp (liftD M f) (j M n)) =
      C.comp (u M (con (f.toFun n))) (i M n) := by
  erw [lj, ← C.comp_assoc, tj, ← C.comp_assoc, ← C.comp_assoc, central M,
    C.comp_assoc, C.comp_assoc, (M.split n).retr_incl, C.comp_id]
lemma coordinate (a : C.Hom M.S M.S) (n : Nat) :
    ev (t M (C.comp (C.comp a (i M n)) (p M n))) n = ev (t M a) n := by
  rw [C.comp_assoc, tm, ti]
  change Q.mul _ (ev (eDih n) n) = _
  rw [ee, mo]
  rfl
lemma tu (x : F) : t M (u M x) = x := M.tomDieck.right_inv _
lemma dl (f : G) : degree M (liftD M f) = f := by
  apply extC
  intro n
  unfold degree
  dsimp only
  erw [action, coordinate, tu]
  rfl
lemma ld (a : E M) : liftD M (degree M a) = a := by
  apply M.EF.desc_uniq
  intro n
  let z := C.comp M.toSphere (C.comp a (j M n))
  let b := C.comp z (p M n)
  have he : C.comp (u M (con (ev (t M b) n))) (i M n) = z := by
    apply cancelP M n
    apply tinj M
    erw [C.comp_assoc, tm, ti, tu, cut n (con (ev (t M b) n)) (t M b) rfl]
    refine (congrArg (R.mul (t M b)) (ti M n).symm).trans ((tm M b _).symm.trans ?_)
    unfold b
    rw [C.comp_assoc z, ← C.comp_assoc (p M n), (M.split n).retr_incl, C.id_comp]
  rw [lj]
  change C.comp (j M n) (C.comp (p M n)
    (C.comp (u M (con (ev (t M b) n))) (i M n))) = _
  rw [he]
  exact recover M n _

lemma compat (a : C.Hom M.S M.S) (b : E M)
    (h : C.comp M.toSphere b = C.comp a M.toSphere) :
    degree M b = restrictDToOpen.toFun (t M a) := by
  apply extC
  intro n
  unfold degree
  dsimp only
  erw [← C.comp_assoc, h, C.comp_assoc a, tj, coordinate]
  rfl

lemma byAction {a b : E M} (h : ∀ n, C.comp M.toSphere (C.comp a (j M n)) =
    C.comp M.toSphere (C.comp b (j M n))) : a = b := by
  apply M.EF.desc_uniq
  intro n
  exact (recover M n _).symm.trans ((congrArg (fun z => C.comp (j M n)
    (C.comp (p M n) z)) (h n)).trans (recover M n _))

def diag : RingHom B (EndRing C M.EF.coprod) where
  toFun := liftD M
  map_zero := by
    apply byAction M
    intro n
    have hz : u M (con (B.zero.toFun n)) = C.zero _ _ := M.tomDieck.invHom.map_zero
    change _ = C.comp M.toSphere (C.comp (C.zero _ _) _)
    erw [action, hz, C.zero_comp, C.zero_comp, C.comp_zero]
  map_one := by
    apply byAction M
    intro n
    have ho : u M (con (B.one.toFun n)) = C.id _ := M.tomDieck.invHom.map_one
    change _ = C.comp M.toSphere (C.comp (C.id _) _)
    erw [action, ho, C.id_comp, C.id_comp, tj]
  map_add := by
    intro f g
    apply byAction M
    intro n
    have ha : u M (con ((B.add f g).toFun n)) =
        C.add (u M (con (f.toFun n))) (u M (con (g.toFun n))) :=
      M.tomDieck.invHom.map_add (con (f.toFun n)) (con (g.toFun n))
    change _ = C.comp M.toSphere (C.comp (C.add (liftD M f) (liftD M g)) _)
    erw [action, ha, C.add_comp, C.add_comp, C.comp_add, action, action]
  map_mul := by
    intro f g
    apply byAction M
    intro n
    have hm : u M (con ((B.mul f g).toFun n)) =
        C.comp (u M (con (f.toFun n))) (u M (con (g.toFun n))) :=
      M.tomDieck.invHom.map_mul (con (f.toFun n)) (con (g.toFun n))
    change _ = C.comp M.toSphere (C.comp (C.comp (liftD M f) (liftD M g)) _)
    erw [action, hm, C.comp_assoc (liftD M f), lj M g, ← C.comp_assoc (liftD M f),
      ← C.comp_assoc M.toSphere, action, C.comp_assoc, C.comp_assoc,
      ← C.comp_assoc (i M n), ← C.comp_assoc (C.comp (i M n) (p M n)),
      central M (C.comp (i M n) _), C.comp_assoc, C.comp_assoc, (M.split n).retr_incl,
      C.comp_id]
end Abstract

abbrev I := EFMod.carrier
def coord (x : I) := ev x.1
lemma iext {x y : I} (h : ∀ n, coord x n = coord y n) : x = y := by
  apply Subtype.ext
  apply extC
  intro k
  cases k with
  | o2 => exact x.2.trans y.2.symm
  | dih n => exact h n
def spike (n : Nat) (q : Q) : I := EFMod.smul (con q) ⟨eDih n, rfl⟩
lemma sp (n : Nat) (q : Q) (m : Nat) :
    coord (spike n q) m = if m = n then q else Q.zero := by
  change Q.mul q (if m = n then Q.one else Q.zero) = _
  split <;> first | exact mo _ | exact mz _
lemma cs (r : F) (x : I) (n : Nat) :
    coord (EFMod.smul r x) n = Q.mul (ev r n) (coord x n) := rfl
lemma proj (x : I) (n : Nat) : EFMod.smul (eDih n) x = spike n (coord x n) := by
  apply iext
  intro m
  erw [cs, sp]
  by_cases h : m = n
  · subst m; simp [ee, om]
  · simp [ev, eDih, h, zm]

def point (n : Nat) : DMod where
  carrier := Q
  zero := Q.zero
  add := Q.add
  neg := Q.neg
  smul := fun r => Q.mul (ev r n)
  add_assoc := QRing.add_assoc
  zero_add := QRing.zero_add
  add_zero := QRing.add_zero
  add_left_neg := QRing.add_left_neg
  add_comm := QRing.add_comm
  smul_add := fun _ => QRing.left_distrib _
  add_smul := fun _ _ => QRing.right_distrib _ _
  mul_smul := fun _ _ => QRing.mul_assoc _ _
  one_smul := QRing.one_mul

def inc (n : Nat) : DModHom (point n) EFMod where
  toFun := spike n
  map_zero := iext fun m => by change coord (spike n Q.zero) m = Q.zero; rw [sp]; split <;> rfl
  map_add := fun x y => by
    change Q at x y
    apply iext
    intro m
    change coord (spike n (Q.add x y)) m = Q.add (coord (spike n x) m) (coord (spike n y) m)
    rw [sp, sp, sp]
    split
    · rfl
    · exact (QRing.zero_add Q.zero).symm
  map_smul := fun r x => by
    change Q at x
    apply iext
    intro m
    change coord (spike n (Q.mul (ev r n) x)) m = coord (EFMod.smul r (spike n x)) m
    rw [cs, sp, sp]
    split
    · subst m; rfl
    · exact (mz _).symm

def pr (n : Nat) : DModHom SphereMod (point n) :=
  ⟨fun f => ev f n, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
def mult (r : F) : DModHom SphereMod SphereMod where
  toFun := R.mul r
  map_zero := extC fun _ => mz _
  map_add := R.left_distrib r
  map_smul := fun s x => by
    change R.mul r (R.mul s x) = R.mul s (R.mul r x)
    erw [← R.mul_assoc, rc r s, R.mul_assoc]
def sphereIso : RingIso (EndRing DModCat SphereMod) R :=
  reverseIso (A := R) (D := EndRing DModCat SphereMod)
    ⟨mult, extH fun _ => extC fun _ => zm _, extH fun _ => R.one_mul _,
      fun _ _ => extH fun _ => R.right_distrib _ _ _,
      fun _ _ => extH fun _ => R.mul_assoc _ _ _⟩
    (fun f => DModHom.toFun f R.one) R.mul_one (by
      intro f
      apply extH
      intro x
      change R.mul (f.toFun R.one) x = f.toFun x
      have h := DModHom.map_smul f x R.one
      change f.toFun (R.mul x R.one) = R.mul x (f.toFun R.one) at h
      erw [R.mul_one] at h
      exact (rc _ _).trans h.symm)
def splitting (n : Nat) : IdemSplit DModCat (sphereIso.invHom.toFun (eDih n)) where
  obj := point n
  incl := DModCat.comp efIncl (inc n)
  retr := pr n
  retr_incl := extH fun q => (sp n q n).trans (if_pos rfl)
  incl_retr := extH fun x => (cut n (con (ev x n)) x rfl).trans (rc _ _)

def bound (x : I) (N : Nat) := ∀ n, N ≤ n → coord x n = Q.zero
lemma bounded (x : I) : ∃ N, bound x N := x.1.cont Q.zero x.2

section Sums
variable {Y : DMod} (f : ∀ n, DModHom (point n) Y)
def partialMap : Nat → DModHom EFMod Y
  | 0 => DModCat.zero _ _
  | n+1 => DModCat.add (partialMap n) (DModCat.comp (f n) (DModCat.comp (pr n) efIncl))
lemma step (x : I) (n : Nat) : (partialMap f (n+1)).toFun x =
    Y.add ((partialMap f n).toFun x) ((f n).toFun (coord x n)) := rfl
lemma stable (x : I) {N : Nat} (h : bound x N) (m : Nat) (le : N ≤ m) :
    (partialMap f m).toFun x = (partialMap f N).toFun x := by
  induction le with
  | refl => rfl
  | @step k hk ih =>
    erw [step, h k hk, ih]
    have hz : (f k).toFun Q.zero = Y.zero := (f k).map_zero
    erw [hz, Y.add_zero]

noncomputable def total (x : I) := (partialMap f (bounded x).choose).toFun x
lemma atBound {x : I} {n : Nat} (h : bound x n) :
    total f x = (partialMap f n).toFun x := by
  rcases Nat.le_total (bounded x).choose n with k | k
  · exact (stable f x (bounded x).choose_spec n k).symm
  · exact stable f x h _ k
noncomputable def extendF : DModHom EFMod Y where
  toFun := total f
  map_zero := (atBound f (x := EFMod.zero) (n := 0) (fun _ _ => rfl)).trans
    (partialMap f 0).map_zero
  map_add := fun x y => by
    obtain ⟨a,ha⟩ := bounded x
    obtain ⟨b,hb⟩ := bounded y
    have hx : bound x (a+b) := fun m h => ha m (by omega)
    have hy : bound y (a+b) := fun m h => hb m (by omega)
    have hz : bound (EFMod.add x y) (a+b) := by
      intro m h
      change Q.add (coord x m) (coord y m) = _
      erw [hx m h, hy m h]; exact QRing.zero_add Q.zero
    erw [atBound f hz, atBound f hx, atBound f hy, DModHom.map_add]
  map_smul := fun r x => by
    obtain ⟨n,h⟩ := bounded x
    have hr : bound (EFMod.smul r x) n := by
      intro m hm
      erw [cs, h m hm, mz]
    erw [atBound f hr, atBound f h, DModHom.map_smul]

lemma onSpike (n : Nat) (q : Q) : total f (spike n q) = (f n).toFun q := by
  have hb : bound (spike n q) (n+1) := by
    intro m hm
    rw [sp, if_neg (by omega)]
  have h : ∀ k, k ≤ n → (partialMap f k).toFun (spike n q) = Y.zero := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      have hz : (f k).toFun Q.zero = Y.zero := (f k).map_zero
      erw [step, sp, if_neg (by omega), hz, Y.add_zero, ih (by omega)]
  erw [atBound f hb, step, h n (Nat.le_refl n), Y.zero_add, sp, if_pos rfl]
end Sums

lemma trunc (x : I) (k m : Nat) :
    coord ((partialMap inc k).toFun x) m = if m < k then coord x m else Q.zero := by
  induction k with
  | zero => rw [if_neg (by omega)]; rfl
  | succ k ih =>
    rw [step]
    change Q.add (coord ((partialMap inc k).toFun x) m)
      (coord (spike k (coord x k)) m) = _
    rw [ih, sp]
    by_cases h : m = k
    · subst m
      rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
      exact QRing.zero_add (coord x k)
    · rw [if_neg h, show ∀ a, Q.add a Q.zero = a from QRing.add_zero]
      by_cases e : m < k
      · rw [if_pos e, if_pos (by omega)]
      · rw [if_neg e, if_neg (by omega)]
lemma rebuild {x : I} {k : Nat} (h : bound x k) : (partialMap inc k).toFun x = x := by
  apply iext
  intro m
  rw [trunc]
  split
  · rfl
  · exact (h m (by omega)).symm

lemma uniqueF {Y : DMod} (a b : DModHom EFMod Y)
    (h : ∀ n, DModCat.comp a (inc n) = DModCat.comp b (inc n)) : a = b := by
  apply extH
  intro x
  obtain ⟨k,hk⟩ := bounded x
  have aux : ∀ l, a.toFun ((partialMap inc l).toFun x) =
      b.toFun ((partialMap inc l).toFun x) := by
    intro l
    induction l with
    | zero => exact a.map_zero.trans b.map_zero.symm
    | succ l ih =>
      rw [step, a.map_add, b.map_add, ih]
      exact congrArg (Y.add _) (congrArg (fun z : DModHom (point l) Y =>
        z.toFun (coord x l)) (h l))
  simpa only [rebuild hk] using aux k

lemma compactF (n : Nat) (a : DModHom (point n) EFMod) :
    ∃ (N : Nat) (c : ∀ m, DModHom (point n) (point m)),
      a = (List.range N).foldl (fun acc m => DModCat.add acc (DModCat.comp (inc m) (c m)))
        (DModCat.zero (point n) EFMod) := by
  let c : ∀ m, DModHom (point n) (point m) :=
    fun m => DModCat.comp (pr m) (DModCat.comp efIncl a)
  refine ⟨n+1,c,?_⟩
  apply extH
  intro q
  have aux (N : Nat) :
      DModHom.toFun (M := point n) (N := EFMod)
        ((List.range N).foldl (fun acc m => DModCat.add acc (DModCat.comp (inc m) (c m)))
          (DModCat.zero (point n) EFMod)) q = (partialMap inc N).toFun (a.toFun q) := by
    induction N with
    | zero => rfl
    | succ k ih =>
      erw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, step]
      exact congrArg (fun z => EFMod.add z ((inc k).toFun (coord (a.toFun q) k))) ih
  refine ((aux (n+1)).trans (rebuild ?_)).symm
  have hq : (point n).smul (eDih n) q = q := by
    change Q at q
    change Q.mul (ev (eDih n) n) q = q
    rw [ee, om]
  have h := a.map_smul (eDih n) q
  rw [hq, proj] at h
  intro m hm
  rw [h, sp, if_neg (by omega)]

noncomputable def model : DihedralStableModel DModCat where
  S := SphereMod
  tomDieck := sphereIso
  split := splitting
  EF := {
    coprod := EFMod
    inj := inc
    desc := fun f => extendF f
    desc_inj := fun f n => extH (onSpike f n)
    desc_uniq := fun a b => uniqueF a b
    compact := compactF }

lemma vanish : PhiO2Vanishes EFMod := by
  intro x
  obtain ⟨N,h⟩ := bounded x
  let f : F := {
    toFun := fun k => match k with
      | .o2 => Q.zero
      | .dih n => if n < N then Q.one else Q.zero
    cont := fun q e => ⟨N, fun n hn => by
      simp only [if_neg (Nat.not_lt.mpr hn)]
      exact e⟩ }
  refine ⟨⟨f,rfl⟩,iext ?_⟩
  intro n
  change Q.mul (if n < N then Q.one else Q.zero) (coord x n) = _
  split
  · exact om _
  · exact (zm _).trans (h n (by omega)).symm

lemma detect (a : DModHom EFMod EFMod) (x : I) (n : Nat) :
    coord (a.toFun x) n =
      Q.mul (coord x n) (coord (a.toFun ⟨eDih n,rfl⟩) n) := by
  have h := a.map_smul (eDih n) x
  rw [proj] at h
  unfold spike at h
  erw [a.map_smul] at h
  have k := congrArg (fun z => coord z n) h
  erw [cs, cs, ee, om] at k
  exact k.symm

def fixedI (n : Nat) (q : Q) : PhiDih n EFMod :=
  ⟨spike n q, by rw [proj, sp, if_pos rfl]⟩
def fixedS (n : Nat) (q : Q) : PhiDih n SphereMod :=
  ⟨(spike n q).1, by
    change R.mul (eDih n) (spike n q).1 = (spike n q).1
    exact congrArg (fun z : I => z.1) (fixedI n q).2⟩
lemma fixedBack (n : Nat) (x : PhiDih n SphereMod) :
    fixedS n (ev x.1 n) = x := by
  apply Subtype.ext
  exact (cut n (con (ev x.1 n)) x.1 rfl).trans ((rc _ _).trans x.2)

lemma tailF (f : F) : ∃ N, ∀ n, N ≤ n → ev f n = f.toFun .o2 :=
  f.cont _ rfl
lemma inject (f g : F) (e : restrictDToOpen.toFun f = restrictDToOpen.toFun g) : f = g := by
  have h (n : Nat) : ev f n = ev g n := congrArg (fun z : G => z.toFun n) e
  apply extC
  intro x
  cases x with
  | dih n => exact h n
  | o2 =>
    obtain ⟨a,ha⟩ := tailF f
    obtain ⟨b,hb⟩ := tailF g
    exact (ha (a+b) (by omega)).symm.trans ((h _).trans (hb _ (by omega)))
lemma missing : ∃ g : G, ∀ f : F, restrictDToOpen.toFun f ≠ g := by
  refine ⟨⟨fun n => if n % 2 = 0 then Q.one else Q.zero, fun _ => trivial⟩, ?_⟩
  intro f h
  obtain ⟨a,ha⟩ := tailF f
  have k (n : Nat) (hn : a ≤ n) : (if n % 2 = 0 then Q.one else Q.zero) = f.toFun .o2 :=
    (congrArg (fun z : G => z.toFun n) h.symm).trans (ha n hn)
  have l := (k (2*a) (by omega)).trans (k (2*a+1) (by omega)).symm
  rw [if_pos (by omega), if_neg (by omega)] at l
  exact nz l

def embedD : DSpace → FO2
  | .o2 => .o2
  | .dih n => .dih n
def joinF (z : Q × F) : ContQ FO2Top where
  toFun := fun x => match x with
    | .so2 => z.1
    | .o2 => z.2.toFun .o2
    | .dih n => ev z.2 n
  cont := fun q h => z.2.cont q h
def splitF (f : ContQ FO2Top) : Q × F :=
  (f.toFun .so2, ⟨fun x => f.toFun (embedD x), fun q h => f.cont q h⟩)
def topIso : RingIso (ContQRing FO2Top) (RingProd QRing R) where
  toHom := ⟨splitF,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  invHom := ⟨joinF,extC (by intro x; cases x <;> rfl),extC (by intro x; cases x <;> rfl),
    fun _ _ => extC (by intro x; cases x <;> rfl),
    fun _ _ => extC (by intro x; cases x <;> rfl)⟩
  left_inv := fun _ => extC (by intro x; cases x <;> rfl)
  right_inv := fun _ => Prod.ext rfl (extC (by intro x; cases x <;> rfl))
def seqIso : RingIso B QSeqRing :=
  ⟨⟨ContQ.toFun, rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,
    ⟨fun f => ⟨f,fun _ => trivial⟩,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,
    fun _ => rfl, fun _ => rfl⟩
end DihedralProof

open DihedralProof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_411860.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun h => (nomatch h), fun _ h => (nomatch h), ?_, fun _ h => h,
      extC ?_, extC ?_, extC ?_, extC ?_, ⟨topIso⟩, ?_, ⟨seqIso⟩⟩
    · intro h
      obtain ⟨n,hn⟩ := h rfl
      exact FO2.noConfusion (hn n (Nat.le_refl n))
    · intro x; cases x <;> rfl
    · intro x; cases x <;> rfl
    · intro x; cases x <;> rfl
    · intro x; cases x <;> rfl
    · intro f
      constructor
      · rintro ⟨g,rfl⟩
        exact tailF g
      · rintro ⟨N,h⟩
        exact ⟨⟨f,fun _ e => ⟨N,fun n hn => (h n hn).trans e⟩⟩,rfl⟩
  · intro C M
    exact ⟨reverseIso (diag M) (degree M) (dl M) (ld M), compat M⟩
  · refine ⟨⟨model,rfl,rfl⟩,fun _ _ h => Subtype.ext h, ?_, fun q => ⟨con q,rfl⟩,
      ?_, inject, missing⟩
    · intro f
      exact ⟨fun h => ⟨⟨f,h⟩,rfl⟩,fun ⟨a,e⟩ => e ▸ a.2⟩
    · intro a
      apply extH
      intro x
      obtain ⟨f,h⟩ := vanish x
      have k := a.map_smul f.1 x
      rw [h] at k
      change a.toFun x = Q.mul (f.1.toFun .o2) (a.toFun x) at k
      erw [f.2, zm] at k
      exact k
  · refine ⟨?_, vanish, ?_, ?_⟩
    · intro n
      exact ⟨⟨fun x => coord x.1 n, fixedI n,
        fun x => Subtype.ext ((proj x.1 n).symm.trans x.2),
        fun q => (sp n q n).trans (if_pos rfl)⟩,
        ⟨fun x => ev x.1 n, fixedS n, fixedBack n,
        fun q => (sp n q n).trans (if_pos rfl)⟩⟩
    · intro h
      obtain ⟨f,hf⟩ := h R.one
      change R.mul f.1 R.one = R.one at hf
      erw [R.mul_one] at hf
      exact nz ((congrArg (fun z : F => z.toFun .o2) hf.symm).trans f.2)
    · intro a b h
      apply extH
      intro x
      apply iext
      intro n
      exact (detect a x n).trans ((congrArg (Q.mul (coord x n)) (h n)).trans
        (detect b x n).symm)
