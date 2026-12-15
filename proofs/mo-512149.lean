import OMAStatements.S_mo_512149
import Mathlib.Tactic.Abel

open OMA.S_mo_512149
namespace Descent

variable (A : AbGrp)

local instance (A : AbGrp) : Zero A.Carrier := ⟨A.zero⟩
local instance (A : AbGrp) : Add A.Carrier := ⟨A.add⟩
local instance (A : AbGrp) : Neg A.Carrier := ⟨A.neg⟩
local instance grp (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add a)
  neg_add_cancel a := (A.add_comm _ _).trans (A.add_neg a)
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma az (a : A.Carrier) : A.add a A.zero = a := add_zero a
lemma nz : A.neg A.zero = A.zero := neg_zero
lemma nn (a : A.Carrier) : A.neg (A.neg a) = a := neg_neg a
lemma na (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := neg_add a b
lemma sub0 (a b : A.Carrier) : A.add a (A.neg b) = A.zero ↔ a = b :=
  by change a + -b = 0 ↔ a = b; rw [← sub_eq_add_neg, sub_eq_zero]

lemma mapN {A B : AbGrp} (f : A.Carrier → B.Carrier)
    (hz : f A.zero = B.zero) (ha : ∀ a b, f (A.add a b) = B.add (f a) (f b))
    (a : A.Carrier) : f (A.neg a) = B.neg (f a) := by
  change f (A.neg a) = -(f a)
  symm
  apply neg_eq_of_add_eq_zero_right
  change B.add (f a) (f (A.neg a)) = B.zero
  rw [← ha, A.add_neg, hz]

lemma plus (x y : A.Carrier) : A.add x y = x + y := rfl
lemma minus (x : A.Carrier) : A.neg x = -x := rfl
lemma nil : A.zero = 0 := rfl

lemma sz (i : Int) : zsign A i A.zero = A.zero := by
  unfold zsign
  split <;> first | rfl | exact nz A

lemma sa (i : Int) (a b : A.Carrier) :
    zsign A i (A.add a b) = A.add (zsign A i a) (zsign A i b) := by
  unfold zsign
  split <;> first | rfl | exact na A a b

lemma ss (i j : Int) (a : A.Carrier) :
    zsign A i (zsign A j a) = zsign A (i+j) a := by
  unfold zsign
  split_ifs <;> first | rfl | exact nn A a | omega

section
variable (D : DgCat) {X Y Z : D.Obj} {i j k : Int}

abbrev tr (h : i = j) (x : (D.Hom X Y i).Carrier) :=
  cast (congrArg (fun t => (D.Hom X Y t).Carrier) h) x

lemma asTr (p : (D.Hom X Y i).Carrier = (D.Hom X Y j).Carrier)
    (x : (D.Hom X Y i).Carrier) (h : i = j) : cast p x = tr D h x := rfl
lemma tt (h : i = j) (e : j = k) (x : (D.Hom X Y i).Carrier) :
    tr D e (tr D h x) = tr D (h.trans e) x := by subst j k; rfl
lemma tz (h : i = j) : tr D h (D.Hom X Y i).zero = (D.Hom X Y j).zero := by subst j; rfl
lemma ta (h : i = j) (x y : (D.Hom X Y i).Carrier) :
    tr D h ((D.Hom X Y i).add x y) = (D.Hom X Y j).add (tr D h x) (tr D h y) := by
  subst j; rfl
lemma tn (h : i = j) (x : (D.Hom X Y i).Carrier) :
    tr D h ((D.Hom X Y i).neg x) = (D.Hom X Y j).neg (tr D h x) := by subst j; rfl
lemma ts (h : i = j) (x : (D.Hom X Y i).Carrier) :
    tr D h (zsign (D.Hom X Y i) k x) = zsign (D.Hom X Y j) k (tr D h x) := by
  subst j; rfl
lemma dt (h : i = j) (x : (D.Hom X Y i).Carrier) :
    D.diff j (tr D h x) = tr D (congrArg (· + 1) h) (D.diff i x) := by subst j; rfl
lemma tl (h : i = j) (x : (D.Hom Y Z i).Carrier) (y : (D.Hom X Y k).Carrier) :
    D.comp (tr D h x) y = tr D (congrArg (· + k) h) (D.comp x y) := by subst j; rfl
lemma rt (h : i = j) (x : (D.Hom Y Z k).Carrier) (y : (D.Hom X Y i).Carrier) :
    D.comp x (tr D h y) = tr D (congrArg (k + ·) h) (D.comp x y) := by subst j; rfl

lemma dn (x : (D.Hom X Y i).Carrier) :
    D.diff i ((D.Hom X Y i).neg x) = (D.Hom X Y (i+1)).neg (D.diff i x) :=
  mapN (D.diff i) (D.diff_zero i) (D.diff_add i) x
lemma ln (x : (D.Hom Y Z j).Carrier) (y : (D.Hom X Y i).Carrier) :
    D.comp ((D.Hom Y Z j).neg x) y = (D.Hom X Z (j+i)).neg (D.comp x y) :=
  mapN (fun a => D.comp a y) (D.comp_zero_left y) (fun a b => D.comp_add_left a b y) x
lemma rn (x : (D.Hom Y Z j).Carrier) (y : (D.Hom X Y i).Carrier) :
    D.comp x ((D.Hom X Y i).neg y) = (D.Hom X Z (j+i)).neg (D.comp x y) :=
  mapN (D.comp x) (D.comp_zero_right x) (D.comp_add_right x) y
lemma ls (x : (D.Hom Y Z j).Carrier) (y : (D.Hom X Y i).Carrier) :
    D.comp (zsign (D.Hom Y Z j) k x) y = zsign (D.Hom X Z (j+i)) k (D.comp x y) := by
  unfold zsign
  split <;> first | rfl | exact ln D x y
lemma rs (x : (D.Hom Y Z j).Carrier) (y : (D.Hom X Y i).Carrier) :
    D.comp x (zsign (D.Hom X Y i) k y) = zsign (D.Hom X Z (j+i)) k (D.comp x y) := by
  unfold zsign
  split <;> first | rfl | exact rn D x y
end

section
variable {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
  {W X Y Z : HfpObj G L} {i j k : Int}

lemma heq {x y : HfpHom X Y i} :
    x = y ↔ x.mu = y.mu ∧ x.nu = y.nu ∧ x.gamma = y.gamma := by
  cases x; cases y; simp

lemma tm (p : HfpHom X Y i = HfpHom X Y j) (x : HfpHom X Y i) (e : i = j) :
    (cast p x).mu = tr B e x.mu := by subst j; rfl
lemma tv (p : HfpHom X Y i = HfpHom X Y j) (x : HfpHom X Y i) (e : i = j) :
    (cast p x).nu = tr C e x.nu := by subst j; rfl
lemma tg (p : HfpHom X Y i = HfpHom X Y j) (x : HfpHom X Y i) (e : i = j) :
    (cast p x).gamma =
      tr D (congrArg (· - 1) e) x.gamma := by subst j; rfl

lemma phi (X Y : HfpObj G L) (i : Int)
    (u : (B.Hom X.objB Y.objB i).Carrier) (v : (C.Hom X.objC Y.objC i).Carrier) :
    D.diff i (hfpPhi X Y i u v) = hfpPhi X Y (i+1) (B.diff i u) (C.diff i v) := by
  have closed (E : HfpObj G L) :
      D.diff 0 E.gluing = (D.Hom _ _ (0+1)).zero := E.isEquiv.1
  simp (disch := omega) only [hfpPhi, D.diff_add, dn, dt, D.leibniz, closed,
    G.map_diff, L.map_diff, asTr]
  rw [D.comp_zero_left, D.comp_zero_right, tz, tz, sz, az, AbGrp.zero_add]
  simp only [tt, ts]
  rfl

lemma square (x : HfpHom X Y i) :
    hfpDiff (i+1) (hfpDiff i x) = hfpZero X Y (i+1+1) := by
  refine heq.mpr ⟨B.diff_diff i _, C.diff_diff i _, ?_⟩
  simp (disch := omega) only [hfpDiff, hfpZero, asTr, D.diff_add, dn, dt, phi,
    D.diff_diff, tz, nz, AbGrp.zero_add, tt]
  rw [AbGrp.add_comm, AbGrp.add_neg]

lemma unit (X : HfpObj G L) : hfpDiff 0 (hfpId X) = hfpZero X X 1 := by
  refine heq.mpr ⟨B.diff_id _, C.diff_id _, ?_⟩
  simp (disch := omega) only [hfpDiff, hfpZero, hfpPhi, hfpId, D.diff_zero, G.map_id,
    L.map_id, D.id_comp, D.comp_id, asTr, tz, nz, AbGrp.zero_add]
  exact AbGrp.add_neg _ X.gluing

lemma left (x : HfpHom X Y i) : hfpComp (hfpId Y) x =
    cast (congrArg (fun t => HfpHom X Y t) (Int.zero_add i).symm) x := by
  apply heq.mpr
  simp (disch := omega) only [hfpComp, hfpId, tm, tv, tg, DgCat.id_comp, L.map_id,
    D.comp_zero_left, asTr, tz, AbGrp.zero_add, tt, true_and]
  rfl

lemma right (x : HfpHom X Y i) : hfpComp x (hfpId X) =
    cast (congrArg (fun t => HfpHom X Y t) (Int.add_zero i).symm) x := by
  apply heq.mpr
  simp (disch := omega) only [hfpComp, hfpId, tm, tv, tg, DgCat.comp_id, G.map_id,
    D.comp_zero_right, asTr, tz, sz, az, tt, true_and]

lemma assoc (z : HfpHom Y Z k) (y : HfpHom X Y j) (x : HfpHom W X i) :
    hfpComp z (hfpComp y x) =
    cast (congrArg (fun t => HfpHom W Z t) (Int.add_assoc k j i)) (hfpComp (hfpComp z y) x) := by
  apply heq.mpr
  simp (disch := omega) only [hfpComp, tm, tv, tg, G.map_comp, L.map_comp,
    D.comp_add_left, D.comp_add_right, DgCat.comp_assoc, asTr, tl, rt, ls, rs,
    sa, ss, ta, ts, tt, AbGrp.add_assoc, true_and]

set_option maxHeartbeats 1000000 in
lemma rule (y : HfpHom Y Z j) (x : HfpHom X Y i) :
    hfpDiff (j+i) (hfpComp y x) =
      hfpAdd
        (cast (congrArg (fun m => HfpHom X Z m)
            (show j+1+i = j+i+1 by omega)) (hfpComp (hfpDiff j y) x))
        (let t := cast (congrArg (fun m => HfpHom X Z m) (Int.add_assoc j i 1).symm)
                    (hfpComp y (hfpDiff i x))
         if j % 2 = 0 then t else hfpNeg t) := by
  apply heq.mpr
  by_cases h : j % 2 = 0
  · have h₁ : (j-1) % 2 ≠ 0 := by omega
    have h₂ : (j+1) % 2 ≠ 0 := by omega
    simp (disch := omega) only [hfpComp, hfpDiff, hfpAdd, hfpPhi, tm, tv, tg,
      G.map_comp, L.map_comp, G.map_diff, L.map_diff, DgCat.leibniz,
      D.diff_add, dt, D.comp_add_left, D.comp_add_right, D.comp_assoc,
      asTr, tl, rt, ln, rn, ta, tn, tt, zsign, h, h₁, h₂, ↓reduceIte, true_and]
    simp only [plus, minus]
    abel
  · have h₁ : (j-1) % 2 = 0 := by omega
    have h₂ : (j+1) % 2 = 0 := by omega
    simp (disch := omega) only [hfpComp, hfpDiff, hfpAdd, hfpNeg, hfpPhi, tm, tv, tg,
      G.map_comp, L.map_comp, G.map_diff, L.map_diff, DgCat.leibniz,
      D.diff_add, dn, dt, D.comp_add_left, D.comp_add_right, D.comp_assoc,
      asTr, tl, rt, ln, rn, ta, tn, tt, zsign, h, h₁, h₂, ↓reduceIte, true_and]
    simp only [plus, minus]
    abel
end

abbrev Word (n : Nat) := Fin n → Bool

variable {n : Nat}

def put (a : Bool) (s : Word n) : Word (n+1)
  | ⟨0, _⟩ => a
  | ⟨i+1, h⟩ => s ⟨i, Nat.lt_of_succ_lt_succ h⟩

lemma etaW (s : Word (n+1)) : put (s 0) (fun i => s i.succ) = s := by
  funext ⟨i, hi⟩
  cases i <;> rfl

def cut (k : Fin (n+1)) (s : Word (n+1)) : Word n :=
  fun i => s (if i.val < k.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
              else ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩)

lemma cut0 (a : Bool) (s : Word n) : cut 0 (put a s) = s := by
  funext i
  simp [cut]
  rfl

lemma cutS (a : Bool) (s : Word (n+1)) (k : Fin (n+1)) :
    cut k.succ (put a s) = put a (cut k s) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [cut]; rfl
  | succ i =>
    simp only [cut, Fin.val_succ, Nat.succ_lt_succ_iff, put]
    by_cases h : i < k.val <;> simp only [h, ↓reduceIte]

def δ (f : Word n → A.Carrier) (s : Word (n+1)) :=
  altSum A (n+1) (fun k => f (cut k s))

lemma step (f : Word (n+1) → A.Carrier) (a : Bool) (s : Word (n+1)) :
    δ A f (put a s) = f s - δ A (fun t => f (put a t)) s := by
  change A.add (f (cut 0 (put a s)))
    (A.neg (altSum A (n+1) (fun k => f (cut k.succ (put a s))))) = _
  simp only [cut0, cutS, δ, plus, minus, sub_eq_add_neg]

lemma altSub (f g : Fin n → A.Carrier) :
    altSum A n (fun i => f i - g i) = altSum A n f - altSum A n g := by
  induction n with
  | zero => simp [altSum, nil]
  | succ n ih =>
    simp only [altSum, ih (fun i => f i.succ) (fun i => g i.succ), plus, minus]
    abel

lemma dSub (f g : Word n → A.Carrier) (s : Word (n+1)) :
    δ A (fun t => f t - g t) s = δ A f s - δ A g s :=
  altSub A (fun k => f (cut k s)) (fun k => g (cut k s))

lemma dd (f : Word n → A.Carrier) (s : Word (n+2)) :
    δ A (δ A f) s = 0 := by
  induction n with
  | zero =>
    have e (u v : Word 0) : f u = f v := congrArg f (Subsingleton.elim _ _)
    change A.add (δ A f (cut 0 s)) (A.neg (A.add (δ A f (cut 1 s)) (A.neg A.zero))) = _
    simp only [δ, altSum, nz, az]
    apply (sub0 _ _ _).mpr
    apply e
  | succ n ih =>
    obtain ⟨a,t,rfl⟩ : ∃ a t, s = put a t := ⟨_, _, (etaW s).symm⟩
    rw [step]
    simp only [step]
    rw [dSub, ih, sub_zero, sub_self]

lemma altMap {A B : AbGrp} (G : AbHom A B) (x : A.Carrier) (n : Nat) :
    G.toFun (altSum A n (fun _ => x)) = altSum B n (fun _ => G.toFun x) := by
  induction n with
  | zero => exact G.map_zero
  | succ n ih =>
    rw [altSum, altSum, G.map_add, mapN G.toFun G.map_zero G.map_add, ih]

lemma constAlt (x : A.Carrier) (n : Nat)
    (h : altSum A (n+1) (fun _ => x) = A.zero) : altSum A n (fun _ => x) = x :=
  ((sub0 A _ _).mp h).symm

lemma pureF (s : Word n) (h : allFalse n s = true) : s = fun _ => false := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [allFalse, Bool.and_eq_true] at h
    funext ⟨i, hi⟩
    cases i with
    | zero => simpa using h.1
    | succ i => exact congrFun (ih _ h.2) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

lemma pureT (s : Word n) (h : allTrue n s = true) : s = fun _ => true := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [allTrue, Bool.and_eq_true] at h
    funext ⟨i, hi⟩
    cases i with
    | zero => exact h.1
    | succ i => exact congrFun (ih _ h.2) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

lemma af (n : Nat) : allFalse n (fun _ => false) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih
lemma atv (n : Nat) : allTrue n (fun _ => true) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

variable {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D) {p : Nat}

lemma evU (x : CechCochain B C D p) :
    evalInD G L x (fun _ => false) = G.toFun x.valU := by
  simp [evalInD, af]
lemma evV (x : CechCochain B C D p) :
    evalInD G L x (fun _ => true) = L.toFun x.valV := by
  have h : allFalse (p+1) (fun _ => true) = false := rfl
  simp [evalInD, h, atv]

lemma ev0 (s : Word (p+1)) : evalInD G L (cechZero B C D p) s = D.zero := by
  simp [evalInD, cechZero, G.map_zero, L.map_zero]

lemma evD (x : CechCochain B C D p) :
    evalInD G L (cechDiff G L p x) = δ D (evalInD G L x) := by
  funext s
  by_cases h : allFalse (p+2) s = true
  · rw [pureF s h, evU]
    change G.toFun (altSum B (p+2) (fun _ => x.valU)) =
      altSum D (p+2) (fun _ => evalInD G L x (fun _ => false))
    rw [altMap, evU]
  by_cases k : allTrue (p+2) s = true
  · rw [pureT s k, evV]
    change L.toFun (altSum C (p+2) (fun _ => x.valV)) =
      altSum D (p+2) (fun _ => evalInD G L x (fun _ => true))
    rw [altMap, evV]
  unfold evalInD
  simp only [cechDiff, h, k, Bool.or_eq_true, or_self]
  rfl

lemma extC {x y : CechCochain B C D p} (u : x.valU = y.valU) (v : x.valV = y.valV)
    (e : ∀ s, evalInD G L x s = evalInD G L y s) : x = y := by
  have m : x.valMix = y.valMix := by
    funext s
    by_cases h : allFalse (p+1) s = true
    · rw [pureF s h, x.mix_pureU, y.mix_pureU]
    by_cases k : allTrue (p+1) s = true
    · rw [pureT s k, x.mix_pureV, y.mix_pureV]
    simpa [evalInD, h, k] using e s
  cases x; cases y; congr

lemma squareC (p : Nat) (x : CechCochain B C D p) :
    cechDiff G L (p+1) (cechDiff G L p x) = cechZero B C D (p+2) := by
  apply extC G L
  · exact dd B (fun _ : Word (p+1) => x.valU) (fun _ => false)
  · exact dd C (fun _ : Word (p+1) => x.valV) (fun _ => true)
  · intro s
    rw [evD, evD, ev0]
    exact dd _ _ _

lemma cone (x : CechCochain B C D (p+1))
    (h : cechDiff G L (p+1) x = cechZero B C D (p+2)) (s : Word (p+2)) :
    δ D (fun t => evalInD G L x (put true t)) s = evalInD G L x s := by
  have e : evalInD G L (cechDiff G L (p+1) x) (put true s) = D.zero := by
    rw [h, ev0]
  rw [evD, step] at e
  exact (sub_eq_zero.mp e).symm

lemma high (p : Nat) (x : CechCochain B C D (p+2))
    (h : cechDiff G L (p+2) x = cechZero B C D (p+3)) :
    ∃ y : CechCochain B C D (p+1), cechDiff G L (p+1) y = x := by
  let g : Word (p+2) → D.Carrier := fun t => evalInD G L x (put true t)
  let c : Word (p+1) → D.Carrier := fun t => g (fun _ => t 0)
  let f : Word (p+2) → D.Carrier := fun t => g t - δ D c t
  have pure (a : Bool) : f (fun _ => a) = evalInD G L x (fun _ => a) := by
    exact cone G L x h (fun _ => a)
  let y : CechCochain B C D (p+1) :=
    { valU := x.valU
      valV := x.valV
      valMix := fun s => if allFalse (p+2) s || allTrue (p+2) s then D.zero else f s
      mix_pureU := by simp [af]
      mix_pureV := by simp [atv] }
  have ey : evalInD G L y = f := by
    funext s
    by_cases u : allFalse (p+2) s = true
    · rw [pureF s u, pure, evU, evU]
    by_cases v : allTrue (p+2) s = true
    · rw [pureT s v, pure, evV, evV]
    simp [evalInD, y, u, v]
  refine ⟨y, ?_⟩
  apply extC G L
  · exact constAlt B x.valU (p+3) (congrArg CechCochain.valU h)
  · exact constAlt C x.valV (p+3) (congrArg CechCochain.valV h)
  · intro s
    rw [evD, ey]
    change δ D (fun t => g t - δ D c t) s = _
    rw [dSub, dd, sub_zero]
    exact cone G L x h s

def edge (a b : Bool) : Word 2 := put a (fun _ => b)

lemma edges (s : Word 2) : ∃ a b, s = edge a b := by
  refine ⟨s 0, s 1, ?_⟩
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl
  | _+2 => omega

lemma edgeD (f : Word 1 → A.Carrier) (a b : Bool) :
    δ A f (edge a b) = f (fun _ => b) - f (fun _ => a) := by
  have e : cut 1 (edge a b) = fun _ => a := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl
  change A.add (f (cut 0 (put a (fun _ => b))))
    (A.neg (A.add (f (cut 1 (edge a b))) (A.neg A.zero))) = _
  rw [cut0, e, nz, az]
  rfl

def weight (d : A.Carrier) (s : Word 1) := if s 0 then A.zero else d

lemma evAlt (d : D.Carrier) :
    evalInD G L (altIncl1 d) = δ D (weight D d) := by
  funext s
  obtain ⟨a,b,rfl⟩ := edges s
  rw [edgeD]
  cases a <;> cases b
  · change G.toFun B.zero = d - d
    rw [G.map_zero, sub_self]; rfl
  · change D.neg d = D.zero - d
    rw [nil, zero_sub]; rfl
  · change d = d - D.zero
    rw [nil, sub_zero]
  · change L.toFun C.zero = D.zero - D.zero
    rw [L.map_zero, sub_self]; rfl

lemma two (a : A.Carrier) : altSum A 2 (fun _ => a) = A.zero := by
  simp [altSum, nz, az, A.add_neg]

lemma three (a : A.Carrier) : altSum A 3 (fun _ => a) = a := by
  change A.add a (A.neg (altSum A 2 (fun _ => a))) = a
  rw [two, nz, az]

lemma low (x : CechCochain B C D 0) :
    cechDiff G L 0 x = altIncl1 (twoTermDiff G L (descentProj0 x)) := by
  apply extC G L
  · exact two B x.valU
  · exact two C x.valV
  · intro s
    obtain ⟨a,b,rfl⟩ := edges s
    rw [evD, evAlt, edgeD, edgeD]
    cases a <;> cases b <;>
      simp [evU, evV, weight, twoTermDiff, descentProj0, plus, minus, nil] <;> abel

lemma proj (x : CechCochain B C D 0) :
    descentProj1 (cechDiff G L 0 x) = twoTermDiff G L (descentProj0 x) := by
  rw [low]
  rfl

lemma closed (d : D.Carrier) :
    cechDiff G L 1 (altIncl1 d) = cechZero B C D 2 := by
  apply extC G L
  · exact three B B.zero
  · exact three C C.zero
  · intro s
    rw [evD, evAlt, ev0]
    exact dd _ _ _

lemma h0 (x : CechCochain B C D 0) :
    cechDiff G L 0 x = cechZero B C D 1 ↔ twoTermDiff G L (descentProj0 x) = D.zero := by
  constructor
  · intro h
    rw [← proj, h]; rfl
  · intro h
    rw [low, h]
    refine extC G L rfl rfl ?_
    intro s
    obtain ⟨a,b,rfl⟩ := edges s
    rw [evAlt, ev0, edgeD]
    simp [weight, nil]

lemma h1 (x : CechCochain B C D 1)
    (h : cechDiff G L 1 x = cechZero B C D 2) :
    x = altIncl1 (descentProj1 x) ∧
    ((∃ bc, twoTermDiff G L bc = descentProj1 x) ↔
      ∃ y, cechDiff G L 0 y = x) := by
  have u : x.valU = B.zero := (three B x.valU).symm.trans (congrArg CechCochain.valU h)
  have v : x.valV = C.zero := (three C x.valV).symm.trans (congrArg CechCochain.valV h)
  have w : (fun t : Word 1 => evalInD G L x (put true t)) = weight D (descentProj1 x) := by
    funext t
    have e : t = fun _ => t 0 := by
      funext i
      exact congrArg t (Subsingleton.elim i 0)
    conv => lhs; rw [e]
    unfold weight
    cases t 0
    · have eq : put true (fun _ : Fin 1 => false) = simplexVU := by
        funext ⟨i, hi⟩
        match i with
        | 0 => rfl
        | 1 => rfl
        | _+2 => omega
      rw [eq]; rfl
    · have eq : put true (fun _ : Fin 1 => true) = fun _ => true :=
        etaW (fun _ : Fin 2 => true)
      rw [eq, evV, v, L.map_zero]; rfl
  have ex : x = altIncl1 (descentProj1 x) := by
    refine extC G L u v ?_
    intro s
    rw [evAlt, ← w]
    exact (cone G L x h s).symm
  refine ⟨ex, ?_, ?_⟩
  · rintro ⟨bc,hb⟩
    refine ⟨altIncl0 bc, ?_⟩
    rw [low]
    exact (congrArg (fun d => altIncl1 (B := B) (C := C) d) hb).trans ex.symm
  · rintro ⟨y,hy⟩
    exact ⟨descentProj0 y, (proj G L y).symm.trans (congrArg descentProj1 hy)⟩

end Descent

open Descent

theorem OMA.solution : type_of% @OMA.S_mo_512149.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro B C D G L
    exact ⟨fun _ _ _ x => square x, unit, fun _ _ _ x => left x,
      fun _ _ _ x => right x, fun _ _ _ _ _ _ _ z y x => assoc z y x,
      fun _ _ _ _ _ y x => rule y x⟩
  · intro B C D G L X Y i
    refine ⟨phi X Y i, ?_⟩
    intro x
    rw [heq]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    dsimp only [hfpDiff, hfpZero]
    rw [AbGrp.add_comm, sub0]
  · intro B C D G L
    exact ⟨squareC G L, proj G L, fun bc => ⟨rfl, low G L (altIncl0 bc)⟩,
      fun d => ⟨rfl, Descent.closed G L d⟩, h0 G L, h1 G L, high G L⟩
