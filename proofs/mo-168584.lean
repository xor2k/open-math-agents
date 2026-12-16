import OMAStatements.S_mo_168584
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

open OMA.S_mo_168584
namespace LoopProof

variable {m n : Nat}

lemma count (f : SimplexHom m n) (k : Nat) :
    countBelow f k ≤ m+1 ∧ ∀ i : Fin (m+1),
      i.val < countBelow f k ↔ (f.toFun i).val < k := by
  suffices ∀ r, r ≤ m+1 → countBelow.go f k r ≤ r ∧
      ∀ i : Fin (m+1), i.val < r →
        (i.val < countBelow.go f k r ↔ (f.toFun i).val < k) from
    ⟨(this _ (Nat.le_refl _)).1, fun i => (this _ (Nat.le_refl _)).2 i i.isLt⟩
  intro r hr
  induction r with
  | zero => simp [countBelow.go]
  | succ r ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [countBelow.go, dif_pos (show r < m+1 by omega)]
    split
    next h =>
      have e : countBelow.go f k r = r := by
        by_contra hn
        let i : Fin (m+1) := ⟨countBelow.go f k r, by omega⟩
        have l := (b i (by dsimp [i]; omega)).mpr
          (Nat.lt_of_le_of_lt (f.mono i ⟨r, by omega⟩ a) h)
        exact Nat.lt_irrefl _ l
      rw [e]
      exact ⟨Nat.le_refl _, fun i hi => iff_of_true hi
        (Nat.lt_of_le_of_lt (f.mono i _ (Nat.le_of_lt_succ hi)) h)⟩
    next h =>
      refine ⟨by omega, fun i hi => ?_⟩
      by_cases l : i.val < r
      · exact b i l
      · have : i = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]
        simp [h, Nat.not_lt_of_le a]

def cross (i j k : Fin (n+1)) := i.val < k.val ∧ k.val ≤ j.val

lemma cm (f : SimplexHom m n) (k : Fin (n+1)) (i j : Fin (m+1)) :
    cross i j (circleMap f k) ↔ cross (f.toFun i) (f.toFun j) k := by
  obtain ⟨a,b⟩ := count f k.val
  have bi := b i
  have bj := b j
  unfold cross circleMap
  split <;> dsimp only <;> try split
  all_goals try dsimp only
  all_goals omega

lemma ce {k l : Fin (n+1)} (h : ∀ i j, cross i j k ↔ cross i j l) : k = l := by
  have a := h 0 k
  have b := h 0 l
  simp only [cross, Fin.val_zero] at *
  omega

def S : SSetOn (fun n => Fin (n+1)) where
  map := circleMap
  map_id k := ce fun i j => cm _ _ _ _
  map_comp f g k := ce fun i j => by rw [cm, cm, cm]; rfl

variable (G : Grp) {g : Fin n → G.Carrier}

lemma same (g : Fin n → G.Carrier) (a : Nat) : segProd G g a a = G.one := by
  rw [segProd, dif_neg (Nat.lt_irrefl _)]

lemma step (a b : Nat) (h : a ≤ b) (l : b < n) :
    segProd G g a (b+1) = G.mul (segProd G g a b) (g ⟨b,l⟩) := by
  rw [segProd, dif_pos (by omega)]
  simp only [dif_pos l]

lemma unitSeg (g : Fin n → G.Carrier) (a : Nat) (l : a < n) :
    segProd G g a (a+1) = g ⟨a,l⟩ := by
  rw [step G a a (by omega) l, same, G.one_mul]

lemma join (g : Fin n → G.Carrier) (a b c : Nat) (u : a ≤ b) (v : b ≤ c) (w : c ≤ n) :
    G.mul (segProd G g a b) (segProd G g b c) = segProd G g a c := by
  induction c with
  | zero => have : b = 0 := by omega
            subst b
            rw [same, G.mul_one]
  | succ c ih =>
    by_cases h : b = c+1
    · subst b; rw [same, G.mul_one]
    rw [step G b c (by omega) (by omega), ← G.mul_assoc, ih (by omega) (by omega),
      step G a c (by omega) (by omega)]

def pull (f : SimplexHom m n) (g : Fin n → G.Carrier) (j : Fin m) :=
  segProd G g (f.toFun j.castSucc).val (f.toFun j.succ).val

lemma ps (f : SimplexHom m n) (g : Fin n → G.Carrier) (a b : Fin (m+1))
    (h : a.val ≤ b.val) :
    segProd G (pull G f g) a.val b.val =
    segProd G g (f.toFun a).val (f.toFun b).val := by
  obtain ⟨b,hb⟩ := b
  dsimp only at *
  induction b with
  | zero =>
    have e : a = ⟨0,hb⟩ := Fin.ext (by dsimp; omega)
    subst a; rw [same,same]
  | succ b ih =>
    by_cases e : a.val = b+1
    · have eq : a = ⟨b+1,hb⟩ := Fin.ext e
      subst a; rw [same,same]
    rw [step G _ b (by omega) (by omega), ih (by omega) (by omega)]
    exact join G g _ _ _ (f.mono a ⟨b,by omega⟩ (by dsimp; omega))
      (f.mono ⟨b,by omega⟩ ⟨b+1,hb⟩ (by dsimp; omega)) (Nat.le_of_lt_succ (Fin.isLt _))

def B : SSetOn (fun n => Fin n → G.Carrier) where
  map := pull G
  map_id g := funext fun j => unitSeg G g j.val j.isLt
  map_comp f t g := funext fun j => (ps G t g (f.toFun j.castSucc) (f.toFun j.succ)
    (f.mono _ _ (Nat.le_succ j.val))).symm

def conj (x a : G.Carrier) := G.mul (G.mul (G.inv a) x) a

lemma cancel (a b : G.Carrier) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

lemma invprod (a b : G.Carrier) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  conv => rhs; rw [← G.one_mul (G.mul _ _), ← G.inv_mul (G.mul a b), G.mul_assoc]
  rw [G.mul_assoc a b, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv, G.mul_one]

lemma c1 (x : G.Carrier) : conj G x G.one = x := by
  have e := G.inv_mul G.one
  rw [G.mul_one] at e
  unfold conj
  rw [e, G.one_mul, G.mul_one]

def A : SSetOn (fun n => G.Carrier × (Fin n → G.Carrier)) where
  map f p := (conj G p.1 (segProd G p.2 0 (f.toFun 0).val), pull G f p.2)
  map_id p := Prod.ext (by change conj G p.1 (segProd G p.2 0 0) = _; rw [same,c1])
    ((B G).map_id p.2)
  map_comp := by
    intro d m n f t p
    refine Prod.ext ?_ ((B G).map_comp f t p.2)
    change conj G p.1 (segProd G p.2 0 (t.toFun (f.toFun 0)).val) =
      conj G (conj G p.1 (segProd G p.2 0 (t.toFun 0).val))
        (segProd G (pull G t p.2) (0 : Fin (m+1)).val (f.toFun 0).val)
    rw [ps G t p.2 0 _ (Nat.zero_le _), ← join G p.2 0 (t.toFun 0).val _
      (Nat.zero_le _) (t.mono 0 _ (Nat.zero_le _)) (Nat.le_of_lt_succ (Fin.isLt _))]
    simp only [conj, invprod, G.mul_assoc]

def weight (x : G.Carrier) (i j k : Fin (n+1)) :=
  if i.val < k.val ∧ k.val ≤ j.val then x else G.one

def label (x : G.Carrier) (g : Fin n → G.Carrier) (f : SimplexHom m n)
    (k i j : Fin (m+1)) :=
  G.mul (G.inv (segProd G g 0 (f.toFun i).val))
    (G.mul (weight G x i j k) (segProd G g 0 (f.toFun j).val))

lemma chain (a b c u v : G.Carrier) :
    G.mul (G.mul (G.inv a) (G.mul u b)) (G.mul (G.inv b) (G.mul v c)) =
    G.mul (G.inv a) (G.mul (G.mul u v) c) := by
  simp only [G.mul_assoc]
  rw [← G.mul_assoc b, G.mul_inv, G.one_mul]

def path (x : G.Carrier) (g : Fin n → G.Carrier) (f : SimplexHom m n)
    (k : Fin (m+1)) (j : Fin m) := label G x g f k j.castSucc j.succ

lemma pathseg (x : G.Carrier) (g : Fin n → G.Carrier) (f : SimplexHom m n)
    (k a b : Fin (m+1)) (h : a.val ≤ b.val) :
    segProd G (path G x g f k) a.val b.val = label G x g f k a b := by
  obtain ⟨b,hb⟩ := b
  dsimp only at *
  induction b with
  | zero =>
    have e : a = ⟨0,hb⟩ := Fin.ext (by dsimp; omega)
    subst a
    rw [same]
    unfold label weight
    rw [if_neg (by dsimp; omega), G.one_mul, G.inv_mul]
  | succ b ih =>
    by_cases e : a.val = b+1
    · have eq : a = ⟨b+1,hb⟩ := Fin.ext e
      subst a
      rw [same]
      unfold label weight
      rw [if_neg (by dsimp; omega), G.one_mul, G.inv_mul]
    rw [step G _ b (by omega) (by omega), ih (by omega) (by omega)]
    unfold path label
    erw [chain]
    congr 2
    unfold weight
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | rw [G.mul_one] | rw [G.one_mul]

abbrev L := mapSSet S.toSSet (B G).toSSet

def build (p : G.Carrier × (Fin n → G.Carrier)) : (L G).obj n where
  toFun _ q := path G p.1 p.2 q.1 q.2
  naturality t q := by
    funext j
    change path G p.1 p.2 (q.1.comp t) (circleMap t q.2) j =
      pull G t (path G p.1 p.2 q.1 q.2) j
    unfold pull
    erw [pathseg G _ _ _ _ _ _ (t.mono _ _ (Nat.le_succ j.val))]
    unfold path label weight
    have e := cm t q.2 j.castSucc j.succ
    unfold cross at e
    simp only [e]
    rfl

def fixed (i : Fin (n+1)) : SimplexHom 1 n := ⟨fun _ => i, fun _ _ _ => Nat.le_refl _⟩

abbrev M (n : Nat) := SSetHom (prodSSet (deltaSimplex n) S.toSSet) (B G).toSSet

def readLoop (F : M G n) : G.Carrier × (Fin n → G.Carrier) :=
  (F.toFun 1 (fixed 0, (1 : Fin 2)) 0, F.toFun n (SimplexHom.id n, (0 : Fin (n+1))))

lemma base (F : M G n) (t : SimplexHom m n) :
    F.toFun m (t,(0 : Fin (m+1))) = pull G t (readLoop G F).2 :=
  F.naturality t (SimplexHom.id n,(0 : Fin (n+1)))

lemma recover (p : G.Carrier × (Fin n → G.Carrier)) :
    readLoop G (build G p) = p := by
  apply Prod.ext
  · change G.mul (G.inv (segProd G p.2 0 0)) (G.mul (weight G p.1 (0 : Fin 2) 1 1)
      (segProd G p.2 0 0)) = p.1
    unfold weight
    rw [if_pos (by decide), same, G.mul_one]
    have e := G.inv_mul G.one
    rw [G.mul_one] at e
    rw [e,G.one_mul]
  · funext j
    change G.mul (G.inv (segProd G p.2 0 j.val))
      (G.mul (weight G p.1 j.castSucc j.succ 0) (segProd G p.2 0 (j.val+1))) = p.2 j
    unfold weight
    rw [if_neg (by simp), G.one_mul, step G 0 _ (Nat.zero_le _) j.isLt, cancel]

lemma shExt {a b : SimplexHom m n} (h : ∀ i, a.toFun i = b.toFun i) : a = b := by
  cases a; cases b; congr; exact funext h

def triangle (i : Fin (n+1)) (f : SimplexHom 1 n) (h : i.val ≤ (f.toFun 0).val) :
    SimplexHom 2 n where
  toFun j := if j = 0 then i else if j = 1 then f.toFun 0 else f.toFun 1
  mono a b l := by
    have e := f.mono 0 1 (by decide)
    fin_cases a <;> fin_cases b <;> simp_all
    omega

def edge (F : M G n) (f : SimplexHom 1 n) (k : Fin 2) := F.toFun 1 (f,k) 0

lemma tri (F : M G n) (t : SimplexHom 2 n) (k : Fin 3) :
    G.mul (edge G F (t.comp (coface 2)) (circleMap (coface 2) k))
      (edge G F (t.comp (coface 0)) (circleMap (coface 0) k)) =
    edge G F (t.comp (coface 1)) (circleMap (coface 1) k) := by
  have e (i : Fin 3) : edge G F (t.comp (coface i)) (circleMap (coface i) k) =
      pull G (coface i) (F.toFun 2 (t,k)) 0 :=
    congrFun (F.naturality (coface i) (t,k)) 0
  rw [e,e,e]
  exact join G (F.toFun 2 (t,k)) 0 1 2 (by decide) (by decide) (by decide)

lemma unique (F H : M G n) (r : readLoop G F = readLoop G H) : F = H := by
  have b (f : SimplexHom 1 n) : edge G F f 0 = edge G H f 0 := by
    unfold edge
    rw [base,base,r]
  have z (f : SimplexHom 1 n) (h : f.toFun 0 = 0) : edge G F f 1 = edge G H f 1 := by
    let t := triangle 0 f (Nat.zero_le _)
    have a : t.comp (coface 2) = fixed 0 := by
      apply shExt; intro i; fin_cases i
      · rfl
      · exact h
    have d : t.comp (coface 1) = f := by
      apply shExt; intro i; fin_cases i
      · exact h.symm
      · rfl
    have u (P : M G n) :
        G.mul (readLoop G P).1 (edge G P (t.comp (coface 0)) 0) = edge G P f 1 := by
      have l := tri G P t 1
      rw [a,d] at l
      exact l
    rw [← u, ← u H, b, r]
  have all (f : SimplexHom 1 n) (k : Fin 2) : edge G F f k = edge G H f k := by
    fin_cases k
    · exact b f
    let t := triangle 0 f (Nat.zero_le _)
    have a : t.comp (coface 0) = f := by
      apply shExt; intro i; fin_cases i <;> rfl
    have u (P : M G n) :
        G.mul (edge G P (t.comp (coface 2)) 0) (edge G P f 1) =
          edge G P (t.comp (coface 1)) 1 := by
      have l := tri G P t 2
      rw [a] at l
      exact l
    have l := u F
    rw [b, z (t.comp (coface 1)) rfl, ← u H] at l
    exact (cancel G _ _).symm.trans ((congrArg (G.mul (G.inv (edge G H (t.comp (coface 2)) 0))) l).trans (cancel G _ _))
  suffices F.toFun = H.toFun by cases F; cases H; congr
  funext m q j
  let t : SimplexHom 1 m := ⟨fun i => if i = 0 then j.castSucc else j.succ, by
    intro i l h; fin_cases i <;> fin_cases l <;> simp_all⟩
  have u (P : M G n) :
      edge G P (q.1.comp t) (circleMap t q.2) = P.toFun m q j :=
    (congrFun (P.naturality t q) 0).trans (unitSeg G (P.toFun m q) j.val j.isLt)
  rw [← u, ← u H, all]

lemma back (F : M G n) : build G (readLoop G F) = F :=
  unique G _ _ (recover G _)

lemma natural (f : SimplexHom m n) (F : M G n) :
    readLoop G ((L G).map f F) = (A G).map f (readLoop G F) := by
  refine Prod.ext ?_ (base G F f)
  change edge G F (f.comp (fixed 0)) 1 =
    conj G (readLoop G F).1 (segProd G (readLoop G F).2 0 (f.toFun 0).val)
  conv => lhs; rw [← back G F]
  change G.mul (G.inv (segProd G (readLoop G F).2 0 (f.toFun 0).val))
    (G.mul (weight G (readLoop G F).1 (0 : Fin 2) 1 1)
      (segProd G (readLoop G F).2 0 (f.toFun 0).val)) = _
  unfold weight conj
  rw [if_pos (by decide), G.mul_assoc]

def iso : SSetIso (L G) (A G).toSSet where
  toHom := ⟨fun _ => readLoop G, natural G⟩
  invHom := ⟨fun _ => build G, by
    intro m n f p
    apply unique
    erw [natural, recover, recover]
    rfl⟩
  left_inv _ := back G
  right_inv _ := recover G

def vertex : Bij (M G 0) G.Carrier where
  toFun F := (readLoop G F).1
  invFun x := build G (x, Fin.elim0)
  left_inv F := unique G _ _ (by rw [recover]; exact Prod.ext rfl (funext fun i => Fin.elim0 i))
  right_inv x := congrArg Prod.fst (recover G (x, Fin.elim0))

def point (n : Nat) : SimplexHom n 0 := ⟨fun _ => 0, fun _ _ _ => Nat.le_refl _⟩

def liftMap (F : SSetHom S.toSSet (B G).toSSet) : M G 0 where
  toFun n p := F.toFun n p.2
  naturality f p := F.naturality f p.2

def dropMap (F : M G 0) : SSetHom S.toSSet (B G).toSSet where
  toFun n k := F.toFun n (point n,k)
  naturality f k := F.naturality f (point _,k)

def loops : Bij (SSetHom S.toSSet (B G).toSSet) G.Carrier where
  toFun F := (vertex G).toFun (liftMap G F)
  invFun x := dropMap G ((vertex G).invFun x)
  left_inv F := by rw [(vertex G).left_inv]; rfl
  right_inv x := (vertex G).right_inv x

lemma source (F : M G 1) : (vertex G).toFun ((L G).face (n:=0) 1 F) = (readLoop G F).1 := rfl

lemma target (F : M G 1) : (vertex G).toFun ((L G).face (n:=0) 0 F) =
    conj G (readLoop G F).1 ((readLoop G F).2 0) := by
  have e := congrArg Prod.fst (natural G (coface (n:=0) 0) F)
  refine e.trans ?_
  change conj G _ (segProd G (readLoop G F).2 0 1) = _
  rw [unitSeg G _ 0 (by decide)]
  rfl

lemma vinj {F H : M G 0} (e : (vertex G).toFun F = (vertex G).toFun H) : F = H := by
  rw [← (vertex G).left_inv F, ← (vertex G).left_inv H, e]

def arrow (x h : G.Carrier) := build G (n:=1) (x,fun _ => h)

lemma ends (F H : M G 0) (h : G.Carrier)
    (e : conj G ((vertex G).toFun F) h = (vertex G).toFun H) :
    let a := arrow G ((vertex G).toFun F) h
    (L G).face (n:=0) 1 a = F ∧ (L G).face (n:=0) 0 a = H := by
  dsimp only [arrow]
  constructor <;> apply vinj G
  · erw [source, recover]
  · erw [target, recover]; exact e

lemma hom (F H : M G 0) : SimplicialHomotopic (L G) F H ↔
    ConjRel G ((vertex G).toFun F) ((vertex G).toFun H) := by
  constructor
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨(readLoop G a).2 0, (target G a).symm⟩
  · rintro ⟨h,e⟩
    exact ⟨_, ends G F H h e⟩

def stabilizer (F : M G 0) : Bij
    {a : M G 1 // (L G).face (n:=0) 1 a = F ∧ (L G).face (n:=0) 0 a = F}
    {h // conj G ((vertex G).toFun F) h = (vertex G).toFun F} where
  toFun a := ⟨(readLoop G a.val).2 0, by
    have e := target G a.val
    erw [a.property.2, ← source G a.val, a.property.1] at e
    exact e.symm⟩
  invFun h := ⟨_,ends G F F h.val h.property⟩
  left_inv a := by
    apply Subtype.ext
    apply unique G
    dsimp only [arrow]
    rw [recover]
    apply Prod.ext
    · exact (congrArg (vertex G).toFun a.property.1).symm
    · funext i; fin_cases i; rfl
  right_inv h := by
    apply Subtype.ext
    dsimp only [arrow]
    rw [recover]

def quotient : Bij (Quot (SimplicialHomotopic (L G))) (Quot (ConjRel G)) where
  toFun := Quot.lift (fun F => Quot.mk _ ((vertex G).toFun F))
    (fun F H e => Quot.sound ((hom G F H).mp e))
  invFun := Quot.lift (fun x => Quot.mk _ ((vertex G).invFun x))
    (fun x y e => Quot.sound ((hom G _ _).mpr (by rw [(vertex G).right_inv, (vertex G).right_inv]; exact e)))
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ F => exact congrArg (Quot.mk _) ((vertex G).left_inv F)
  right_inv := by
    intro q
    induction q using Quot.ind with
    | _ x => exact congrArg (Quot.mk _) ((vertex G).right_inv x)

def trans {X Y Z : Type} (e : Bij X Y) (f : Bij Y Z) : Bij X Z where
  toFun x := f.toFun (e.toFun x)
  invFun z := e.invFun (f.invFun z)
  left_inv x := by rw [f.left_inv, e.left_inv]
  right_inv z := by rw [e.right_inv, f.right_inv]

def mul6 (a b : Fin 6) : Fin 6 :=
  ⟨((a.val + (if a.val < 3 then b.val else 6 - b.val)) % 3) +
    (if (a.val < 3 ↔ b.val < 3) then 0 else 3), by split_ifs <;> omega⟩

def inv6 (a : Fin 6) : Fin 6 := if a = 1 then 2 else if a = 2 then 1 else a

set_option maxHeartbeats 2000000 in
def D : Grp where
  Carrier := Fin 6
  one := 0
  mul := mul6
  inv := inv6
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

def cls (a : Fin 6) : Fin 3 := if a = 0 then 0 else if a.val < 3 then 1 else 2
def rep (a : Fin 3) : Fin 6 := if a = 0 then 0 else if a = 1 then 1 else 3

def classes : Bij (Quot (ConjRel D)) (Fin 3) where
  toFun := Quot.lift cls (by
    rintro a b ⟨h,rfl⟩
    exact (show ∀ a h : Fin 6, cls a = cls (mul6 (mul6 (inv6 h) a) h) by decide) a h)
  invFun i := Quot.mk _ (rep i)
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ a =>
      apply Quot.sound
      exact (show ∀ a : Fin 6, ∃ h : Fin 6, mul6 (mul6 (inv6 h) (rep (cls a))) h = a by decide) a
  right_inv := (show ∀ i, cls (rep i) = i by decide)

lemma distinct : ∃ F H : M D 0, F ≠ H ∧ SimplicialHomotopic (L D) F H := by
  refine ⟨(vertex D).invFun (1 : Fin 6), (vertex D).invFun (2 : Fin 6), ?_, (hom D _ _).mpr ?_⟩
  · intro h
    have e := congrArg (vertex D).toFun h
    erw [(vertex D).right_inv, (vertex D).right_inv] at e
    exact (by decide : (1 : Fin 6) ≠ 2) e
  · erw [(vertex D).right_inv, (vertex D).right_inv]
    exact ⟨(3 : Fin 6), rfl⟩

lemma face (g : Fin (n+1) → G.Carrier) (i : Fin (n+2)) (j : Fin n) :
    pull G (coface i) g j =
      if j.val + 1 = i.val then G.mul (g j.castSucc) (g j.succ)
      else if j.val < i.val then g j.castSucc else g j.succ := by
  simp only [pull, coface, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> dsimp only <;> first
    | omega
    | exact unitSeg G g _ (by omega)
    | rw [step G _ (j.val+1) (by omega) (by omega), unitSeg G _ _ (by omega)]; rfl

lemma deg (g : Fin n → G.Carrier) (i j : Fin (n+1)) :
    pull G (codeg i) g j =
      if h : j.val < i.val then g ⟨j.val, by omega⟩
      else if he : j.val = i.val then G.one else g ⟨j.val-1, by omega⟩ := by
  simp only [pull, codeg, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> dsimp only <;> first
    | omega
    | exact unitSeg G g _ (by omega)
    | exact same G g _
    | rw [show j.val + 1 - 1 = j.val - 1 + 1 by omega, unitSeg G _ _ (by omega)]

lemma az (x : G.Carrier) (h : Fin (n+1) → G.Carrier) :
    (A G).map (coface (n:=n) 0) (x,h) =
    (conj G x (h 0), pull G (coface (n:=n) 0) h) := by
  refine Prod.ext ?_ rfl
  change conj G x (segProd G h 0 1) = conj G x (h 0)
  rw [unitSeg G _ 0 (by omega)]
  rfl

lemma keep (f : SimplexHom m n) (e : (f.toFun 0).val = 0)
    (x : G.Carrier) (h : Fin n → G.Carrier) :
    (A G).map f (x,h) = (x,pull G f h) := by
  refine Prod.ext ?_ rfl
  change conj G x (segProd G h 0 (f.toFun 0).val) = x
  rw [e,same,c1]

end LoopProof
open LoopProof

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_168584.main := by
  refine ⟨S, B, A, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, ?_, ?_, fun G => ⟨loops G, fun _ => rfl⟩⟩
    · intro G n g
      refine ⟨fun j => ?_, fun j => ?_, fun i _ _ j => face G g i j⟩
      · exact unitSeg G g (j.val+1) (by omega)
      · refine (face G g ⟨n+1,by omega⟩ j).trans ?_
        rw [if_neg (by dsimp; omega), if_pos (by dsimp; omega)]
        rfl
    · exact fun G n i g j => deg G g i j
  · intro G
    refine ⟨fun n x h => az G x h, ?_, ?_, ⟨iso G⟩⟩
    · intro n i hi x h
      exact keep G (coface i) (by simp [coface, hi]) x h
    · intro n i x h
      exact keep G (codeg i) (by simp [codeg]) x h
  · intro G
    exact ⟨hom G, ⟨quotient G⟩, fun F => ⟨stabilizer G F⟩⟩
  · exact ⟨D, ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩⟩, ⟨vertex D⟩, distinct,
      ⟨trans (quotient D) classes⟩⟩
