import OMAStatements.S_mo_232243
import Mathlib

open OMA.S_mo_232243
namespace Cob
variable {K : FieldData} (A : AugAlg K)

local instance kZero (k : FieldData) : Zero k.Carrier := ⟨k.zero⟩
local instance kAdd (k : FieldData) : Add k.Carrier := ⟨k.add⟩
local instance kNeg (k : FieldData) : Neg k.Carrier := ⟨k.neg⟩
local instance kGroup (k : FieldData) : AddCommGroup k.Carrier where
  add_assoc := k.add_assoc
  add_comm := k.add_comm
  zero_add := k.zero_add
  add_zero a := (k.add_comm _ _).trans (k.zero_add a)
  neg_add_cancel a := (k.add_comm _ _).trans (k.add_neg a)
  nsmul := nsmulRec
  zsmul := zsmulRec

local instance aZero  : Zero A.Carrier := ⟨A.zero⟩
local instance aAdd  : Add A.Carrier := ⟨A.add⟩
local instance aNeg  : Neg A.Carrier := ⟨A.neg⟩
local instance aGroup  : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add a)
  neg_add_cancel a := (A.add_comm _ _).trans (A.add_neg a)
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma az {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {f : X → Y}
    (h : ∀ a b, f (a + b) = f a + f b) : f 0 = 0 := by
  have e := h 0 0
  simpa using e

lemma an {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {f : X → Y}
    (h : ∀ a b, f (a + b) = f a + f b) (x) : f (-x) = -f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← h, neg_add_cancel, az h]

lemma sz (x) : A.smul K.zero x = A.zero :=
  az (f := fun c => A.smul c x) (fun a b => A.add_smul a b x)
lemma sn (c x) : A.smul (K.neg c) x = -A.smul c x :=
  an (f := fun d => A.smul d x) (fun a b => A.add_smul a b x) c
lemma kz (k : FieldData) (x) : k.mul x k.zero = k.zero :=
  az (f := k.mul x) (k.left_distrib x)
lemma augz : A.aug A.zero = K.zero := az (f := A.aug) A.aug_add
lemma zm (x) : A.mul A.zero x = A.zero :=
  az (f := fun a => A.mul a x) (fun a b => A.right_distrib a b x)
lemma mz (x) : A.mul x A.zero = A.zero :=
  az (f := A.mul x) (A.left_distrib x)
lemma sz' (c) : A.smul c A.zero = A.zero :=
  az (f := A.smul c) (A.smul_add c)

lemma ea (u v : Cobar0 K A) :
    cobarEval A (u ++ v) = cobarEval A u + cobarEval A v := by
  induction u with
  | nil => exact (A.zero_add _).symm
  | cons t u ih =>
    obtain ⟨c,w⟩ := t
    simp only [List.cons_append, cobarEval, ih]
    exact (A.add_assoc _ _ _).symm

lemma en (u : Cobar0 K A) : cobarEval A (cobarNeg A u) = -cobarEval A u := by
  induction u with
  | nil => exact (neg_zero : -(0 : A.Carrier) = 0).symm
  | cons t u ih =>
    obtain ⟨c,w⟩ := t
    simp only [cobarNeg, cobarEval, ih, sn]
    change (-A.smul c (wordProd A w)) + (-cobarEval A u) = -(A.smul c (wordProd A w) + cobarEval A u)
    abel

lemma wp (L R : List (AugElem A)) :
    wordProd A (L ++ R) = A.mul (wordProd A L) (wordProd A R) := by
  induction L with
  | nil => exact (A.one_mul _).symm
  | cons a L ih => simp only [List.cons_append, wordProd, ih, A.mul_assoc]

lemma plus (x y) : A.add x y = x + y := rfl
lemma zed : A.zero = (0 : A.Carrier) := rfl

lemma sound {z} (h : IsCobarBdry A z) : cobarEval A z = A.zero := by
  induction h with
  | nil => rfl
  | append _ _ i j => rw [ea, i, j]; exact A.zero_add _
  | swap_mid _ i =>
    rw [ea, ea] at i ⊢
    rw [add_right_comm, i]
  | sub_cancel _ _ i j =>
    rw [ea, en, j, zed, neg_zero, add_zero] at i
    exact i
  | lin_zero => rw [cobarEval, cobarEval, sz, A.zero_add]
  | lin_zero_elem => rw [cobarEval, cobarEval, wp, wordProd, zm, mz, sz', A.zero_add]
  | d_bar | lin_add | lin_add_elem | lin_smul_elem =>
    simp only [cobarEval, wp, wordProd, A.mul_assoc, A.left_distrib, A.right_distrib,
      A.smul_mul_left, A.smul_mul_right, sn, A.mul_smul, A.add_smul, A.smul_add]
    all_goals simp only [plus, zed]
    all_goals abel

variable {A}
lemma rot {u v : Cobar0 K A} (h : IsCobarBdry A (u ++ v)) :
    IsCobarBdry A (v ++ u) := by
  simpa using IsCobarBdry.swap_mid (z₁ := []) (z₂ := u) (z₃ := v) (by simpa using h : IsCobarBdry A ([] ++ u ++ v))

lemma nn (k : FieldData) (c) : k.neg (k.neg c) = c := neg_neg c
lemma nz (k : FieldData) : k.neg k.zero = k.zero := neg_zero

lemma pairB (c : K.Carrier) (w : List (AugElem A)) :
    IsCobarBdry A [(c,w),(K.neg c,w)] := by
  apply IsCobarBdry.sub_cancel (z₂ := [(K.zero,w)]) _ (.lin_zero _)
  simpa only [K.add_neg, List.cons_append, List.nil_append, cobarNeg] using
    IsCobarBdry.lin_add (A := A) c (K.neg c) w

def Red (u v : Cobar0 K A) : Prop :=
  ∀ r, IsCobarBdry A (v ++ r) → IsCobarBdry A (u ++ r)

lemma step {u : Cobar0 K A} {c w}
    (h : IsCobarBdry A (u ++ [(K.neg c,w)])) : Red u [(c,w)] := by
  intro r hr
  apply rot
  apply IsCobarBdry.sub_cancel (z₂ := [(c,w),(K.neg c,w)]) _ (pairB _ _)
  have e := (rot hr).append h
  have f := IsCobarBdry.swap_mid (z₁ := r) (z₂ := [(c,w)]) (z₃ := u ++ [(K.neg c,w)]) e
  simpa [cobarNeg, nn] using f

lemma Red.trans {u v w : Cobar0 K A} (h : Red u v) (g : Red v w) : Red u w :=
  fun r e => h r (g r e)

lemma Red.left {u v : Cobar0 K A} (h : Red u v) (l) : Red (l ++ u) (l ++ v) := by
  intro r e
  rw [List.append_assoc] at e ⊢
  apply rot
  rw [List.append_assoc]
  apply h
  rw [← List.append_assoc]
  exact rot e

lemma Red.right {u v : Cobar0 K A} (h : Red u v) (l) : Red (u ++ l) (v ++ l) := by
  intro r e
  rw [List.append_assoc] at e ⊢
  exact h _ e

lemma flipR (u v : Cobar0 K A) : Red (u ++ v) (v ++ u) := by
  intro r e
  rw [List.append_assoc] at e
  exact IsCobarBdry.swap_mid (rot e)

lemma word (c : K.Carrier) (a : AugElem A) (w : List (AugElem A)) :
    ∃ b : AugElem A, Red [(c,a :: w)] [(K.one,[b])] := by
  induction w generalizing a with
  | nil =>
    have h : A.aug (A.smul c a.val) = K.zero := by rw [A.aug_smul,a.property,kz]
    refine ⟨⟨_,h⟩, step ?_⟩
    have e := IsCobarBdry.lin_smul_elem (K.neg K.one) c [] [] a h
    have m : K.mul (K.neg K.one) c = K.neg c := by
      rw [K.mul_comm, show K.mul c (K.neg K.one) = K.neg (K.mul c K.one) from
        an (f := K.mul c) (K.left_distrib c) K.one, K.mul_comm, K.one_mul]
    rw [m, nn] at e
    exact rot (u := [(K.neg K.one,[⟨_,h⟩])]) (v := [(c,[a])]) e
  | cons b w ih =>
    have h : A.aug (A.mul a.val b.val) = K.zero := by rw [A.aug_mul,b.property,kz]
    obtain ⟨d,hd⟩ := ih ⟨_,h⟩
    refine ⟨d, Red.trans (step ?_) hd⟩
    have e := IsCobarBdry.d_bar (K.neg c) [] w a b h
    rw [nn] at e
    exact rot (u := [(K.neg c,⟨_,h⟩ :: w)]) (v := [(c,a :: b :: w)]) e

def norm (c : K.Carrier) (a : AugElem A) : Cobar0 K A := [(c,[]),(K.one,[a])]

lemma normal (z : Cobar0 K A) : ∃ c a, Red z (norm c a) := by
  induction z with
  | nil =>
    refine ⟨K.zero, ⟨_,augz A⟩, ?_⟩
    intro r e
    have g : IsCobarBdry A (cobarNeg A (norm K.zero ⟨_,augz A⟩)) :=
      IsCobarBdry.append (z₁ := [(K.neg K.zero,[])]) (z₂ := [(K.neg K.one,[⟨_,augz A⟩])])
        (by rw [nz]; exact .lin_zero _) (.lin_zero_elem _ [] [] _)
    apply IsCobarBdry.sub_cancel _ g
    simpa [norm,cobarNeg,nn] using rot e
  | cons t z ih =>
    obtain ⟨d,b,h⟩ := ih
    obtain ⟨c,_|⟨a,w⟩⟩ := t
    · refine ⟨K.add c d,b,(h.left [(c,[])]).trans ?_⟩
      exact (step (u := [(c,[]),(d,[])]) (.lin_add c d [])).right [(K.one,[b])]
    · obtain ⟨x,hx⟩ := word c a w
      have l : A.aug (A.add x.val b.val) = K.zero := by
        rw [A.aug_add,x.property,b.property,K.zero_add]
      refine ⟨d,⟨_,l⟩,(h.left [(c,a::w)]).trans ((hx.right _).trans ?_)⟩
      refine ((flipR [(K.one,[x])] [(d,[])]).right [(K.one,[b])]).trans ?_
      apply Red.left (l := [(d,[])]) (u := [(K.one,[x]),(K.one,[b])]) (v := [(K.one,[⟨_,l⟩])])
      apply step
      have e := IsCobarBdry.lin_add_elem (K.neg K.one) [] [] x b l
      rw [nn] at e
      exact rot (u := [(K.neg K.one,[⟨_,l⟩])]) (v := [(K.one,[x]),(K.one,[b])]) e

lemma kernel (z : Cobar0 K A) (hz : cobarEval A z = A.zero) : IsCobarBdry A z := by
  obtain ⟨c,a,h⟩ := normal z
  have g : IsCobarBdry A (norm c a ++ cobarNeg A (norm c a)) := by
    have e := IsCobarBdry.append (pairB (A := A) c []) (pairB K.one [a])
    have f := IsCobarBdry.swap_mid (z₁ := [(c,[])]) (z₂ := [(K.neg c,[])])
      (z₃ := [(K.one,[a]),(K.neg K.one,[a])]) e
    exact IsCobarBdry.swap_mid (z₁ := norm c a) (z₂ := [(K.neg K.one,[a])])
      (z₃ := [(K.neg c,[])]) f
  have t := sound A (h _ g)
  rw [ea, hz, en, zed, zero_add, neg_eq_zero] at t
  have eq : A.add (A.smul c A.one) a.val = A.zero := by
    simpa only [norm,cobarEval,wordProd,A.mul_one,A.one_smul,plus,zed,add_zero] using t
  have hc := congrArg A.aug eq
  rw [A.aug_add,A.aug_smul,A.aug_one,K.mul_comm,K.one_mul,a.property,augz,
    K.add_comm,K.zero_add] at hc
  rw [hc,sz,A.zero_add] at eq
  have ha : a = ⟨_,augz A⟩ := Subtype.ext eq
  subst c a
  simpa using h [] (by
    rw [List.append_nil]
    exact IsCobarBdry.append (z₁ := [(K.zero,[])]) (z₂ := [(K.one,[⟨_,augz A⟩])])
      (.lin_zero _) (.lin_zero_elem _ [] [] _))

lemma surj (x : A.Carrier) : ∃ z, cobarEval A z = x := by
  let c := A.aug x
  have h : A.aug (A.add (A.smul (K.neg c) A.one) x) = K.zero := by
    rw [A.aug_add,A.aug_smul,A.aug_one,K.mul_comm,K.one_mul,K.add_comm]
    exact K.add_neg _
  refine ⟨norm c ⟨_,h⟩, ?_⟩
  simp only [norm,cobarEval,wordProd,A.mul_one,A.one_smul,plus,zed,add_zero,sn,add_neg_cancel_left]

lemma down {p x} (h : InAugPower A p x) : ∀ q, q ≤ p → InAugPower A q x := by
  induction h with
  | zero x => intro q h; have : q = 0 := by omega
              subst q; exact .zero _
  | zero_elem => exact fun _ _ => .zero_elem _
  | prod ha _ ih =>
    rintro (_|q) h
    · exact .zero _
    · exact .prod ha (ih _ (by omega))
  | add _ _ i j => exact fun q h => .add (i q h) (j q h)
  | smul c _ i => exact fun q h => .smul c (i q h)

lemma stable (x : A.Carrier) {q y} (h : InAugPower A q y) : InAugPower A q (A.mul x y) := by
  induction h with
  | zero => exact .zero _
  | zero_elem => rw [mz]; exact .zero_elem _
  | prod ha h =>
    rw [← A.mul_assoc]
    exact .prod (by rw [A.aug_mul,ha,kz]) h
  | add _ _ i j => rw [A.left_distrib]; exact .add i j
  | smul c _ i => rw [A.smul_mul_right]; exact .smul c i

lemma mult {p q x y} (h : InAugPower A p x) (g : InAugPower A q y) :
    InAugPower A (p+q) (A.mul x y) := by
  induction h with
  | zero => rw [Nat.zero_add]; exact stable _ g
  | zero_elem => rw [zm]; exact .zero_elem _
  | prod ha _ i => rw [Nat.succ_add,A.mul_assoc]; exact .prod ha i
  | add _ _ i j => rw [A.right_distrib]; exact .add i j
  | smul c _ i => rw [A.smul_mul_left]; exact .smul c i

lemma diff {p q x u y v} (hu : InAugPower A p u) (hy : InAugPower A q y)
    (h : InAugPower A (p+1) (A.add x (A.neg u)))
    (g : InAugPower A (q+1) (A.add y (A.neg v))) :
    InAugPower A (p+q+1) (A.add (A.mul x y) (A.neg (A.mul u v))) := by
  have i := mult h hy
  rw [Nat.succ_add] at i
  have j := InAugPower.add i (mult hu g)
  rw [A.right_distrib,A.left_distrib,
    show A.mul (A.neg u) y = -A.mul u y from
      an (f := fun t => A.mul t y) (fun a b => A.right_distrib a b y) u,
    show A.mul u (A.neg v) = -A.mul u v from an (f := A.mul u) (A.left_distrib u) v] at j
  simp only [plus,add_assoc,neg_add_cancel_left] at j
  exact j

lemma graded (G : GradedConnectedAlg K) {p x} (h : InAugPower G.toAugAlg p x) :
    ∀ d, d < p → G.proj d x = G.zero := by
  have z (d) : G.proj d G.zero = G.zero :=
    az (X := G.toAugAlg.Carrier) (Y := G.toAugAlg.Carrier) (f := G.proj d) (G.proj_add d)
  induction h with
  | zero => intro d h; omega
  | zero_elem => exact fun d _ => z d
  | prod ha _ i =>
    rw [Nat.add_comm]
    refine G.proj_mul_vanish 1 _ _ _ ?_ i
    intro d hd
    have : d = 0 := by omega
    rw [this,G.proj_zero_eq,ha,sz]
  | add _ _ i j => intro d h; rw [G.proj_add,i d h,j d h,G.zero_add]
  | smul c _ i => intro d h; rw [G.proj_smul,i d h,sz']

lemma filt {p} {z : Cobar0 K A} (h : InCobarFilt p z) :
    InAugPower A p (cobarEval A z) := by
  induction z with
  | nil => exact .zero_elem _
  | cons t z i =>
    obtain ⟨c,w⟩ := t
    have g : InAugPower A w.length (wordProd A w) := by
      clear h i
      induction w with
      | nil => exact .zero _
      | cons a w j => exact .prod a.property j
    exact .add (.smul c (down g p (h _ (.head _)))) (i fun t ht => h t (.tail _ ht))

lemma liftChain {p} {z : Cobar0 K A} (h : InCobarFilt p z)
    (f : A.Carrier → A.Carrier) (g : K.Carrier × List (AugElem A) → K.Carrier × List (AugElem A))
    (q : Nat) (hl : ∀ t, p ≤ t.2.length → q ≤ (g t).2.length)
    (hf : ∀ c w, A.smul (g (c,w)).1 (wordProd A (g (c,w)).2) = f (A.smul c (wordProd A w)))
    (ha : ∀ x y, f (A.add x y) = A.add (f x) (f y)) :
    ∃ u, InCobarFilt q u ∧ cobarEval A u = f (cobarEval A z) := by
  refine ⟨z.map g, ?_, ?_⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact hl _ (h _ hs)
  · clear h
    induction z with
    | nil => exact (az (f := f) ha).symm
    | cons t z i =>
      obtain ⟨c,w⟩ := t
      rw [List.map_cons]
      change A.add (A.smul (g (c,w)).1 (wordProd A (g (c,w)).2)) _ = _
      rw [hf,i,cobarEval,ha]

lemma represent {p x} (h : InAugPower A p x) :
    ∃ z, InCobarFilt p z ∧ cobarEval A z = x := by
  induction h with
  | zero x =>
    obtain ⟨z,hz⟩ := surj (A := A) x
    exact ⟨z,fun _ _ => Nat.zero_le _,hz⟩
  | zero_elem => exact ⟨[],by simp [InCobarFilt],rfl⟩
  | @prod p a x ha _ i =>
    obtain ⟨z,hz,rfl⟩ := i
    exact liftChain hz (A.mul a) (fun t => (t.1,⟨a,ha⟩ :: t.2)) (p+1)
      (fun _ h => Nat.succ_le_succ h) (fun c w => (A.smul_mul_right c a _).symm) (A.left_distrib a)
  | @smul p c x _ i =>
    obtain ⟨z,hz,rfl⟩ := i
    exact liftChain hz (A.smul c) (fun t => (K.mul c t.1,t.2)) p
      (fun _ h => h) (fun d w => A.mul_smul c d _) (A.smul_add c)
  | add _ _ i j =>
    obtain ⟨z,hz,rfl⟩ := i
    obtain ⟨w,hw,rfl⟩ := j
    refine ⟨z ++ w,?_,ea _ _ _⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (hz t) (hw t)

open scoped Fin.CommRing

def F : FieldData where
  Carrier := Fin 2
  zero := 0
  one := 1
  add := (· + ·)
  neg := id
  mul := (· * ·)
  inv := id
  zero_ne_one := by decide
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide
  mul_inv := by decide

def unitW : W5Carrier := (1,0,0,0,0)
def scale (c : Fin 2) (x : W5Carrier) : W5Carrier :=
  (c*x.1,c*x.2.1,c*x.2.2.1,c*x.2.2.2.1,c*x.2.2.2.2)

set_option maxHeartbeats 1000000 in
def W : AugAlg F where
  Carrier := W5Carrier
  zero := 0
  one := unitW
  add := (· + ·)
  neg := Neg.neg
  mul := w5Mul
  smul := scale
  aug := Prod.fst
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  mul_assoc := by intros; apply Prod.ext <;> simp [w5Mul] <;> split_ands <;> ring
  one_mul := by intros; simp [w5Mul,unitW]
  mul_one := by intros; simp [w5Mul,unitW]
  left_distrib := by intros; apply Prod.ext <;> simp [w5Mul] <;> split_ands <;> ring
  right_distrib := by intros; apply Prod.ext <;> simp [w5Mul] <;> split_ands <;> ring
  one_smul := by intros; simp [F,scale]
  mul_smul := by unfold F; intros; simp [scale,mul_assoc]
  smul_add := by unfold F; intros; simp [scale,mul_add]
  add_smul := by unfold F; intros; simp [scale,add_mul]
  smul_mul_left := by unfold F; intros; apply Prod.ext <;> simp [w5Mul,scale] <;> split_ands <;> ring
  smul_mul_right := by unfold F; intros; apply Prod.ext <;> simp [w5Mul,scale] <;> split_ands <;> ring
  aug_one := rfl
  aug_add := by intros; rfl
  aug_mul := by intros; rfl
  aug_smul := by intros; rfl

def proj (d : Nat) (x : W5Carrier) : W5Carrier :=
  (if d = 0 then x.1 else 0, if d = 2 then x.2.1 else 0,
   if d = 3 then x.2.2.1 else 0, if d = 4 then x.2.2.2.1 else 0,
   if d = 6 then x.2.2.2.2 else 0)

def low (p : Nat) (x : W5Carrier) :=
  (0 < p → x.1 = 0) ∧ (2 < p → x.2.1 = 0) ∧ (3 < p → x.2.2.1 = 0) ∧
  (4 < p → x.2.2.2.1 = 0) ∧ (6 < p → x.2.2.2.2 = 0)

lemma lowIff (p x) : (∀ d, d < p → proj d x = 0) ↔ low p x := by
  have e (i : Nat) (P : Prop) : (∀ d, d < p → d = i → P) ↔ (i < p → P) :=
    ⟨fun h t => h i t rfl, fun h d t s => h (s ▸ t)⟩
  simp [proj,Prod.ext_iff,low,forall_and,e]

lemma vanish {p q i j : Nat} {a b : Fin 2} (x : i < p → a = 0) (y : j < q → b = 0)
    (h : i+j < p+q) : a*b = 0 := by
  by_cases e : i < p
  · rw [x e,zero_mul]
  · rw [y (by omega),mul_zero]

def G : GradedConnectedAlg F where
  toAugAlg := W
  proj := proj
  proj_add := by
    dsimp only [W,F]
    intro d x y
    simp [proj,Prod.ext_iff]
    split_ands <;> split <;> simp
  proj_smul := by
    dsimp only [W,F]
    intro d c x
    simp [proj,scale]
  proj_zero_eq := by
    dsimp only [W,F]
    intro x
    simp [proj,scale,unitW]
  proj_mul_vanish := by
    dsimp only [W,F]
    intro p q x y hx hy
    obtain ⟨a,b,c,d,e⟩ := (lowIff p x).mp hx
    obtain ⟨u,v,w,s,t⟩ := (lowIff q y).mp hy
    apply (lowIff _ (w5Mul x y)).mpr
    simp only [low,w5Mul]
    refine ⟨vanish a u,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [vanish a v h,vanish b u h,add_zero]
    · rw [vanish a w h,vanish c u h,add_zero]
    · rw [vanish a s h,vanish b v h,vanish d u h,add_zero,add_zero]
    · rw [vanish a t h,vanish b s h,vanish c w h,vanish d v h,vanish e u h]
      simp

def X : W5Carrier := (0,0,1,0,0)
def Y : W5Carrier := (0,1,0,0,0)

lemma weighted {p x} (h : InAugPower G.toAugAlg p x) :
    ∀ d, d < 2*p → G.proj d x = G.zero := by
  induction h with
  | zero => intro d h; omega
  | zero_elem => intro d _; change proj d (0 : W5Carrier) = 0; simp [proj,Prod.ext_iff]
  | @prod p a x ha _ i =>
    rw [Nat.mul_succ,Nat.add_comm]
    refine G.proj_mul_vanish 2 (2*p) a x ?_ i
    apply (lowIff 2 a).mpr
    simp [low]
    exact ha
  | add _ _ i j => intro d h; rw [G.proj_add,i d h,j d h,G.zero_add]
  | smul c _ i => intro d h; rw [G.proj_smul,i d h,sz']

lemma notTwo : ¬ InAugPower W 2 X := by
  intro h
  have t := weighted h 3 (by decide)
  exact (by decide : proj 3 X ≠ 0) t

lemma noIso : ¬ ∃ f : W5Carrier → W5Carrier,
    (∀ a b, f a = f b → a = b) ∧ (∀ y, ∃ a, f a = y) ∧
    (∀ a b, f (w5Mul a b) = grW5Mul (f a) (f b)) := by
  rintro ⟨f,inj,sur,m⟩
  obtain ⟨a,ha⟩ := sur 0
  have z := m 0 a
  rw [ha] at z
  simp [w5Mul,grW5Mul] at z
  have h : f (w5Mul Y (w5Mul Y (w5Mul Y Y))) = 0 := z
  simp only [m] at h
  have b := congrArg Prod.fst h
  change (f Y).1 * ((f Y).1 * ((f Y).1 * (f Y).1)) = 0 at b
  have by0 := (by decide : ∀ i : Fin 2, i*(i*(i*i)) = 0 → i = 0) _ b
  have e : f (w5Mul Y (w5Mul Y Y)) = f (w5Mul X X) := rfl
  simp only [m] at e
  have l := congrArg (fun t : W5Carrier => t.2.2.2.2) e
  have sq (t : W5Carrier) : (grW5Mul t t).2.2.2.2 = 0 :=
    (by decide : ∀ a b c d : Fin 2, a*d+b*c+c*b+d*a = 0) t.1 t.2.1 t.2.2.2.1 t.2.2.2.2
  rw [sq] at l
  apply (by decide : w5Mul Y (w5Mul Y Y) ≠ 0)
  apply inj
  change f 0 = 0 at z
  rw [z,m,m]
  simp [grW5Mul,by0,Prod.ext_iff] at l ⊢
  exact l

lemma first (a : W5Carrier) (h : W.aug a = F.zero) : InAugPower W 1 a :=
  (W.mul_one a) ▸ (InAugPower.prod h (.zero W.one) : InAugPower W 1 (W.mul a W.one))

lemma third : InAugPower W 3 (W.mul X X) :=
  InAugPower.prod (a := Y) (A := W) rfl
    (InAugPower.prod (a := Y) (A := W) rfl (first Y rfl))

end Cob

open Cob

theorem OMA.solution : type_of% @OMA.S_mo_232243.main := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro K A
    refine ⟨surj,fun z => ⟨kernel z,sound A⟩,fun p x => ⟨?_,represent⟩⟩
    rintro ⟨z,h,rfl⟩
    exact filt h
  · intro K A
    exact ⟨fun p _ h => down h p (Nat.le_succ p),
      fun _ _ _ _ h g => mult h g,
      fun _ _ _ _ _ _ _ hu hy _ h g => diff hu hy h g⟩
  · exact fun _ G _ _ h => graded G h
  · exact ⟨F,rfl,G,rfl,fun _ _ => rfl,fun _ => rfl,
      ⟨X,rfl,first X rfl,notTwo,(by decide : w5Mul X X ≠ 0),third⟩,noIso⟩
