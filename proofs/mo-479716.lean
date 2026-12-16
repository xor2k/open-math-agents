import OMAStatements.S_mo_479716
import Mathlib
open OMA.S_mo_479716
namespace Aux479
noncomputable section

variable {l m n p : ℕ}
lemma mmext {a b : MonoMap m n} (h : a.toFun = b.toFun) : a = b := by
  cases a; cases b; congr

def Sur (f : MonoMap m n) := Function.Surjective f.toFun

lemma factor (f : MonoMap m n) :
    ∃ (p : ℕ) (i : MonoInj p n) (s : MonoMap m p), Sur s ∧ f = monoComp i.toMono s := by
  let t := Finset.univ.image f.toFun
  have ht : 0 < t.card := Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin (m+1)))⟩
  let e := t.orderIsoOfFin (show t.card = t.card - 1 + 1 by omega)
  let u : Fin (m+1) → t := fun j => ⟨f.toFun j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨_, ⟨⟨fun j => (e j).val, fun _ _ h => e.monotone h⟩,
    fun _ _ h => e.strictMono h⟩, ⟨fun j => e.symm (u j),
      fun a b h => e.symm.monotone (show u a ≤ u b from f.mono a b h)⟩, ?_, ?_⟩
  · intro j
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (e j).property
    exact ⟨a, e.symm_apply_eq.mpr (Subtype.ext ha)⟩
  · apply mmext
    exact funext fun a => (congrArg Subtype.val (e.apply_symm_apply (u a))).symm


lemma iext {a b : MonoInj m n} (h : a.toMono.toFun = b.toMono.toFun) : a = b := by
  cases a; cases b; congr 1; exact mmext h

lemma uniq {s : MonoMap m p} {t : MonoMap m l} (hs : Sur s) (ht : Sur t)
    {i : MonoInj p n} {j : MonoInj l n} (h : monoComp i.toMono s = monoComp j.toMono t) :
    p = l ∧ HEq i j ∧ HEq s t := by
  have hi : StrictMono i.toMono.toFun := fun _ _ => i.strictMono _ _
  have hj : StrictMono j.toMono.toFun := fun _ _ => j.strictMono _ _
  have eq (a) : i.toMono.toFun (s.toFun a) = j.toMono.toFun (t.toFun a) :=
    congrArg (fun f => f.toFun a) h
  let r := Function.surjInv hs
  have hr (a) : j.toMono.toFun (t.toFun (r a)) = i.toMono.toFun a :=
    (eq _).symm.trans (congrArg _ (Function.surjInv_eq hs a))
  have hm : StrictMono (fun a => t.toFun (r a)) := by
    intro a b hab
    apply hj.lt_iff_lt.mp
    rw [hr, hr]
    exact hi hab
  have hu : Function.Surjective (fun a => t.toFun (r a)) := by
    intro b
    obtain ⟨a,rfl⟩ := ht b
    exact ⟨s.toFun a, hj.injective ((hr _).trans (eq a))⟩
  have hc := Fintype.card_congr (Equiv.ofBijective _ ⟨hm.injective, hu⟩)
  simp only [Fintype.card_fin, Nat.succ.injEq] at hc
  subst l
  have hij : i = j := iext (funext fun a => by
    have := hr a
    rw [show t.toFun (r a) = a from congrFun hm.eq_id a] at this
    exact this.symm)
  subst j
  exact ⟨rfl, HEq.rfl, heq_of_eq (mmext (funext fun a => hi.injective (eq a)))⟩

variable {A : SemiSimpSet}
structure Free (A : SemiSimpSet) (m : ℕ) where
  dim : ℕ
  s : MonoMap m dim
  sur : Sur s
  x : A.obj dim

def gen (f : MonoMap m n) (x : A.obj n) : Free A m :=
  Classical.choose (show ∃ a : Free A m, ∃ i : MonoInj a.dim n,
      f = monoComp i.toMono a.s ∧ a.x = A.actInj i x from by
    obtain ⟨p,i,s,h,e⟩ := factor f
    exact ⟨⟨p,s,h,A.actInj i x⟩,i,e,rfl⟩)

lemma norm (i : MonoInj p n) (s : MonoMap m p) (h : Sur s) (x : A.obj n) :
    gen (monoComp i.toMono s) x = (⟨p,s,h,A.actInj i x⟩ : Free A m) := by
  unfold gen
  generalize_proofs hp
  obtain ⟨j,e,d⟩ := Classical.choose_spec hp
  generalize Classical.choose hp = a at j e d ⊢
  rcases a with ⟨l,t,ht,y⟩
  obtain ⟨rfl,hj,hs⟩ := uniq h ht e
  cases hj; cases hs
  congr 1

lemma normS (s : MonoMap m p) (h : Sur s) (x : A.obj p) :
    gen s x = (⟨p,s,h,x⟩ : Free A m) := by
  have e := norm (monoInjId p) s h x
  rw [A.actInj_id] at e
  exact e

def pull (f : MonoMap l m) (a : Free A m) := gen (monoComp a.s f) a.x

lemma pullgen (g : MonoMap m n) (f : MonoMap l m) (x : A.obj n) :
    pull f (gen g x) = gen (monoComp g f) x := by
  obtain ⟨p,i,s,h,rfl⟩ := factor g
  rw [norm i s h]
  change gen (monoComp s f) _ = gen (monoComp i.toMono (monoComp s f)) _
  obtain ⟨q,j,t,u,e⟩ := factor (monoComp s f)
  rw [e, norm j t u, A.actInj_comp i j x |>.symm]
  exact (norm (monoInjComp i j) t u x).symm

def free (A : SemiSimpSet) : SimpSet where
  obj := Free A
  act := pull
  act_id := fun _ a => normS a.s a.sur a.x
  act_comp := fun g f a => (pullgen (monoComp a.s g) f a.x).symm

def eta (A : SemiSimpSet) : SemiSimpMap A (forgetDeg (free A)) where
  map := fun n x => ⟨n,monoId n,Function.surjective_id,x⟩
  natural := fun f x => (norm f (monoId _) Function.surjective_id x).symm

variable {X Y : SimpSet}
def liftF (g : SemiSimpMap A (forgetDeg Y)) {m} (a : Free A m) :=
  Y.act a.s (g.map _ a.x)

lemma liftgen (g : SemiSimpMap A (forgetDeg Y)) (f : MonoMap m n) (x : A.obj n) :
    liftF g (gen f x) = Y.act f (g.map _ x) := by
  obtain ⟨p,i,s,h,rfl⟩ := factor f
  rw [norm i s h]
  exact (congrArg (Y.act s) (g.natural i x)).trans (Y.act_comp _ _ _).symm

lemma sext {a b : SimpMap X Y} (h : ∀ n x, a.map n x = b.map n x) : a = b := by
  cases a; cases b; congr; exact funext fun n => funext (h n)

lemma uext {B : SemiSimpSet} {a b : SemiSimpMap A B}
    (h : ∀ n x, a.map n x = b.map n x) : a = b := by
  cases a; cases b; congr; exact funext fun n => funext (h n)

lemma adj (A : SemiSimpSet) : IsFreeDegReplacement A (free A) (eta A) := by
  intro Y
  refine ⟨fun f => semiSimpComp (forgetDegMap f) (eta A),
    fun g => ⟨fun _ => liftF g, fun f a =>
      (liftgen g (monoComp a.s f) a.x).trans (Y.act_comp _ _ _)⟩,
    fun _ => rfl, ?_, fun g => uext fun n x => Y.act_id n (g.map n x)⟩
  intro f
  apply sext
  intro n a
  change Free A n at a
  exact (f.natural a.s ((eta A).map _ a.x)).symm.trans
    (congrArg (f.map n) (normS a.s a.sur a.x))

lemma faithful (f g : SimpMap X Y) (h : forgetDegMap f = forgetDegMap g) : f = g :=
  sext fun n x => congrArg (fun a => a.map n x) h


variable {C D : SmallCat}
structure Arr (C : SmallCat) where
  a : C.Obj
  b : C.Obj
  f : C.Hom a b

def ar {a b : C.Obj} (f : C.Hom a b) : Arr C := ⟨a,b,f⟩
def mul (g f : Arr C) : Arr C := by
  classical
  exact if h : f.b = g.a then ar (C.comp g.f (h ▸ f.f : C.Hom f.a g.a)) else f

variable {a b c d : C.Obj}
lemma prodAr (g : C.Hom b c) (f : C.Hom a b) :
    mul (ar g) (ar f) = ar (C.comp g f) := by
  unfold mul
  rw [dif_pos (show (ar f).b = (ar g).a from rfl)]
  rfl

lemma ainj {f g : C.Hom a b} (h : ar f = ar g) : f = g := by cases h; rfl

lemma massoc (h g f : Arr C) (u : f.b = g.a) (v : g.b = h.a) :
    mul h (mul g f) = mul (mul h g) f := by
  rcases f with ⟨i,j,f⟩
  rcases g with ⟨k,l,g⟩
  rcases h with ⟨m,n,h⟩
  change j = k at u
  change l = m at v
  subst k m
  change mul (ar h) (mul (ar g) (ar f)) = mul (mul (ar h) (ar g)) (ar f)
  rw [prodAr, prodAr, prodAr, prodAr, C.comp_assoc]

def ed (s : NerveSimplex C n) (i j : Fin (n+1)) (h : i ≤ j) :=
  ar (s.edge i j h)

lemma triangle (s : NerveSimplex C n) (i j k : Fin (n+1)) (u : i ≤ j) (v : j ≤ k) :
    mul (ed s j k v) (ed s i j u) = ed s i k (u.trans v) := by
  unfold ed
  rw [prodAr, s.edge_comp]

lemma nexts {s t : NerveSimplex C n}
    (h : ∀ i j u, ed s i j u = ed t i j u) : s = t := by
  have e : s.vtx = t.vtx := funext fun i => congrArg Arr.a (h i i le_rfl)
  cases s; cases t
  dsimp at e
  subst_vars
  congr 1
  exact funext fun i => funext fun j => funext fun u => ainj (h i j u)

def get (f : Arr C) (u : f.a = a) (v : f.b = b) : C.Hom a b := u ▸ v ▸ f.f
lemma pack (f : Arr C) (u : f.a = a) (v : f.b = b) : ar (get f u v) = f := by
  subst a b; rfl

abbrev skip (j : Fin (n+2)) := (cofaceInj j).toMono.toFun
def down (j i : Fin (n+2)) : Fin (n+1) :=
  ⟨if i.val < j.val then i.val else i.val - 1, by split <;> omega⟩

lemma ds (j : Fin (n+2)) (i : Fin (n+1)) : down j (skip j i) = i := by
  apply Fin.ext
  simp only [down, skip, cofaceInj]
  split_ifs <;> simp_all <;> omega

lemma sd {j i : Fin (n+2)} (h : i ≠ j) : skip j (down j i) = i := by
  apply Fin.ext
  simp only [down, skip, cofaceInj]
  split_ifs <;> simp_all <;> omega

lemma sn (j : Fin (n+2)) (i : Fin (n+1)) : skip j i ≠ j := by
  rw [Ne, Fin.ext_iff]
  simp only [skip, cofaceInj]
  split <;> simp only [Fin.val_mk] <;> omega

lemma dm (k : Fin (n+2)) {i j : Fin (n+2)} (h : i ≤ j) : down k i ≤ down k j := by
  simp only [down, Fin.mk_le_mk]
  split_ifs <;> omega

def faceE (s : NerveSimplex C n) (k i j : Fin (n+2)) (h : i ≤ j) :=
  ed s (down k i) (down k j) (dm k h)

lemma inter (i j : Fin (n+3)) (ij : i.val < j.val)
    (s t : NerveSimplex C (n+1))
    (e : (nerve C).act (cofaceInj ⟨i.val, by omega⟩).toMono t =
      (nerve C).act (cofaceInj ⟨j.val-1, by omega⟩).toMono s)
    (a b : Fin (n+3)) (ab : a ≤ b) (ai : a ≠ i) (aj : a ≠ j)
    (bi : b ≠ i) (bj : b ≠ j) :
    faceE s i a b ab = faceE t j a b ab := by
  let u : Fin (n+2) := ⟨i.val, by omega⟩
  let v : Fin (n+2) := ⟨j.val-1, by omega⟩
  have r (x : Fin (n+3)) (xi : x ≠ i) (xj : x ≠ j) :
      skip v (down u (down j x)) = down i x ∧ skip u (down u (down j x)) = down j x := by
    have ne : down j x ≠ u := by
      rw [Ne, Fin.ext_iff]; simp only [down,u]; split <;> omega
    refine ⟨?_, sd ne⟩
    apply Fin.ext
    simp only [skip, cofaceInj, down, u, v]
    by_cases h : x.val < i.val <;> by_cases g : x.val < j.val <;>
      simp only [h,g,if_true,if_false] <;> split_ifs <;> simp only [Fin.val_mk] at * <;> omega
  have z := congrArg (fun w : NerveSimplex C n =>
    ed w _ _ (dm u (dm j ab))) e.symm
  change ed s (skip v (down u (down j a))) (skip v (down u (down j b))) _ =
    ed t (skip u (down u (down j a))) (skip u (down u (down j b))) _ at z
  simpa only [faceE,(r a ai aj).1,(r b bi bj).1,(r a ai aj).2,(r b bi bj).2] using z

lemma mend (g f : Arr C) (h : f.b = g.a) : (mul g f).a = f.a ∧ (mul g f).b = g.b := by
  unfold mul
  rw [dif_pos h]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 2000000 in
lemma horns (C : SmallCat) : HasUniqueInnerHornFillers (nerve C) := by
  intro n k lo hi H compat
  have zero : (0 : Fin (n+3)).val = 0 := rfl
  have last : (Fin.last (n+2)).val = n+2 := rfl
  let F (r : Fin (n+3)) (hr : r ≠ k) := faceE (H r hr : NerveSimplex C (n+1)) r
  have agree (r s : Fin (n+3)) (hr : r ≠ k) (hs : s ≠ k)
      (i j : Fin (n+3)) (h : i ≤ j) (x : i ≠ r) (y : j ≠ r) (z : i ≠ s) (w : j ≠ s) :
      F r hr i j h = F s hs i j h := by
    rcases lt_trichotomy r s with l|l|l
    · exact inter r s l _ _ (compat r s hr hs l) i j h x z y w
    · subst s; rfl
    · exact (inter s r l _ _ (compat s r hs hr l) i j h z x w y).symm
  have ex (i j : Fin (n+3)) (h : i ≤ j) : ∃ f : Arr C,
      (∀ r hr, i ≠ r → j ≠ r → f = F r hr i j h) ∧
      ∀ q : i = 0 ∧ j = Fin.last (n+2), f = mul (F 0 (by omega) k j (by omega))
        (F (Fin.last _) (by omega) i k (by omega)) := by
    by_cases q : i = 0 ∧ j = Fin.last (n+2)
    · refine ⟨mul (F 0 (by omega) k j (by omega))
        (F (Fin.last _) (by omega) i k (by omega)), ?_, fun _ => rfl⟩
      intro r hr x y
      rw [agree 0 r _ hr k j _ (by omega) (by omega) (Ne.symm hr) y,
        agree (Fin.last _) r _ hr i k _ (by omega) (by omega) x (Ne.symm hr)]
      exact triangle _ _ _ _ _ _
    · by_cases u : i = 0
      · exact ⟨_, fun r hr x y => agree (Fin.last _) r (by omega) hr i j h
          (by omega) (by omega) x y, fun z => (q z).elim⟩
      · exact ⟨_, fun r hr x y => agree 0 r (by omega) hr i j h u (by omega) x y, fun z => (q z).elim⟩
  choose E spec using ex
  have law (i j : Fin (n+3)) (h : i ≤ j) := (spec i j h).1
  have long (i j : Fin (n+3)) (h : i ≤ j) (q : i = 0 ∧ j = Fin.last (n+2)) :
      E i j h = mul (E k j (by omega)) (E i k (by omega)) := by
    rw [law k j _ 0 (by omega) (by omega) (by omega),
      law i k _ (Fin.last _) (by omega) (by omega) (by omega)]
    exact (spec i j h).2 q
  have short (i j : Fin (n+3)) (h : i ≤ j) (q : ¬ (i = 0 ∧ j = Fin.last (n+2))) :
      (E i j h).a = (E i i le_rfl).a ∧ (E i j h).b = (E j j le_rfl).a := by
    have localE (r : Fin (n+3)) (hr : r ≠ k) (x : i ≠ r) (y : j ≠ r) :
        (E i j h).a = (E i i le_rfl).a ∧ (E i j h).b = (E j j le_rfl).a := by
      rw [law i j h r hr x y, law i i _ r hr x x, law j j _ r hr y y]
      exact ⟨rfl,rfl⟩
    by_cases u : i = 0
    · exact localE (Fin.last _) (by omega) (by omega) (by omega)
    · exact localE 0 (by omega) u (by omega)

  have ends (i j : Fin (n+3)) (h : i ≤ j) :
      (E i j h).a = (E i i le_rfl).a ∧ (E i j h).b = (E j j le_rfl).a := by
    by_cases q : i = 0 ∧ j = Fin.last (n+2)
    · rw [long i j h q]
      have x := short i k (by omega) (by omega)
      have y := short k j (by omega) (by omega)
      have z := mend _ _ (x.2.trans y.1.symm)
      exact ⟨z.1.trans x.1,z.2.trans y.2⟩
    exact short i j h q
  have tri (i j l : Fin (n+3)) (u : i ≤ j) (v : j ≤ l)
      (q : ¬ (i = 0 ∧ l = Fin.last (n+2))) :
      mul (E j l v) (E i j u) = E i l (u.trans v) := by
    have aux (r : Fin (n+3)) (hr : r ≠ k) (x : i ≠ r) (y : j ≠ r) (z : l ≠ r) :
        mul (E j l v) (E i j u) = E i l (u.trans v) := by
      rw [law j l _ r hr y z, law i j _ r hr x y, law i l _ r hr x z]
      exact triangle _ _ _ _ _ _
    by_cases t : i = 0
    · exact aux (Fin.last _) (by omega) (by omega) (by omega) (by omega)
    exact aux 0 (by omega) t (by omega) (by omega)
  have alltri (i j l : Fin (n+3)) (u : i ≤ j) (v : j ≤ l) :
      mul (E j l v) (E i j u) = E i l (u.trans v) := by
    by_cases q : i = 0 ∧ l = Fin.last (n+2)
    · rw [long i l _ q]
      have ma (a b c d : Fin (n+3)) (x : a ≤ b) (y : b ≤ c) (z : c ≤ d) :=
        massoc (E c d z) (E b c y) (E a b x)
          ((ends _ _ x).2.trans (ends _ _ y).1.symm)
          ((ends _ _ y).2.trans (ends _ _ z).1.symm)
      rcases le_total j k with t|t
      · rw [← tri i j k u t (by omega), ma, show mul (E k l (by omega)) (E j k t) =
          E j l v from by
            by_cases w : j = 0 ∧ l = Fin.last (n+2)
            · exact (long _ _ _ w).symm
            exact tri _ _ _ _ _ w]
      · rw [← tri k j l t v (by omega), ← ma, show mul (E k j t) (E i k (by omega)) =
          E i j u from by
            by_cases w : i = 0 ∧ j = Fin.last (n+2)
            · exact (long _ _ _ w).symm
            exact tri _ _ _ _ _ w]
    exact tri _ _ _ u v q
  let T : NerveSimplex C (n+2) :=
    { vtx := fun i => (E i i le_rfl).a
      edge := fun i j h => get (E i j h) (ends i j h).1 (ends i j h).2
      edge_id := by
        intro i
        apply ainj
        rw [pack]
        obtain ⟨r,hr,x⟩ : ∃ r : Fin (n+3), r ≠ k ∧ i ≠ r := by
          by_cases h : i = 0
          · exact ⟨Fin.last _,by omega,by omega⟩
          exact ⟨0,by omega,h⟩
        rw [law i i _ r hr x x]
        exact congrArg ar ((H r hr : NerveSimplex C _).edge_id _)
      edge_comp := by
        intro i j l u v
        apply ainj
        rw [← prodAr, pack, pack, pack]
        exact alltri i j l u v }
  have te (i j : Fin (n+3)) (h : i ≤ j) : ed T i j h = E i j h := pack _ _ _
  refine ⟨T, ?_, ?_⟩
  · intro r hr
    apply nexts
    intro i j h
    change ed T (skip r i) (skip r j) _ = _
    rw [te, law _ _ _ r hr (sn r i) (sn r j)]
    simp only [F, faceE, ds]
  intro S hs
  change NerveSimplex C (n+2) at S
  have matchE (i j : Fin (n+3)) (h : i ≤ j) (r : Fin (n+3)) (hr : r ≠ k)
      (x : i ≠ r) (y : j ≠ r) : ed S i j h = E i j h := by
    rw [law i j h r hr x y]
    unfold F faceE
    rw [← hs r hr]
    change _ = ed S (skip r (down r i)) (skip r (down r j)) _
    simp only [sd x, sd y]
  apply nexts
  intro i j h
  rw [te]
  by_cases q : i = 0 ∧ j = Fin.last (n+2)
  · rw [long i j h q, ← matchE k j _ 0 (by omega) (by omega) (by omega),
      ← matchE i k _ (Fin.last _) (by omega) (by omega) (by omega), triangle]
  by_cases t : i = 0
  · exact matchE _ _ h (Fin.last _) (by omega) (by omega) (by omega)
  exact matchE _ _ h 0 (by omega) t (by omega)

def pair (i j : Fin (n+1)) (h : i ≤ j) : MonoMap 1 n where
  toFun := fun a => if a.val = 0 then i else j
  mono := by intro a b u; split_ifs <;> omega

def topEdge (s : NerveSimplex C 1) := ed s 0 1 (by decide)

lemma idem (s : NerveSimplex D 1)
    (iso : IsCatIso D (s.edge 0 1 (by decide)))
    (e : mul (topEdge s) (topEdge s) = topEdge s)
    (loop : (topEdge s).a = (topEdge s).b) :
    topEdge s = ar (D.id (topEdge s).a) := by
  suffices ∀ (x y : D.Obj) (f : D.Hom x y), IsCatIso D f →
      mul (ar f) (ar f) = ar f → x = y → ar f = ar (D.id x) from
    this _ _ _ iso e loop
  rintro x y f ⟨g,u,v⟩ h rfl
  rw [prodAr] at h
  have t := congrArg (D.comp g) (ainj h)
  rw [D.comp_assoc,u,D.id_comp] at t
  exact congrArg ar t

abbrev NMap (C D : SmallCat) := SemiSimpMap (forgetDeg (nerve C)) (forgetDeg (nerve D))
def appN (F : NMap C D) (s : NerveSimplex C n) : NerveSimplex D n := F.map n s
def res (f : MonoMap m n) (s : NerveSimplex C n) : NerveSimplex C m := (nerve C).act f s

lemma strictEdge (F : NMap C D) (s : NerveSimplex C n) (i j : Fin (n+1)) (h : i < j) :
    topEdge (appN F (res (pair i j h.le) s)) = ed (appN F s) i j h.le := by
  let f : MonoInj 1 n := ⟨pair i j h.le, by
    intro x y u
    simp only [pair]
    split_ifs <;> omega⟩
  exact congrArg (@topEdge D) (F.natural f s)

lemma unitE (F : NMap C D) (w : IsWeaklyUnitalNerveMap C D F)
    (s : NerveSimplex C 0) :
    let t := appN F (res codegen0 s)
    topEdge t = ar (D.id (topEdge t).a) := by
  let t := appN F (res codegen0 s)
  let r := res (⟨fun _ => 0, fun _ _ _ => le_rfl⟩ : MonoMap 2 0) s
  have z (i j : Fin 3) (h : i < j) :
      topEdge t = ed (appN F r) i j h.le := strictEdge F r i j h
  have l := z 0 1 (by decide)
  have m := z 1 2 (by decide)
  have p := z 0 2 (by decide)
  apply idem t (w s)
  · exact (congrArg₂ mul m l).trans ((triangle _ _ _ _ _ _).trans p.symm)
  exact (congrArg Arr.a m).trans (congrArg Arr.b l.symm)

lemma allEdge (F : NMap C D) (w : IsWeaklyUnitalNerveMap C D F)
    (s : NerveSimplex C n) (i j : Fin (n+1)) (h : i ≤ j) :
    topEdge (appN F (res (pair i j h) s)) = ed (appN F s) i j h := by
  rcases h.eq_or_lt with rfl|u
  · let f : MonoInj 0 n := ⟨⟨fun _ => i,fun _ _ _ => le_rfl⟩,by intro a b h; omega⟩
    have e : pair i i le_rfl = monoComp f.toMono codegen0 := mmext (by funext a; simp [pair,f,monoComp])
    rw [e]
    let t := res f.toMono s
    refine (unitE F w t).trans ?_
    have v := congrArg (fun x : NerveSimplex D 0 => x.vtx 0)
      (F.natural (⟨⟨fun _ => 0,fun _ _ _ => le_rfl⟩,by intro a b h; omega⟩ : MonoInj 0 1)
        (res codegen0 t)) -- vertex
    unfold ed
    rw [(appN F s).edge_id]
    have a : (appN F (res codegen0 t)).vtx 0 = (appN F s).vtx i :=
      v.symm.trans (congrArg (fun x : NerveSimplex D 0 => x.vtx 0) (F.natural f s))
    exact congrArg (fun y => ar (D.id y)) a
  exact strictEdge F s i j u

lemma naturalN (F : NMap C D) (w : IsWeaklyUnitalNerveMap C D F)
    (f : MonoMap m n) (s : NerveSimplex C n) :
    appN F (res f s) = res f (appN F s) := by
  apply nexts
  intro i j h
  have e : monoComp f (pair i j h) = pair (f.toFun i) (f.toFun j) (f.mono i j h) :=
    mmext (by funext a; simp only [monoComp,pair]; split <;> rfl)
  rw [← allEdge F w]
  change topEdge (appN F (res (monoComp f (pair i j h)) s)) = _
  rw [e]
  exact allEdge F w s _ _ _

section
variable {B G : GpdCat} {x y z : G.Obj} {a b c d e f : G.Hom x y}
structure Rel (u : G.Hom2 a b) (v : G.Hom2 c d) : Prop where
  src : a = c
  tgt : b = d
  eq : HEq u v

lemma same (u : G.Hom2 a b) : Rel u u := ⟨rfl,rfl,HEq.rfl⟩
lemma Rel.sym {u : G.Hom2 a b} {v : G.Hom2 c d} (h : Rel u v) : Rel v u :=
  ⟨h.src.symm,h.tgt.symm,h.eq.symm⟩
lemma Rel.tr {u : G.Hom2 a b} {v : G.Hom2 c d} {w : G.Hom2 e f}
    (h : Rel u v) (k : Rel v w) : Rel u w :=
  ⟨h.src.trans k.src,h.tgt.trans k.tgt,h.eq.trans k.eq⟩
lemma Rel.out {u v : G.Hom2 a b} (h : Rel u v) : u = v := eq_of_heq h.eq
lemma vc {u : G.Hom2 b c} {v : G.Hom2 a b} {s : G.Hom2 e f} {t : G.Hom2 d e}
    (h : Rel u s) (k : Rel v t) : Rel (G.vcomp u v) (G.vcomp s t) := by
  obtain ⟨rfl,rfl,h⟩ := h
  obtain ⟨rfl,_,k⟩ := k
  cases h; cases k; exact same _
lemma hc {i j l m : G.Hom y z} {u : G.Hom2 i j} {v : G.Hom2 a b}
    {s : G.Hom2 l m} {t : G.Hom2 c d} (h : Rel u s) (k : Rel v t) :
    Rel (G.hcomp u v) (G.hcomp s t) := by
  obtain ⟨rfl,rfl,h⟩ := h
  obtain ⟨rfl,rfl,k⟩ := k
  cases h; cases k; exact same _
lemma cr (p : a = c) (q : b = d) (u : G.Hom2 a b) : Rel (castHom2 G p q u) u := by
  subst c d; exact same _
lemma dr (p : a = c) (q : b = d) (u : G.Hom2 a b) (v : G.Hom2 c d)
    (h : Eq.ndrec (motive := fun t => G.Hom2 c t)
      (Eq.ndrec (motive := fun s => G.Hom2 s b) u p) q = v) : Rel u v := by
  subst c d; cases h; exact same _
lemma hl (u : G.Hom2 a b) : Rel (G.hcomp (G.id2 (G.id y)) u) u :=
  dr (G.id_comp a) (G.id_comp b) _ _ (G.hcomp_id_left u)
lemma hr (u : G.Hom2 a b) : Rel (G.hcomp u (G.id2 (G.id x))) u :=
  dr (G.comp_id a) (G.comp_id b) _ _ (G.hcomp_id_right u)
lemma ha {w : G.Obj} {i j : G.Hom y z} {k l : G.Hom w x}
    (u : G.Hom2 i j) (v : G.Hom2 a b) (t : G.Hom2 k l) :
    Rel (G.hcomp u (G.hcomp v t)) (G.hcomp (G.hcomp u v) t) :=
  dr (G.comp_assoc _ _ _) (G.comp_assoc _ _ _) _ _ (G.hcomp_assoc u v t)
lemma cancel (u : G.Hom2 a b) {v w : G.Hom2 b c}
    (h : G.vcomp v u = G.vcomp w u) : v = w := by
  have t := congrArg (fun s => G.vcomp s (G.inv2 u)) h
  simpa only [← G.vcomp_assoc,G.inv_vcomp,G.vcomp_id] using t

structure Change (P : Pseudofunctor B G) where
  M : {i j : B.Obj} → B.Hom i j → G.Hom (P.obj i) (P.obj j)
  E : {i j : B.Obj} → (f : B.Hom i j) → G.Hom2 (P.map f) (M f)

namespace Change
variable {P : Pseudofunctor B G} (R : Change P) {i j k l : B.Obj}
def act {f g : B.Hom i j} (u : B.Hom2 f g) :=
  G.vcomp (G.vcomp (R.E g) (P.map2 u)) (G.inv2 (R.E f))
def unit (i : B.Obj) := G.vcomp (R.E (B.id i)) (P.unitIso i)
def cmp (g : B.Hom j k) (f : B.Hom i j) :=
  G.vcomp (G.vcomp (R.E (B.comp g f)) (P.compIso g f)) (G.inv2 (G.hcomp (R.E g) (R.E f)))

lemma ac {f g : B.Hom i j} (u : B.Hom2 f g) :
    G.vcomp (R.act u) (R.E f) = G.vcomp (R.E g) (P.map2 u) := by
  rw [act, ← G.vcomp_assoc, G.vcomp_inv,G.vcomp_id]
lemma cp (g : B.Hom j k) (f : B.Hom i j) :
    G.vcomp (R.cmp g f) (G.hcomp (R.E g) (R.E f)) =
      G.vcomp (R.E (B.comp g f)) (P.compIso g f) := by
  rw [cmp, ← G.vcomp_assoc,G.vcomp_inv,G.vcomp_id]
lemma er {f g : B.Hom i j} (h : f = g) : Rel (R.E f) (R.E g) := by
  subst g; exact same _

set_option maxHeartbeats 800000 in
def Q : Pseudofunctor B G where
  obj := P.obj
  map := R.M
  map2 := R.act
  map2_id := by
    intro i j f
    rw [act,P.map2_id,G.vcomp_id,G.inv_vcomp]
  map2_vcomp := by
    intro i j f g h v u
    apply cancel (R.E f)
    rw [ac,P.map2_vcomp,← G.vcomp_assoc,ac,G.vcomp_assoc (R.act v),ac,G.vcomp_assoc]
  unitIso := R.unit
  compIso := R.cmp
  compIso_nat := by
    intro i j k g g' f f' v u
    apply cancel (G.hcomp (R.E g) (R.E f))
    rw [← G.vcomp_assoc, cp, G.vcomp_assoc, ac, ← G.vcomp_assoc, P.compIso_nat,
      ← G.vcomp_assoc (R.cmp _ _), G.interchange, ac, ac, ← G.interchange,
      G.vcomp_assoc (R.cmp _ _), cp, G.vcomp_assoc]
  compIso_assoc := by
    intro i j k l h g f
    apply cancel (G.hcomp (G.hcomp (R.E h) (R.E g)) (R.E f))
    apply Rel.out
    refine (vc (cr _ _ _) (ha (R.E h) (R.E g) (R.E f)).sym).tr ?_
    rw [← G.vcomp_assoc, G.interchange, G.id_vcomp, cp,
      ← G.vcomp_assoc (R.cmp _ _), G.interchange, G.id_vcomp, cp]
    have left := G.interchange (R.E h) (G.id2 (P.map h)) (R.E (B.comp g f)) (P.compIso g f)
    have right := G.interchange (R.E (B.comp h g)) (P.compIso h g) (R.E f) (G.id2 (P.map f))
    rw [G.vcomp_id] at left right
    rw [← left, ← right, G.vcomp_assoc, cp, ← G.vcomp_assoc,
      G.vcomp_assoc (R.cmp _ _), cp, ← G.vcomp_assoc (R.E (B.comp (B.comp h g) f))]
    apply vc (R.er (B.comp_assoc h g f))
    have z := P.compIso_assoc h g f
    exact (cr _ _ _).sym.tr (by rw [z]; exact same _)
  unit_left := by
    intro i j f
    apply cancel (R.E f)
    apply Rel.out
    refine (vc (cr _ _ _) (hl (R.E f)).sym).tr ?_
    rw [← G.vcomp_assoc, G.interchange, G.id_vcomp, unit, G.vcomp_id]
    have t := G.interchange (R.E (B.id j)) (P.unitIso j) (R.E f) (G.id2 (P.map f))
    rw [G.vcomp_id] at t
    rw [← t,G.vcomp_assoc, cp, ← G.vcomp_assoc]
    apply Rel.tr _ (show Rel (G.vcomp (R.E f) (G.id2 (P.map f))) (R.E f) by
      rw [G.vcomp_id]; exact same _)
    apply vc (R.er (B.id_comp f))
    exact (cr _ _ _).sym.tr (by rw [P.unit_left]; exact same _)
  unit_right := by
    intro i j f
    apply cancel (R.E f)
    apply Rel.out
    refine (vc (cr _ _ _) (hr (R.E f)).sym).tr ?_
    rw [← G.vcomp_assoc, G.interchange, G.id_vcomp, unit, G.vcomp_id]
    have t := G.interchange (R.E f) (G.id2 (P.map f)) (R.E (B.id i)) (P.unitIso i)
    rw [G.vcomp_id] at t
    rw [← t,G.vcomp_assoc, cp, ← G.vcomp_assoc]
    apply Rel.tr _ (show Rel (G.vcomp (R.E f) (G.id2 (P.map f))) (R.E f) by
      rw [G.vcomp_id]; exact same _)
    apply vc (R.er (B.comp_id f))
    exact (cr _ _ _).sym.tr (by rw [P.unit_right]; exact same _)

def N (f : B.Hom i j) :=
  castHom2 G (G.comp_id (P.map f)).symm (G.id_comp (R.M f)).symm (R.E f)
lemma nr (f : B.Hom i j) : Rel (R.N f) (R.E f) := cr _ _ _

def iso : GpdNatIso R.Q P where
  comp1 := fun i => G.id (P.obj i)
  inv1 := fun i => G.id (P.obj i)
  left_inv := fun _ => G.id_comp _
  right_inv := fun _ => G.id_comp _
  nat2 := R.N
  nat2_mod := by
    intro i j f g u
    apply Rel.out
    refine (vc (hl (R.act u)) (R.nr f)).tr ((Rel.tr ?_ (vc (R.nr g) (hr (P.map2 u))).sym))
    rw [ac]; exact same _
  nat2_id := by
    intro i
    apply Rel.out
    refine (vc (hl (R.unit i)) (cr _ _ _)).tr (Rel.tr ?_ (vc (R.nr _) (hr (P.unitIso i))).sym)
    erw [G.vcomp_id]; exact same _
  nat2_comp := by
    intro i j k g f
    apply Rel.out
    refine (vc (hl (R.cmp g f)) (vc ((cr _ _ _).tr (hc (R.nr g) (same _)))
      ((cr _ _ _).tr (hc (same _) (R.nr f))))).tr
      (Rel.tr ?_ (vc (R.nr _) (hr (P.compIso g f))).sym)
    erw [G.interchange,G.vcomp_id,G.id_vcomp,cp]
    exact same _
end Change

def correction (P : Pseudofunctor B G) {i j : B.Obj} (f : B.Hom i j) :
    Σ g : G.Hom (P.obj i) (P.obj j), G.Hom2 (P.map f) g := by
  classical
  by_cases h : i = j
  · subst j
    by_cases q : f = B.id i
    · subst f
      exact ⟨_,G.inv2 (P.unitIso i)⟩
    exact ⟨_,G.id2 _⟩
  exact ⟨_,G.id2 _⟩

def fixP (P : Pseudofunctor B G) : Change P :=
  ⟨fun f => (correction P f).1, fun f => (correction P f).2⟩

lemma strictP (P : Pseudofunctor B G) :
    ∃ Q : Pseudofunctor B G, IsStrictlyUnital Q ∧ Nonempty (GpdNatIso Q P) := by
  refine ⟨_,?_,⟨(fixP P).iso⟩⟩
  intro i
  change ∃ h : (correction P (B.id i)).1 = G.id (P.obj i),
    castHom2 G rfl h (G.vcomp (correction P (B.id i)).2 (P.unitIso i)) = _
  have u : correction P (B.id i) = ⟨_,G.inv2 (P.unitIso i)⟩ := by
    simp [correction]
  rw [u]
  exact ⟨rfl,G.vcomp_inv _⟩
end

def one : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => true
  comp := fun g f => g && f
  id_comp := by intro x y f; cases f <;> rfl
  comp_id := by intro x y f; cases f <;> rfl
  comp_assoc := by intro w x y z h g f; cases h <;> rfl

def two : GpdCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => true
  comp := fun g f => g && f
  id_comp := @one.id_comp
  comp_id := @one.comp_id
  comp_assoc := @one.comp_assoc
  Hom2 := fun _ _ => Unit
  id2 := fun _ => ()
  vcomp := fun _ _ => ()
  inv2 := fun _ => ()
  vcomp_id := by intros; rfl
  id_vcomp := by intros; rfl
  vcomp_assoc := by intros; rfl
  vcomp_inv := by intros; rfl
  inv_vcomp := by intros; rfl
  hcomp := fun _ _ => ()
  hcomp_id := by intros; rfl
  interchange := by intros; rfl
  hcomp_id_left := by intros; exact Subsingleton.elim _ _
  hcomp_id_right := by intros; exact Subsingleton.elim _ _
  hcomp_assoc := by intros; exact Subsingleton.elim _ _

def bad : Pseudofunctor two two where
  obj := id
  map := fun _ => false
  map2 := fun _ => ()
  map2_id := by intros; rfl
  map2_vcomp := by intros; rfl
  unitIso := fun _ => ()
  compIso := fun _ _ => ()
  compIso_nat := by intros; rfl
  compIso_assoc := by intros; rfl
  unit_left := by intros; rfl
  unit_right := by intros; rfl

lemma badN : ¬ IsStrictlyUnital bad := by
  intro h
  obtain ⟨e,_⟩ := h ()
  exact Bool.false_ne_true e

def line (n : ℕ) : NerveSimplex one n where
  vtx := fun _ => ()
  edge := fun i j _ => decide (i = j)
  edge_id := by intro i; simp [one]
  edge_comp := by
    intro i j k u v
    by_cases h : i = k
    · have : i = j := by omega
      subst k j; simp [one]
    by_cases g : j = k
    · subst k; simp [one,h]
    simp [one,h,g]

def endo : NMap one one where
  map := fun n _ => line n
  natural := by
    intro m n f x
    have inj : Function.Injective f.toMono.toFun :=
      (show StrictMono f.toMono.toFun from fun _ _ => f.strictMono _ _).injective
    apply nexts
    intro i j h
    change ar (C := one) (a := ()) (b := ()) (decide (i = j)) =
      ar (C := one) (a := ()) (b := ()) (decide (f.toMono.toFun i = f.toMono.toFun j))
    simp only [inj.eq_iff]

lemma noIso : ¬ IsWeaklyUnitalNerveMap one one endo := by
  intro h
  obtain ⟨g,e,_⟩ := h (line 0)
  change Bool at g
  change (g && false) = true at e
  cases g <;> contradiction

lemma noExt : ¬ ∃ G : SimpMap (nerve one) (nerve one), forgetDegMap G = endo := by
  rintro ⟨G,h⟩
  have p (n) (x : NerveSimplex one n) : G.map n x = line n :=
    congrArg (fun F : NMap one one => F.map n x) h
  have z := G.natural codegen0 (line 0)
  erw [p,p] at z
  have q := congrArg (fun t : NerveSimplex one 1 => t.edge 0 1 (by decide)) z
  exact Bool.false_ne_true q

end
end Aux479
open Aux479

theorem OMA.solution : type_of% @OMA.S_mo_479716.main := by
  refine ⟨fun A => ⟨_,_,adj A⟩, ?_, horns, ?_, fun _ _ _ _ P => strictP P,
    ⟨two,two,bad,badN,strictP bad⟩, ⟨one,endo,noIso,noExt⟩⟩
  · intro X
    let A := forgetDeg X
    let idA : SemiSimpMap A A := ⟨fun _ x => x,fun _ _ => rfl⟩
    obtain ⟨t,u,ht,_,hu⟩ := adj A X
    let c := u idA
    have e : semiSimpComp (forgetDegMap c) (eta A) = idA :=
      (ht c).symm.trans (hu idA)
    have r (n) (x : A.obj n) : c.map n ((eta A).map n x) = x :=
      congrArg (fun f => f.map n x) e
    refine ⟨_,_,c,adj A,r,fun _ => faithful,?_⟩
    intro Y g
    have q (f : SimpMap X Y) :
        semiSimpComp (forgetDegMap (simpComp f c)) (eta A) = forgetDegMap f :=
      uext fun n x => congrArg (f.map n) (r n x)
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨_,q f,f,rfl⟩
    rintro ⟨h,hg,f,rfl⟩
    exact ⟨f,(q f).symm.trans hg⟩
  intro C D F w
  exact ⟨⟨F.map,fun f s => naturalN F w f s⟩,rfl,fun G h => faithful _ _ h⟩
