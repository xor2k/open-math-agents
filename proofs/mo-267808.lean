import OMAStatements.S_mo_267808
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets

open OMA.S_mo_267808
namespace Build
noncomputable section
universe u v w


variable {O : Type v} {C : Cat.{v,u} O} {I : DirPoset.{u}} {D : DirDiag C I}

lemma extC {c : DirCocone C D} (h : IsDirColim C c) {Y : O}
    {f g : C.Hom c.pt Y} (e : ∀ i, C.comp f (c.ι i) = C.comp g (c.ι i)) : f = g := by
  obtain ⟨_,_,hu⟩ := h ⟨Y, fun i => C.comp g (c.ι i), fun p => by
    rw [C.comp_assoc, c.comm p]⟩
  exact (hu f e).trans (hu g fun _ => rfl).symm

lemma transfer {c d : DirCocone C D} (hc : IsDirColim C c) (hd : IsDirColim C d)
    {P : Type w} {E : Cat.{w,u} P} (F : Functor C E)
    (h : IsDirColim E (mapDirCocone F c)) : IsDirColim E (mapDirCocone F d) := by
  obtain ⟨f,hf,_⟩ := hd c
  obtain ⟨g,hg,_⟩ := hc d
  have eq : C.comp g f = C.id d.pt := extC hd fun i => by
    rw [C.comp_assoc, hf, hg, C.id_comp]
  intro b
  obtain ⟨a,ha,hu⟩ := h b
  change E.Hom (F.obj c.pt) b.pt at a
  dsimp only [mapDirCocone, mapDirDiag] at ha hu ⊢
  refine ⟨E.comp a (F.map f), fun i => ?_, fun l hl => ?_⟩
  · rw [E.comp_assoc, ← F.map_comp, hf, ha]
  · have t : E.comp l (F.map g) = a := hu _ fun i => by
      rw [E.comp_assoc, ← F.map_comp, hg, hl]
    rw [← t, E.comp_assoc, ← F.map_comp, eq, F.map_id, E.comp_id]

variable (X : DirDiag SetCat.{u} I)

def rel (a b : Σ i, X.obj i) : Prop :=
  ∃ k, ∃ (p : I.le a.1 k) (q : I.le b.1 k), X.map p a.2 = X.map q b.2

lemma step {i j k} (p : I.le i j) (q : I.le j k) (x : X.obj i) :
    X.map q (X.map p x) = X.map (I.trans p q) x :=
  congrFun (X.map_trans p q).symm x

def sr : Setoid (Σ i, X.obj i) where
  r := rel X
  iseqv := by
    constructor
    · exact fun a => ⟨_, I.refl a.1, I.refl a.1, rfl⟩
    · rintro a b ⟨k,p,q,e⟩
      exact ⟨k,q,p,e.symm⟩
    · rintro a b c ⟨k,p,q,e⟩ ⟨l,r,s,d⟩
      obtain ⟨m,t,z⟩ := I.directed k l
      refine ⟨m,I.trans p t,I.trans s z,?_⟩
      rw [← step X p t, e, step, ← step X s z, ← d, step]

def sc : DirCocone SetCat X where
  pt := Quotient (sr X)
  ι := fun i x => Quotient.mk (sr X) ⟨i,x⟩
  comm := by
    intro i j p
    funext x
    apply Quotient.sound
    exact ⟨j,I.refl j,p,congrFun (X.map_refl j) _⟩

lemma commS (c : DirCocone SetCat X) {i j} (p : I.le i j) (x : X.obj i) :
    c.ι j (X.map p x) = c.ι i x := congrFun (c.comm p) x

lemma scl : IsDirColim SetCat (sc X) := by
  intro b
  refine ⟨Quotient.lift (fun a : Σ i, X.obj i => b.ι a.1 a.2) ?_, fun _ => rfl, ?_⟩
  · rintro a d ⟨k,p,q,e⟩
    rw [← commS X b p, e, commS]
  · intro l hl
    funext x
    exact Quotient.inductionOn x fun a => congrFun (hl a.1) a.2

lemma bound {A : Type w} [Finite A] (f : A → I.Idx) :
    ∃ k, ∀ a, I.le (f a) k := by
  classical
  let _ := Fintype.ofFinite A
  suffices ∀ s : Finset A, ∃ k, ∀ a ∈ s, I.le (f a) k by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨I.nonempty.some, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨k,h⟩ := ih
    obtain ⟨m,p,q⟩ := I.directed (f a) k
    exact ⟨m, fun b hb => (Finset.mem_insert.mp hb).elim
      (fun e => e.symm ▸ p) (fun e => I.trans (h b e) q)⟩

variable {X} {c : DirCocone SetCat X}

lemma liftS (h : IsDirColim SetCat c) {A : Type w} [Finite A] (f : A → c.pt) :
    ∃ i, ∃ (g : A → X.obj i), (fun a => c.ι i (g a)) = f := by
  obtain ⟨l,hl,_⟩ := h (sc X)
  obtain ⟨r,hr,_⟩ := scl X c
  have e : SetCat.comp r l = SetCat.id c.pt := extC h fun i => by
    rw [SetCat.comp_assoc, hl, hr, SetCat.id_comp]
  have t (a : A) : ∃ i x, c.ι i x = f a := by
    obtain ⟨⟨i,x⟩,hx⟩ := Quotient.exists_rep (l (f a) : Quotient (sr X))
    exact ⟨i,x,(congrFun (hr i) x).symm.trans
      ((congrArg r hx).trans (congrFun e (f a)))⟩
  choose i g hg using t
  obtain ⟨k,p⟩ := bound (I := I) i
  exact ⟨k,fun a => X.map (p a) (g a),funext fun a => (commS X c (p a) _).trans (hg a)⟩

lemma equalS (h : IsDirColim SetCat c) {A : Type w} [Finite A] {i j}
    (f : A → X.obj i) (g : A → X.obj j)
    (e : (fun a => c.ι i (f a)) = fun a => c.ι j (g a)) :
    ∃ k, ∃ (p : I.le i k) (q : I.le j k), (fun a => X.map p (f a)) = fun a => X.map q (g a) := by
  obtain ⟨l,hl,_⟩ := h (sc X)
  have t (a : A) : rel X ⟨i,f a⟩ ⟨j,g a⟩ :=
    Quotient.exact (s := sr X) ((congrFun (hl i) (f a)).symm.trans
      ((congrArg l (congrFun e a)).trans (congrFun (hl j) (g a))))
  unfold rel at t
  choose k p q d using t
  obtain ⟨m,z⟩ := bound (I := I) k
  obtain ⟨n,b,r⟩ := I.directed i j
  obtain ⟨o,s,u⟩ := I.directed n m
  refine ⟨o,I.trans b s,I.trans r s,funext fun a => ?_⟩
  exact (step X (p a) (I.trans (z a) u) _).symm.trans
    ((congrArg (X.map (I.trans (z a) u)) (d a)).trans (step X (q a) _ _))

lemma ue {A : Type v} (x y : ULift.{u} A) (e : x.down = y.down) : x = y := congrArg ULift.up e

lemma absolute (d : DirCocone C D) (j : I.Idx) (s : C.Hom d.pt (D.obj j))
    (hs : C.comp (d.ι j) s = C.id d.pt)
    (ht : ∀ i, ∃ k, ∃ (p : I.le j k) (q : I.le i k),
      C.comp (D.map p) (C.comp s (d.ι i)) = D.map q)
    {P : Type w} {E : Cat.{w,u} P} (F : Functor C E) :
    IsDirColim E (mapDirCocone F d) := by
  intro b
  let z : ∀ i, E.Hom (F.obj (D.obj i)) b.pt := b.ι
  have hb {i k} (p : I.le i k) : E.comp (z k) (F.map (D.map p)) = z i := b.comm p
  dsimp only [mapDirCocone]
  refine ⟨E.comp (z j) (F.map s), fun i => ?_, fun l hl => ?_⟩
  · obtain ⟨k,p,q,e⟩ := ht i
    change E.comp (E.comp (z j) (F.map s)) (F.map (d.ι i)) = z i
    rw [E.comp_assoc, ← F.map_comp, ← hb p, E.comp_assoc, ← F.map_comp, e, hb]
  · change ∀ i, E.comp l (F.map (d.ι i)) = z i at hl
    rw [← hl j, E.comp_assoc, ← F.map_comp, hs, F.map_id, E.comp_id]

abbrev U (n : ℕ) := ULift.{u} (Fin n)

lemma present (A : Type u) [Finite A] : ∃ n, Nonempty (U.{u} n ≃ A) := by
  let _ := Fintype.ofFinite A
  exact ⟨_,⟨Equiv.ulift.trans (Fintype.equivFin A).symm⟩⟩

set_option maxHeartbeats 1000000 in
lemma finiteCol {n : ℕ} (T : DirDiag (FinSetLe.{u} n) I) :
    ∃ d : DirCocone (FinSetLe n) T, IsDirColim _ d ∧
      ∀ (P : Type w) (E : Cat.{w,u} P) (F : Functor (FinSetLe n) E),
        IsDirColim E (mapDirCocone F d) := by
  let Y := mapDirDiag (finSetLeToSet n) T
  let b := sc Y
  have h := scl Y
  have lim {m : ℕ} (f : Fin m → b.pt) (hf : Function.Injective f) : m ≤ n := by
    obtain ⟨i,g,hg⟩ := liftS h f
    have inj : Function.Injective g := fun x y e => hf (by rw [← hg]; exact congrArg (b.ι i) e)
    have le := Fintype.card_le_of_injective (fun a => (g a).down)
      (fun x y e => inj (ue _ _ e))
    simp only [Fintype.card_fin] at le
    exact le.trans (T.obj i).down.property
  have : Finite b.pt := by
    by_contra hn
    let _ : Infinite b.pt := ⟨hn⟩
    exact Nat.not_succ_le_self n (lim (fun x => Infinite.natEmbedding b.pt x.val)
      (fun _ _ e => Fin.ext ((Infinite.natEmbedding b.pt).injective e)))
  obtain ⟨m,⟨e⟩⟩ := present b.pt
  let a : FinObj.{u} n := ⟨⟨m,lim (fun x => e ⟨x⟩)
    (fun _ _ t => congrArg ULift.down (e.injective t))⟩⟩
  let d : DirCocone (FinSetLe n) T := {
    pt := a
    ι := fun i => ⟨fun x => (e.symm (b.ι i ⟨x⟩)).down⟩
    comm := by
      intro i j p
      apply ue
      funext x
      exact congrArg (fun z => (e.symm z).down) (commS Y b p ⟨x⟩) }
  obtain ⟨j,g,hg⟩ := liftS h e
  let s : (FinSetLe n).Hom d.pt (T.obj j) := ⟨fun x => (g ⟨x⟩).down⟩
  have hs : (FinSetLe n).comp (d.ι j) s = (FinSetLe n).id d.pt := by
    apply ue
    funext x
    exact congrArg ULift.down ((congrArg e.symm (congrFun hg ⟨x⟩)).trans
      (e.symm_apply_apply _))
  have ht : ∀ i, ∃ k, ∃ (p : I.le j k) (q : I.le i k),
      (FinSetLe n).comp (T.map p) ((FinSetLe n).comp s (d.ι i)) = T.map q := by
    intro i
    obtain ⟨k,p,q,t⟩ := equalS h (i := j) (j := i)
      (fun x : U (T.obj i).down.val => g (e.symm (b.ι i x))) (fun x => x)
      (funext fun x => (congrFun hg _).trans (e.apply_symm_apply _))
    exact ⟨k,p,q,ue _ _ (funext fun x => congrArg ULift.down (congrFun t ⟨x⟩))⟩
  let L : Functor (FinSetLe.{u} n) (FinSetLe n) :=
    ⟨id,fun f => f,fun _ => rfl,fun _ _ => rfl⟩
  exact ⟨d,absolute d j s hs ht L,fun _ _ F => absolute d j s hs ht F⟩

lemma fp {n : ℕ} (F : Functor (FinSetLe.{u} n) C) : PreservesDirColims F := by
  intro J T d hd
  obtain ⟨_,hc,h⟩ := finiteCol.{u,v} T
  exact transfer hc hd F (h _ _ F)

variable {P : Type (u+1)} {E : Cat.{u+1,u} P}

structure Base (E : Cat.{u+1,u} P) where
  ob : ℕ → P
  act : ∀ {i j}, (U.{u} i → U.{u} j) → E.Hom (ob i) (ob j)
  one : ∀ i, act (fun x : U i => x) = E.id (ob i)
  mul : ∀ {i j k} (g : U j → U k) (f : U i → U j),
    act (fun x => g (f x)) = E.comp (act g) (act f)

variable (B : Base E) {A : Type u} {Y : P}

abbrev Legs (A : Type u) (Y : P) := ∀ n, (U.{u} n → A) → E.Hom (B.ob n) Y

def Good (l : Legs B A Y) := ∀ {i j} (f : U j → A) (g : U i → U j),
  E.comp (l j f) (B.act g) = l i (fun x => f (g x))

structure Rep (A : Type u) where
  pt : P
  leg : Legs B A pt
  good : Good B leg
  univ : ∀ {Z} (l : Legs B A Z), Good B l →
    ∃ t : E.Hom pt Z, ∀ n f, E.comp t (leg n f) = l n f
  uniq : ∀ {Z} (t s : E.Hom pt Z),
    (∀ n f, E.comp t (leg n f) = E.comp s (leg n f)) → t = s

variable {B} {A' A'' : Type u}

def send (R : Rep B A) (S : Rep B A') (f : A → A') : E.Hom R.pt S.pt :=
  (R.univ (fun n g => S.leg n fun x => f (g x))
    (fun g h => S.good (fun x => f (g x)) h)).choose

lemma sends (R : Rep B A) (S : Rep B A') (f : A → A') (n) (g : U n → A) :
    E.comp (send R S f) (R.leg n g) = S.leg n (fun x => f (g x)) :=
  (R.univ (fun n g => S.leg n fun x => f (g x))
    (fun g h => S.good (fun x => f (g x)) h)).choose_spec n g

lemma sid (R : Rep B A) : send R R id = E.id R.pt :=
  R.uniq _ _ fun n g => by rw [sends,E.id_comp]; rfl

lemma smul (R : Rep B A) (S : Rep B A') (T : Rep B A'') (g : A' → A'') (f : A → A') :
    send R T (fun x => g (f x)) = E.comp (send S T g) (send R S f) :=
  R.uniq _ _ fun n h => by rw [sends,E.comp_assoc,sends,sends]

def extend (R : ∀ A : Type u, Rep B A) : Functor SetCat E where
  obj := fun A => (R A).pt
  map := fun f => send _ _ f
  map_id := fun A => sid (R A)
  map_comp := fun g f => smul _ _ _ g f

lemma descend (h : IsDirColim SetCat c) (l : ∀ i, Legs B (X.obj i) Y)
    (hl : ∀ i, Good B (l i))
    (hc : ∀ {i j} (p : I.le i j) n f, l j n (fun x => X.map p (f x)) = l i n f) :
    ∃ r : Legs B c.pt Y, Good B r ∧ ∀ i n f, r n (fun x => c.ι i (f x)) = l i n f := by
  have t (n) (f : U.{u} n → c.pt) := liftS h f
  choose i g hg using t
  let r : Legs B c.pt Y := fun n f => l (i n f) n (g n f)
  have e (j) (n) (f : U n → X.obj j) : r n (fun x => c.ι j (f x)) = l j n f := by
    let a := fun x => c.ι j (f x)
    obtain ⟨k,p,q,d⟩ := equalS h (g n a) f (hg n a)
    exact (hc p n (g n a)).symm.trans ((congrArg (l k n) d).trans (hc q n f))
  refine ⟨r,?_,e⟩
  intro m n f b
  obtain ⟨j,a,rfl⟩ := liftS h f
  exact (congrArg (fun z => E.comp z (B.act b)) (e j n a)).trans
    (((hl j) a b).trans (e j m (fun x => a (b x))).symm)


def rd (R : ∀ i, Rep B (X.obj i)) : DirDiag E I where
  obj := fun i => (R i).pt
  map := fun p => send _ _ (X.map p)
  map_refl := fun i => by rw [X.map_refl]; exact sid _
  map_trans := fun p q => by rw [X.map_trans p q]; exact smul _ _ _ (X.map q) (X.map p)

lemma build (h : IsDirColim SetCat c) (R : ∀ i, Rep B (X.obj i))
    (hE : HasDirColims E) : Nonempty (Rep B c.pt) := by
  obtain ⟨b,hb⟩ := hE I (rd (X := X) R)
  let m : ∀ i, E.Hom (R i).pt b.pt := b.ι
  have mc {i j} (p : I.le i j) : E.comp (m j) (send (R i) (R j) (X.map p)) = m i := b.comm p
  let l : ∀ i, Legs B (X.obj i) b.pt := fun i n f => E.comp (m i) ((R i).leg n f)
  have hl (i) : Good B (l i) := fun f g => by
    unfold l
    rw [E.comp_assoc,(R i).good]
  have hc : ∀ {i j} (p : I.le i j) n f, l j n (fun x => X.map p (f x)) = l i n f := by
    intro i j p n f
    unfold l
    rw [← sends (R i) (R j) (X.map p), ← E.comp_assoc, mc]
  obtain ⟨r,hr,he⟩ := descend h l hl hc
  refine ⟨⟨b.pt,r,hr,?_,?_⟩⟩
  · intro Z a ha
    have t (i) := (R i).univ (fun n f => a n fun x => c.ι i (f x))
      (fun f g => ha (fun x => c.ι i (f x)) g)
    choose u hu using t
    have w {i j} (p : I.le i j) : E.comp (u j) (send (R i) (R j) (X.map p)) = u i := by
      apply (R i).uniq
      intro n f
      rw [E.comp_assoc,sends,hu,hu]
      simp only [commS X c p]
    obtain ⟨v,hv,_⟩ := hb ⟨Z,u,w⟩
    change E.Hom b.pt Z at v
    change ∀ i, E.comp v (m i) = u i at hv
    refine ⟨v,fun n f => ?_⟩
    obtain ⟨i,g,rfl⟩ := liftS h f
    rw [he]
    unfold l
    rw [← E.comp_assoc,hv,hu]
  · intro Z t s e
    apply extC hb
    intro i
    apply (R i).uniq
    intro n f
    change E.comp (E.comp t (m i)) _ = E.comp (E.comp s (m i)) _
    rw [E.comp_assoc,E.comp_assoc]
    exact (congrArg (E.comp t) (he i n f).symm).trans
      ((e _ _).trans (congrArg (E.comp s) (he i n f)))

lemma preserves (R : ∀ A : Type u, Rep B A) : PreservesDirColims (extend R) := by
  intro J T d hd b
  let m : ∀ i, E.Hom (R (T.obj i)).pt b.pt := b.ι
  have mc {i j} (p : J.le i j) :
      E.comp (m j) (send (R (T.obj i)) (R (T.obj j)) (T.map p)) = m i := b.comm p
  let l : ∀ i, Legs B (T.obj i) b.pt := fun i n f => E.comp (m i) ((R _).leg n f)
  have hl (i) : Good B (l i) := fun f g => by
    unfold l
    rw [E.comp_assoc,(R _).good]
  have hc : ∀ {i j} (p : J.le i j) n f, l j n (fun x => T.map p (f x)) = l i n f := by
    intro i j p n f
    unfold l
    rw [← sends (R (T.obj i)) (R (T.obj j)) (T.map p), ← E.comp_assoc, mc]
  obtain ⟨r,hr,he⟩ := descend hd l hl hc
  obtain ⟨t,ht⟩ := (R _).univ r hr
  let a := fun i => send (R (T.obj i)) (R d.pt) (d.ι i)
  change ∃ v : E.Hom (R d.pt).pt b.pt, (∀ i, E.comp v (a i) = m i) ∧
    ∀ s, (∀ i, E.comp s (a i) = m i) → s = v
  refine ⟨t,fun i => (R _).uniq _ _ fun n f => ?_,fun s hs => (R _).uniq _ _ fun n f => ?_⟩
  · unfold a
    rw [E.comp_assoc,sends,ht,he]
  · obtain ⟨i,g,rfl⟩ := liftS hd f
    unfold a at hs
    rw [ht,he,← sends (R (T.obj i)) (R d.pt) (d.ι i), ← E.comp_assoc,hs]

abbrev simple (B : Base E) (i : ℕ) : Rep B (U i) where
  pt := B.ob i
  leg := fun _ f => B.act f
  good := fun f g => (B.mul f g).symm
  univ := fun l h => ⟨l i id,fun _ f => h id f⟩
  uniq := fun t s h => by
    have d := h i (fun x => x)
    rwa [B.one,E.comp_id,E.comp_id] at d

def sets (A : Type u) : DirPoset.{u} where
  Idx := Finset A
  le := fun i j => i ⊆ j
  nonempty := ⟨∅⟩
  refl := fun _ => Finset.Subset.refl _
  trans := fun h k => Finset.Subset.trans h k
  directed := by
    classical
    exact fun i j => ⟨i ∪ j,Finset.subset_union_left,Finset.subset_union_right⟩

lemma density (A : Type u) :
    ∃ (T : DirDiag SetCat (sets A)) (d : DirCocone SetCat T),
      IsDirColim SetCat d ∧ d.pt = A ∧ ∀ i, ∃ n, T.obj i = U.{u} n := by
  classical
  choose n e using fun s : Finset A => present (↥s)
  let a := fun s => (e s).some
  let f (s : Finset A) (x : U (n s)) : A := (a s x).val
  have inj (s) : Function.Injective (f s) :=
    fun _ _ h => (a s).injective (Subtype.ext h)
  let m {s t : Finset A} (p : s ⊆ t) (x : U (n s)) :=
    (a t).symm ⟨f s x,p (a s x).property⟩
  have me {s t} (p : s ⊆ t) (x) : f t (m p x) = f s x :=
    congrArg Subtype.val ((a t).apply_symm_apply _)
  let T : DirDiag SetCat (sets A) := {
    obj := fun s => U (n s)
    map := fun p => m p
    map_refl := fun s => funext fun x => inj s (me _ x)
    map_trans := fun p q => funext fun x => inj _ ((me _ x).trans
      ((me q (m p x)).trans (me p x)).symm) }
  let d : DirCocone SetCat T := ⟨A,f,fun p => funext (me p)⟩
  refine ⟨T,d,?_,rfl,fun s => ⟨n s,rfl⟩⟩
  intro b
  let g (x : A) := (a {x}).symm ⟨x,by simp⟩
  have ge (x) : f {x} (g x) = x := congrArg Subtype.val ((a {x}).apply_symm_apply _)
  refine ⟨fun x : A => b.ι ({x} : Finset A) (g x), fun s => funext fun y => ?_,fun l hl => funext fun x => ?_⟩
  · have p : ({f s y} : Finset A) ⊆ s := Finset.singleton_subset_iff.mpr (a s y).property
    have eq := inj s ((me p (g (f s y))).trans (ge _))
    exact (commS T b (i := ({f s y} : Finset A)) (j := s) p (g (f s y))).symm.trans (congrArg (b.ι s) eq)
  · exact (congrArg l (ge x).symm).trans (congrFun (hl ({x} : Finset A)) (g x))

lemma allRep (B : Base E) (hE : HasDirColims E) (A : Type u) : Nonempty (Rep B A) := by
  obtain ⟨T,d,h,e,t⟩ := density A
  have r (i) : Nonempty (Rep B (T.obj i)) := by
    obtain ⟨n,en⟩ := t i
    rw [en]
    exact ⟨simple B n⟩
  rw [← e]
  exact build h (fun i => (r i).some) hE

variable {G H : Functor SetCat.{u} E}
structure Match (G : Functor SetCat.{u} E) (B : Base E) where
  a : ∀ i, Iso E (G.obj (U i)) (B.ob i)
  nat : ∀ {i j} (f : U i → U j), E.comp (a j).hom (G.map f) = E.comp (B.act f) (a i).hom

lemma cancel {X Y Z : P} (a : Iso E X Y) {f g : E.Hom Y Z}
    (h : E.comp f a.hom = E.comp g a.hom) : f = g := by
  have t := congrArg (fun z => E.comp z a.inv) h
  simpa only [E.comp_assoc,a.hom_inv,E.comp_id] using t

lemma cm (G : Functor SetCat.{u} E) {X Y Z : Type u} (g : Y → Z) (f : X → Y) :
    G.map (fun x => g (f x)) = E.comp (G.map g) (G.map f) := G.map_comp g f

lemma joint (p : PreservesDirColims G) (A : Type u) {Z : P} (t s : E.Hom (G.obj A) Z)
    (h : ∀ n (f : U n → A), E.comp t (G.map f) = E.comp s (G.map f)) : t = s := by
  obtain ⟨T,d,hd,e,r⟩ := density A
  suffices ∀ (V : Type u) (f : V → A), (∃ n, V = U.{u} n) →
      E.comp t (G.map f) = E.comp s (G.map f) by
    have q : ∀ (W : Type u) (l k : E.Hom (G.obj W) Z),
        (∀ V (f : V → W), (∃ n, V = U.{u} n) →
          E.comp l (G.map f) = E.comp k (G.map f)) → d.pt = W → l = k := by
      intro W l k hl ew
      subst W
      exact extC (p _ _ _ hd) fun i => hl _ (d.ι i) (r i)
    exact q A t s this e
  rintro V f ⟨n,rfl⟩
  exact h n f

lemma factor (a : Match G B) (p : PreservesDirColims G) (A : Type u)
    {Z : P} (l : Legs B A Z) (hl : Good B l) :
    ∃ t : E.Hom (G.obj A) Z, ∀ n (f : U n → A),
      E.comp t (G.map f) = E.comp (l n f) (a.a n).hom := by
  obtain ⟨T,d,hd,e,r⟩ := density A
  suffices ∀ (W : Type u) (l : Legs B W Z), Good B l → d.pt = W →
      ∃ t : E.Hom (G.obj W) Z, ∀ n (f : U n → W),
        E.comp t (G.map f) = E.comp (l n f) (a.a n).hom from this A l hl e
  intro W b hb ew
  subst W
  have stage (V : Type u) (f : V → d.pt) (hv : ∃ n, V = U.{u} n) :
      ∃ k : E.Hom (G.obj V) Z, ∀ n (g : U n → V),
        E.comp k (G.map g) = E.comp (b n (fun x => f (g x))) (a.a n).hom := by
    obtain ⟨m,rfl⟩ := hv
    refine ⟨E.comp (b m f) (a.a m).hom,fun n g => ?_⟩
    rw [E.comp_assoc,a.nat,← E.comp_assoc,hb]
  choose k hk using fun i => stage _ (d.ι i) (r i)
  have w {i j} (q : (sets A).le i j) : E.comp (k j) (G.map (T.map q)) = k i := by
    apply joint p
    intro n f
    rw [E.comp_assoc,← cm,hk,hk]
    simp only [commS T d q]
  obtain ⟨v,hv,_⟩ := p _ _ _ hd ⟨Z,k,w⟩
  change E.Hom (G.obj d.pt) Z at v
  change ∀ i, E.comp v (G.map (d.ι i)) = k i at hv
  refine ⟨v,fun n f => ?_⟩
  obtain ⟨i,g,rfl⟩ := liftS hd f
  rw [cm,← E.comp_assoc,hv,hk]

lemma via (a : Match G B) (b : Match H B) (p : PreservesDirColims G) (A : Type u) :
    ∃ t : E.Hom (G.obj A) (H.obj A), ∀ n (f : U n → A),
      E.comp t (G.map f) = E.comp (E.comp (H.map f) (b.a n).inv) (a.a n).hom := by
  let l : Legs B A (H.obj A) := fun n f => E.comp (H.map f) (b.a n).inv
  have hl : Good B l := by
    intro i j f g
    apply cancel (b.a i)
    unfold l
    rw [E.comp_assoc,← b.nat,E.comp_assoc,← E.comp_assoc (b.a j).inv,
      (b.a j).inv_hom,E.id_comp,E.comp_assoc,(b.a i).inv_hom,E.comp_id,cm H f g]
  exact factor a p A l hl

lemma uniqueG (a : Match G B) (b : Match H B) (p : PreservesDirColims G)
    (q : PreservesDirColims H) : Nonempty (NatIso G H) := by
  choose t ht using via a b p
  choose s hs using via b a q
  refine ⟨⟨fun A => ⟨t A,s A,?_,?_⟩,?_⟩⟩
  · apply joint q
    intro n f
    rw [E.comp_assoc,hs,← E.comp_assoc,← E.comp_assoc,ht,E.comp_assoc _ (a.a n).hom,
      (a.a n).hom_inv,E.comp_id,E.comp_assoc,(b.a n).inv_hom,E.comp_id,E.id_comp]
  · apply joint p
    intro n f
    rw [E.comp_assoc,ht,← E.comp_assoc,← E.comp_assoc,hs,E.comp_assoc _ (b.a n).hom,
      (b.a n).hom_inv,E.comp_id,E.comp_assoc,(a.a n).inv_hom,E.comp_id,E.id_comp]
  · intro A D f
    apply joint p
    intro n g
    dsimp only
    rw [E.comp_assoc,← cm G f g,ht,cm H f g,E.comp_assoc _ (t A),ht,
      ← E.comp_assoc,← E.comp_assoc]

def standard (R : ∀ A : Type u, Rep B A) : Match (extend R) B where
  a := fun i =>
    let S := simple B i
    let T := R (U i)
    ⟨send T S id,send S T id,
      (smul S T S id id).symm.trans (sid S),(smul T S T id id).symm.trans (sid T)⟩
  nat := by
    intro i j f
    change E.comp (send (R _) (simple B j) id) (send (R _) (R _) f) =
      E.comp (B.act f) (send (R _) (simple B i) id)
    apply (R _).uniq
    intro n g
    rw [E.comp_assoc,sends,sends,E.comp_assoc,sends]
    exact B.mul f g

lemma compH {A D K A' D' K' : O} (x : A = A') (y : D = D') (z : K = K')
    {f : C.Hom A D} {g : C.Hom D K} {f' : C.Hom A' D'} {g' : C.Hom D' K'}
    (hg : HEq g g') (hf : HEq f f') : HEq (C.comp g f) (C.comp g' f') := by
  subst A' D' K'
  rw [eq_of_heq hg,eq_of_heq hf]

lemma mapH {Q : Type w} {L : Cat.{w,u} Q} {J K : Functor C L} (h : J = K)
    {A D} (f : C.Hom A D) : HEq (J.map f) (K.map f) := by subst K; rfl

lemma moved {A D A' D' : O} (x : A = A') (y : D = D') (f : C.Hom A D) :
    ∃ g : C.Hom A' D', HEq g f := by subst A' D'; exact ⟨f,HEq.rfl⟩

abbrev topF (i : ℕ) : FinObj.{u} i := ⟨⟨i,le_rfl⟩⟩

variable (F : ∀ n : ℕ, Functor (FinSetLe.{u} n) E)
    (hF : ∀ n m (h : n ≤ m), functorComp (F m) (finSetLeIncl h) = F n)

abbrev objF (i : ℕ) := (F i).obj (topF i)

include hF in
lemma oe {n} (x : FinObj.{u} n) : (F n).obj x = objF F x.down.val :=
  congrFun (congrArg Functor.obj (hF _ n x.down.property)) (topF _)

abbrev raw {n} (x y : FinObj.{u} n) (f : U.{u} x.down.val → U.{u} y.down.val) :=
  (F n).map (X := x) (Y := y) ⟨fun z => (f ⟨z⟩).down⟩

include hF in
lemma glue {i j} (f : U.{u} i → U.{u} j) :
    ∃ g : E.Hom (objF F i) (objF F j), ∀ n (p : i ≤ n) (q : j ≤ n),
      HEq g (raw F ⟨⟨i,p⟩⟩ ⟨⟨j,q⟩⟩ f) := by
  have t {n m} (p : i ≤ n) (q : j ≤ n) (h : n ≤ m) :
      HEq (raw F ⟨⟨i,p.trans h⟩⟩ ⟨⟨j,q.trans h⟩⟩ f) (raw F ⟨⟨i,p⟩⟩ ⟨⟨j,q⟩⟩ f) :=
    mapH (hF n m h) (A := ⟨⟨i,p⟩⟩) (D := ⟨⟨j,q⟩⟩) ⟨fun z => (f ⟨z⟩).down⟩
  let x : FinObj.{u} (max i j) := ⟨⟨i,le_max_left _ _⟩⟩
  let y : FinObj.{u} (max i j) := ⟨⟨j,le_max_right _ _⟩⟩
  obtain ⟨g,hg⟩ := moved (oe F hF x) (oe F hF y) (raw F x y f)
  exact ⟨g,fun n p q => hg.trans (t x.down.property y.down.property (max_le p q)).symm⟩

def base (hF : ∀ n m (h : n ≤ m), functorComp (F m) (finSetLeIncl h) = F n) :
    Base E where
  ob := objF F
  act := fun f => (glue F hF f).choose
  one := fun i => eq_of_heq (((glue F hF (fun x : U i => x)).choose_spec i le_rfl le_rfl).trans
    (heq_of_eq ((F i).map_id (topF i))))
  mul := by
    intro i j k g f
    let n := max (max i j) k
    have p : i ≤ n := by unfold n; omega
    have q : j ≤ n := by unfold n; omega
    have r : k ≤ n := by unfold n; omega
    let x : FinObj.{u} n := ⟨⟨i,p⟩⟩
    let y : FinObj.{u} n := ⟨⟨j,q⟩⟩
    let z : FinObj.{u} n := ⟨⟨k,r⟩⟩
    have t : raw F x z (fun a => g (f a)) = E.comp (raw F y z g) (raw F x y f) :=
      (F n).map_comp (X := x) (Y := y) (Z := z) ⟨fun a => (g ⟨a⟩).down⟩ ⟨fun a => (f ⟨a⟩).down⟩
    exact eq_of_heq (((glue F hF (fun a => g (f a))).choose_spec n p r).trans
      ((heq_of_eq t).trans (compH (oe F hF x) (oe F hF y) (oe F hF z)
        ((glue F hF g).choose_spec n q r).symm ((glue F hF f).choose_spec n p q).symm)))

def adjust {X Y Z : O} (h : Z = Y) (a : Iso C X Y) : Iso C X Z := h.symm ▸ a

lemma adjH {X Y Z : O} (h : Z = Y) (a : Iso C X Y) :
    HEq (adjust h a).hom a.hom := by subst Z; rfl

lemma castH {X Y Z : O} (h : Y = Z) (f : C.Hom X Y) (g : C.Hom X Z) :
    (h ▸ f) = g ↔ HEq f g := by subst Z; exact ⟨heq_of_eq,eq_of_heq⟩

include hF in
lemma fromM (a : Match G (base F hF)) : CoconeNatIso E F hF G := by
  let b (n) (x : FinObj.{u} n) : Iso E (G.obj (U x.down.val)) ((F n).obj x) :=
    adjust (oe F hF x) (a.a x.down.val)
  have bh (n) (x : FinObj.{u} n) : HEq (b n x).hom (a.a x.down.val).hom :=
    adjH (oe F hF x) _
  refine ⟨fun n => ⟨b n,?_⟩,?_⟩
  · intro x y f
    let g : U.{u} x.down.val → U.{u} y.down.val := fun z => ⟨f.down z.down⟩
    have gh : HEq ((F n).map f) ((base F hF).act g) :=
      ((glue F hF g).choose_spec n x.down.property y.down.property).symm
    exact eq_of_heq ((compH (C := E) rfl rfl (oe F hF y) (bh n y)
      (HEq.refl (G.map g))).trans ((heq_of_eq (a.nat g)).trans
        (compH (C := E) rfl (oe F hF x) (oe F hF y) gh (bh n x)).symm))
  · intro n m p x
    exact (castH (C := E) (congrFun (congrArg Functor.obj (hF n m p)) x) _ _).mpr
      ((bh m ((finSetLeIncl p).obj x)).trans (bh n x).symm)

include hF in
lemma toM (c : CoconeNatIso E F hF G) : Nonempty (Match G (base F hF)) := by
  obtain ⟨a,h⟩ := c
  have bh (n) (x : FinObj.{u} n) :
      HEq ((a n).app x).hom ((a x.down.val).app (topF x.down.val)).hom :=
    (castH (C := E) (oe F hF x) _ _).mp (h _ _ x.down.property (topF _))
  refine ⟨⟨fun i => (a i).app (topF i),?_⟩⟩
  intro i j g
  let n := max i j
  let x : FinObj.{u} n := ⟨⟨i,le_max_left _ _⟩⟩
  let y : FinObj.{u} n := ⟨⟨j,le_max_right _ _⟩⟩
  let f : (FinSetLe n).Hom x y := ⟨fun z => (g ⟨z⟩).down⟩
  have gh : HEq ((F n).map f) ((base F hF).act g) :=
    ((glue F hF g).choose_spec n x.down.property y.down.property).symm
  exact eq_of_heq ((compH (C := E) rfl rfl (oe F hF y) (bh n y)
    (HEq.refl (G.map g))).symm.trans ((heq_of_eq ((a n).naturality f)).trans
      (compH (C := E) rfl (oe F hF x) (oe F hF y) gh (bh n x))))

lemma fe {Q : Type w} {L : Cat.{w,u} Q} {J K : Functor C L}
    (h : ∀ x, J.obj x = K.obj x)
    (t : ∀ {x y} (f : C.Hom x y), HEq (J.map f) (K.map f)) : J = K := by
  cases J with
  | mk j m _ _ =>
    cases K with
    | mk k n _ _ =>
      have e : j = k := funext h
      subst k
      have d : @m = @n := by funext x y f; exact eq_of_heq (t f)
      subst n
      rfl

variable (S : SmallCatDirSys I)

structure Test where
  obj : Type (u+1)
  cat : Cat.{u+1,u} obj
  leg : ∀ i, Functor (S.cat i) cat
  law : ∀ {i j} (h : I.le i j), functorComp (leg j) (S.map h) = leg i

abbrev Nodes := Σ i, S.Obj i
def valN (t : Test S) (x : Nodes S) := (t.leg x.1).obj x.2
def N := Quot (fun x y : Nodes S => ∀ t : Test S, valN S t x = valN S t y)
def node (i) (x : S.Obj i) : N S := Quot.mk _ ⟨i,x⟩
def atN (t : Test S) : N S → t.obj :=
  Quot.lift (valN S t) (fun _ _ h => h t)

inductive Path : N S → N S → Type u where
  | atom (i) {x y} (f : (S.cat i).Hom x y) : Path (node S i x) (node S i y)
  | unit (x) : Path x x
  | join {x y z} (g : Path y z) (f : Path x y) : Path x z

variable {S}

def ev (t : Test S) {x y} : Path S x y → t.cat.Hom (atN S t x) (atN S t y)
  | .atom i f => (t.leg i).map f
  | .unit _ => t.cat.id _
  | .join g f => t.cat.comp (ev t g) (ev t f)

def same (S : SmallCatDirSys I) (x y : N S) : Setoid (Path S x y) where
  r := fun f g => ∀ t : Test S, ev t f = ev t g
  iseqv := ⟨fun _ _ => rfl,fun e t => (e t).symm,fun e h t => (e t).trans (h t)⟩

abbrev Ar (S : SmallCatDirSys I) (x y : N S) := Quotient (same S x y)
def gen {x y} (p : Path S x y) : Ar S x y := Quotient.mk _ p

def mulA {x y z : N S} (g : Ar S y z) (f : Ar S x y) : Ar S x z :=
  Quotient.liftOn₂ g f (fun a b => gen (.join a b)) (by
    intro a b d e h k
    apply Quotient.sound
    intro t
    exact congrArg₂ t.cat.comp (h t) (k t))

def catN (S : SmallCatDirSys I) : Cat.{u,u} (N S) where
  Hom := Ar S
  id := fun x => gen (.unit x)
  comp := mulA
  comp_assoc := by
    intro a b c d h g f
    induction h using Quotient.inductionOn with
    | _ h =>
      induction g using Quotient.inductionOn with
      | _ g =>
        induction f using Quotient.inductionOn with
        | _ f =>
          exact Quotient.sound (s := same S a d)
            (a := .join (.join h g) f) (b := .join h (.join g f))
            (fun t => t.cat.comp_assoc (ev t h) (ev t g) (ev t f))
  id_comp := by
    intro x y f
    induction f using Quotient.inductionOn with
    | _ f =>
      change gen (.join (.unit y) f) = gen f
      exact Quotient.sound (s := same S x y) (a := .join (.unit y) f) (b := f)
        (fun t => t.cat.id_comp (ev t f))
  comp_id := by
    intro x y f
    induction f using Quotient.inductionOn with
    | _ f =>
      exact Quotient.sound (s := same S x y) (a := .join f (.unit x)) (b := f)
        (fun t => t.cat.comp_id (ev t f))

def inc (S : SmallCatDirSys I) (i) : Functor (S.cat i) (catN S) where
  obj := node S i
  map := fun f => gen (.atom i f)
  map_id := fun x => Quotient.sound (s := same S _ _) (a := .atom i ((S.cat i).id x))
    (b := .unit (node S i x)) (fun t => (t.leg i).map_id x)
  map_comp := fun g f => Quotient.sound (s := same S _ _) (a := .atom i ((S.cat i).comp g f))
    (b := .join (.atom i g) (.atom i f)) (fun t => (t.leg i).map_comp g f)

lemma genH {x y x' y' : N S} (p : x = x') (q : y = y') (f : Path S x y)
    (g : Path S x' y') (h : ∀ t : Test S, HEq (ev t f) (ev t g)) :
    HEq (gen f) (gen g) := by
  subst x' y'
  exact heq_of_eq (Quotient.sound (s := same S _ _) (a := f) (b := g)
    (fun t => eq_of_heq (h t)))

lemma compat (S : SmallCatDirSys I) {i j} (h : I.le i j) :
    functorComp (inc S j) (S.map h) = inc S i := by
  have e (x : S.Obj i) : node S j ((S.map h).obj x) = node S i x := by
    apply Quot.sound
    exact fun t => congrFun (congrArg Functor.obj (t.law h)) x
  exact fe e fun {x y} f => genH (e x) (e y) (.atom j ((S.map h).map f)) (.atom i f)
    (fun t => mapH (t.law h) f)

def run (t : Test S) : Functor (catN S) t.cat where
  obj := atN S t
  map := fun {x y} f => Quotient.lift (s := same S x y) (ev t) (fun _ _ h => h t) f
  map_id := fun _ => rfl
  map_comp := by
    intro x y z g f
    induction g using Quotient.inductionOn with
    | _ g =>
      induction f using Quotient.inductionOn with
      | _ f => rfl

lemma runU (t : Test S) (L : Functor (catN S) t.cat)
    (h : ∀ i, functorComp L (inc S i) = t.leg i) : L = run t := by
  have e (x : N S) : L.obj x = (run t).obj x := by
    induction x using Quot.ind with
    | _ a => exact congrFun (congrArg Functor.obj (h a.1)) a.2
  apply fe e
  intro x y f
  change Ar S x y at f
  induction f using Quotient.inductionOn with
  | _ f =>
    change HEq (L.map (gen f)) (ev t f)
    induction f with
    | atom i g => exact mapH (h i) g
    | unit x =>
      exact (heq_of_eq (L.map_id x)).trans (by
        change HEq (t.cat.id (L.obj x)) (t.cat.id ((run t).obj x))
        rw [e])
    | @join x y z g f hg hf =>
      exact (heq_of_eq (L.map_comp (gen g) (gen f))).trans
        (compH (e x) (e y) (e z) hg hf)

lemma large : ¬ IsEssSmall SetCat.{u} := by
  rintro ⟨A,f,h⟩
  obtain ⟨a,⟨b⟩⟩ := h (Set (Σ a, f a))
  apply Function.cantor_injective (fun s => Sigma.mk (β := f) a (b.inv s))
  intro x y e
  have t := Sigma.mk.inj e
  exact (congrFun b.hom_inv x).symm.trans
    ((congrArg b.hom (eq_of_heq t.2)).trans (congrFun b.hom_inv y))

end
end Build
open Build

theorem OMA.solution : type_of% @OMA.S_mo_267808.main := by
  refine ⟨⟨?_,fun _ _ h => fp (finSetLeIncl h),fun n => fp (finSetLeToSet n),
    fun _ _ _ F => fp F⟩,⟨fun _ X => ⟨sc X,scl X⟩,?_⟩,large,?_⟩
  · intro n I T
    obtain ⟨d,h,_⟩ := finiteCol.{_,0} T
    exact ⟨d,h⟩
  · intro P E hE F hF
    let R := fun A => (allRep (base F hF) hE A).some
    exact ⟨⟨extend R,preserves R,fromM F hF (standard R)⟩,
      fun _ _ p q a b => uniqueG (toM F hF a).some (toM F hF b).some p q⟩
  · intro I S
    refine ⟨N S,catN S,inc S,fun h => compat S h,?_⟩
    intro P E F hF
    let t : Test S := ⟨P,E,F,hF⟩
    exact ⟨run t,fun i => fe (fun _ => rfl) (fun _ => HEq.rfl),runU t⟩
