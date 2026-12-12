import OMAStatements.S_mo_404393
import Mathlib

open OMA.S_mo_404393

namespace Scissors

abbrev Pt := ℝ × ℝ
abbrev Region := Set Pt
abbrev G := FoliationIso

variable {t : Bool} {X Y Z : Region} {I J : Type}

def free (l : List Line) (p : Pt) :=
  ∀ L ∈ l, L.a * p.1 + L.b * p.2 ≠ L.c

def Good (P : Pt → Prop) := ∃ l, ∀ p, free l p → P p

variable {P Q : Pt → Prop}

lemma everywhere (h : ∀ p, P p) : Good P := ⟨[], fun p _ => h p⟩

lemma Good.imp (h : Good P) (f : ∀ p, P p → Q p) : Good Q := by
  obtain ⟨l, h⟩ := h
  exact ⟨l, fun p hp => f p (h p hp)⟩

lemma Good.both (h : Good P) (k : Good Q) : Good fun p => P p ∧ Q p := by
  obtain ⟨l, h⟩ := h
  obtain ⟨m, k⟩ := k
  exact ⟨l ++ m, fun p hp =>
    ⟨h p fun L a => hp L (List.mem_append_left _ a),
     k p fun L a => hp L (List.mem_append_right _ a)⟩⟩

lemma many [Finite I] {F : I → Pt → Prop} (h : ∀ i, Good (F i)) :
    Good fun p => ∀ i, F i p := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, Good fun p => ∀ i ∈ s, F i p by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact everywhere (by simp)
  | @insert i s _ ih =>
    exact ((h i).both ih).imp fun p hp j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hp.1
      · exact hp.2 _ hj

def move (x y : ℝ) : G := ⟨1, .inl rfl, x, y⟩

def back (g : G) : G :=
  ⟨g.sign, g.hsign, -g.sign * g.tx, -g.sign * g.ty⟩

def seqG (g f : G) : G :=
  ⟨f.sign * g.sign, by rcases f.hsign with h|h <;> rcases g.hsign with k|k <;> simp [h,k],
    f.sign * g.tx + f.tx, f.sign * g.ty + f.ty⟩

lemma seq_apply (g f : G) (p : Pt) :
    (seqG g f).apply p = f.apply (g.apply p) := by
  ext <;> simp [seqG, FoliationIso.apply] <;> ring

lemma undo (g : G) (p : Pt) : (back g).apply (g.apply p) = p := by
  rcases g.hsign with h|h <;> ext <;> simp [back, FoliationIso.apply, h]

lemma redo (g : G) (p : Pt) : g.apply ((back g).apply p) = p := by
  rcases g.hsign with h|h <;> ext <;> simp [back, FoliationIso.apply, h]

lemma Good.pull (h : Good P) (g : G) : Good fun p => P (g.apply p) := by
  obtain ⟨l, h⟩ := h
  let f : Line → Line := fun L =>
    ⟨L.a * g.sign, L.b * g.sign, L.c - L.a * g.tx - L.b * g.ty, by
      rcases g.hsign with a|a <;> simpa [a] using L.nondeg⟩
  refine ⟨l.map f, fun p hp => h _ fun L hl e => hp (f L) (List.mem_map_of_mem hl) ?_⟩
  unfold FoliationIso.apply at e
  dsimp [f] at *
  linarith

def Poly (A : Region) := ∃ l : PolyPiece, ∀ p : Pt, p ∈ A ↔ p ∈ l.set

lemma Poly.inter (h : Poly X) (k : Poly Y) : Poly (X ∩ Y) := by
  obtain ⟨l,h⟩ := h
  obtain ⟨m,k⟩ := k
  refine ⟨l ++ m, fun p => ?_⟩
  simp [h,k,PolyPiece.set, or_imp, forall_and]

lemma Poly.pull (h : Poly X) (g : G) : Poly (g.apply ⁻¹' X) := by
  obtain ⟨l,h⟩ := h
  let f : HalfPlane → HalfPlane := fun L =>
    ⟨L.a * g.sign, L.b * g.sign, L.c - L.a * g.tx - L.b * g.ty⟩
  refine ⟨l.map f, fun p => ?_⟩
  rw [Set.mem_preimage, h]
  simp only [PolyPiece.set, Set.mem_ofPred_eq, List.forall_mem_map]
  apply forall_congr'
  intro L
  apply forall_congr'
  intro _
  dsimp [f, FoliationIso.apply]
  constructor <;> intro a <;> linarith

def Cover (A : Region) (F : I → Region) (p : Pt) :=
  (p ∈ A ↔ ∃ i, p ∈ F i) ∧ ∀ i j, p ∈ F i → p ∈ F j → i = j

def R (t : Bool) (X Y : Region) :=
  ∃ (I : Type) (_ : Finite I) (A B : I → Region) (g : I → G),
    (∀ i, Poly (A i)) ∧ (∀ i, t = true → (g i).sign = 1) ∧
    (∀ i p, p ∈ A i ↔ (g i).apply p ∈ B i) ∧
    Good (Cover X A) ∧ Good (Cover Y B)

lemma R.symm (r : R t X Y) : R t Y X := by
  obtain ⟨I,fi,A,B,g,pa,s,e,x,y⟩ := r
  refine ⟨I,fi,B,A,fun i => back (g i),fun i => ?_,s,fun i p => ?_,y,x⟩
  · have eq : B i = (back (g i)).apply ⁻¹' A i := by
      ext p
      rw [Set.mem_preimage, e, redo]
    rw [eq]
    exact (pa i).pull _
  · rw [e,redo]

lemma combine {A : I → Region} {B : I → J → Region} {p : Pt}
    (h : Cover X A p) (k : ∀ i, (p ∈ A i → ∃ j, p ∈ B i j) ∧
      (∀ j, p ∈ B i j → p ∈ A i) ∧ (∀ j l, p ∈ B i j → p ∈ B i l → j = l)) :
    Cover X (fun u : I × J => B u.1 u.2) p := by
  constructor
  · rw [h.1]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := (k i).1 hi
      exact ⟨(i,j),hj⟩
    · rintro ⟨⟨i,j⟩,hj⟩
      exact ⟨i,(k i).2.1 j hj⟩
  · rintro ⟨i,j⟩ ⟨l,m⟩ a b
    have := h.2 i l ((k i).2.1 j a) ((k l).2.1 m b)
    subst l
    exact Prod.ext rfl ((k i).2.2 _ _ a b)

lemma R.trans (r : R t X Y) (v : R t Y Z) : R t X Z := by
  obtain ⟨I,fi,A,B,g,pa,s,e,x,y⟩ := r
  obtain ⟨J,fj,C,D,f,pc,u,d,w,z⟩ := v
  refine ⟨I × J,inferInstance,fun i => A i.1 ∩ (g i.1).apply ⁻¹' C i.2,
    fun i => D i.2 ∩ (back (f i.2)).apply ⁻¹' B i.1,fun i => seqG (g i.1) (f i.2),
    fun i => (pa _).inter ((pc _).pull _), fun i ht => ?_,fun i p => ?_,?_,?_⟩
  · simp [seqG,s _ ht,u _ ht]
  · simp only [Set.mem_inter_iff,Set.mem_preimage,seq_apply,undo,e,d,and_comm]
  · apply (x.both (many fun i => (y.both w).pull (g i))).imp
    intro p hp
    apply combine (B := fun i j => A i ∩ (g i).apply ⁻¹' C j) hp.1
    intro i
    refine ⟨fun a => ?_,fun j a => a.1,fun j l a b => (hp.2 i).2.2 j l a.2 b.2⟩
    obtain ⟨j,hj⟩ := (hp.2 i).2.1.mp ((hp.2 i).1.1.mpr ⟨i,(e i p).mp a⟩)
    exact ⟨j,a,hj⟩
  · apply (z.both (many fun j => (w.both y).pull (back (f j)))).imp
    intro p hp
    constructor
    · rw [hp.1.1]
      constructor
      · rintro ⟨j,hj⟩
        obtain ⟨i,hi⟩ := (hp.2 j).2.1.mp ((hp.2 j).1.1.mpr ⟨j,(d j _).mpr (by rw [redo]; exact hj)⟩)
        exact ⟨(i,j),hj,hi⟩
      · rintro ⟨⟨i,j⟩,hj,hi⟩
        exact ⟨j,hj⟩
    · rintro ⟨i,j⟩ ⟨l,m⟩ a b
      have := hp.1.2 j m a.1 b.1
      subst m
      exact Prod.ext ((hp.2 j).2.2 i l a.2 b.2) rfl

abbrev Piece := PolyPiece × G

def src (u : Piece) := u.1.set
def dst (u : Piece) : Region := {q | ∃ p, p ∈ src u ∧ u.2.apply p = q}

lemma rawCover {l : List Piece} (F : Piece → Region) (p : Pt)
    (h : p ∈ X ↔ ∃ u ∈ l, p ∈ F u)
    (k : ∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j →
      p ∈ F l[i] → p ∉ F l[j]) :
    Cover X (fun i : Fin l.length => F (l.get i)) p := by
  constructor
  · rw [h]
    constructor
    · rintro ⟨u,hu,a⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨i,a⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,List.get_mem _ _,hi⟩
  · intro i j a b
    apply Fin.ext
    by_contra hn
    exact k _ _ i.isLt j.isLt hn a b

lemma fromRaw (h : Equidecomp t X Y) : R t X Y := by
  obtain ⟨l,m,s,a,b,c,d⟩ := h
  refine ⟨Fin l.length,inferInstance,fun i => src (l.get i),fun i => dst (l.get i),
    fun i => (l.get i).2,fun i => ⟨_,fun _ => Iff.rfl⟩,
    fun i ht => s ht _ (List.get_mem _ _),?_,⟨m,fun p hp =>
      rawCover src p (a p hp) fun i j hi hj hn => b i j hi hj hn p hp⟩,
    ⟨m,fun p hp => rawCover dst p (c p hp) fun i j hi hj hn => d i j hi hj hn p hp⟩⟩
  intro i p
  constructor
  · exact fun hp => ⟨_,hp,rfl⟩
  · rintro ⟨q,hq,e⟩
    have := congrArg (back (l.get i).2).apply e
    rw [undo,undo] at this
    exact this ▸ hq

lemma outCover {n : ℕ} (f : Fin n → Piece) (F : Piece → Region) (p : Pt)
    (h : Cover X (fun i => F (f i)) p) :
    (p ∈ X ↔ ∃ u ∈ List.ofFn f, p ∈ F u) ∧
    (∀ i j (hi : i < (List.ofFn f).length) (hj : j < (List.ofFn f).length),
      i ≠ j → p ∈ F (List.ofFn f)[i] → p ∉ F (List.ofFn f)[j]) := by
  constructor
  · simpa [List.mem_ofFn] using h.1
  · intro i j hi hj hn
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact fun a b => hn (congrArg Fin.val (h.2 _ _ a b))

lemma R.raw (r : R t X Y) : Equidecomp t X Y := by
  obtain ⟨I,fi,A,B,g,pa,s,e,x,y⟩ := r
  obtain ⟨n,⟨v⟩⟩ := Finite.exists_equiv_fin I
  choose l hl using pa
  let f : Fin n → Piece := fun i => (l (v.symm i),g (v.symm i))
  have cv {W : Region} {H : I → Region} (F : Piece → Region)
      (hf : ∀ i p, p ∈ H (v.symm i) ↔ p ∈ F (f i)) (p : Pt) (hp : Cover W H p) :
      Cover W (fun i => F (f i)) p := by
    simp only [Cover,← hf,hp.1]
    exact ⟨by constructor; rintro ⟨i,a⟩; exact ⟨v i,by simpa using a⟩; exact fun ⟨_,a⟩ => ⟨_,a⟩,fun i j a b => v.symm.injective (hp.2 _ _ a b)⟩
  have hd : ∀ i p, p ∈ B (v.symm i) ↔ p ∈ dst (f i) := by
    intro i p
    constructor
    · intro a
      exact ⟨(back (g (v.symm i))).apply p,(hl _ _).mp ((e _ _).mpr (by rwa [redo])),redo _ _⟩
    · rintro ⟨q,hq,rfl⟩
      exact (e _ _).mp ((hl _ _).mpr hq)
  obtain ⟨m,h⟩ := x.both y
  have a := fun p hp => outCover f src p (cv src (fun i => hl _) p (h p hp).1)
  have b := fun p hp => outCover f dst p (cv dst hd p (h p hp).2)
  refine ⟨List.ofFn f,m,?_,fun p hp => (a p hp).1,
    fun i j hi hj hn p hp => (a p hp).2 i j hi hj hn,fun p hp => (b p hp).1,
    fun i j hi hj hn p hp => (b p hp).2 i j hi hj hn⟩
  intro ht u hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  exact s _ ht

lemma R.relax (r : R true X Y) : R false X Y := by
  obtain ⟨I,fi,A,B,g,pa,_,e,x,y⟩ := r
  exact ⟨I,fi,A,B,g,pa,by simp,e,x,y⟩

lemma single (g : G) (s : t = true → g.sign = 1) (h : Poly X)
    (e : ∀ p, p ∈ X ↔ g.apply p ∈ Y) : R t X Y :=
  ⟨Unit,inferInstance,fun _ => X,fun _ => Y,fun _ => g,fun _ => h,fun _ => s,
    fun _ => e,everywhere (by simp [Cover]),everywhere (by simp [Cover])⟩

def Split (X A B : Region) := Good fun p =>
  (p ∈ X ↔ p ∈ A ∨ p ∈ B) ∧ (p ∈ A → p ∉ B)

lemma merge {A B : Region} {F : I → Region} {H : J → Region}
    (h : Split X A B) (a : Good (Cover A F)) (b : Good (Cover B H)) :
    Good (Cover X (Sum.elim F H)) := by
  apply (h.both (a.both b)).imp
  rintro p ⟨⟨e,d⟩,⟨u,i⟩,v,j⟩
  rw [u,v] at e d
  constructor
  · simpa [Sum.exists] using e
  · rintro (l|l) (m|m) r s
    · exact congrArg Sum.inl (i _ _ r s)
    · exact (d ⟨l,r⟩ ⟨m,s⟩).elim
    · exact (d ⟨m,s⟩ ⟨l,r⟩).elim
    · exact congrArg Sum.inr (j _ _ r s)

lemma join {A B C D : Region} (h : Split X A B) (k : Split Y C D)
    (r : R t A C) (v : R t B D) : R t X Y := by
  obtain ⟨I,fi,F,H,g,pa,s,e,x,y⟩ := r
  obtain ⟨J,fj,K,L,f,pc,u,d,w,z⟩ := v
  exact ⟨I ⊕ J,inferInstance,Sum.elim F K,Sum.elim H L,Sum.elim g f,
    by rintro (i|i); exact pa i; exact pc i,
    by rintro (i|i); exact s i; exact u i,
    by rintro (i|i); exact e i; exact d i,
    merge h x w,merge k y z⟩

abbrev Form := Pt → ℝ
def Lin (A : Form) := ∃ a b : ℝ, ∀ p : Pt, A p = a*p.1 + b*p.2

def band (x : ℝ) := 0 < x ∧ x < 1

def box (A B : Form) : Region := {p | band (A p) ∧ band (B p)}

lemma flipBox (A B : Form) : box A B = box B A := by
  ext
  exact and_comm

lemma Lin.slice {A : Form} (h : Lin A) (c : ℝ) :
    Poly {p | band (A p + c)} := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨[⟨-a,-b,c⟩,⟨a,b,1-c⟩],fun p => ?_⟩
  simp [band,e,PolyPiece.set]
  constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith

lemma boxPoly {A B : Form} (a : Lin A) (b : Lin B) : Poly (box A B) := by
  simpa [box,Set.inter_def] using (a.slice 0).inter (b.slice 0)

def Inc (A : Form) (x y d : ℝ) :=
  ∀ (p : Pt) (r : ℝ), A (p.1+r*x,p.2+r*y) = A p + r*d

lemma avoid {A : Form} {x y : ℝ} (a : Lin A) (u : Inc A x y 1) (c : ℝ) :
    Good fun p => A p ≠ c := by
  obtain ⟨l,m,e⟩ := a
  have hn : l ≠ 0 ∨ m ≠ 0 := by
    by_contra! h
    simpa [e,h.1,h.2] using u (0,0) 1
  exact ⟨[⟨l,m,c,hn⟩],fun p hp => by dsimp; rw [e]; exact hp ⟨l,m,c,hn⟩ (by simp)⟩

abbrev Idx (n : ℤ) := Set.Icc (-n) n

def cuts (X : Region) (A : Form) {n : ℤ} (i : Idx n) : Region :=
  X ∩ {p | band (A p + (i.val : ℝ))}

lemma cutCover {n : ℤ} {A : Form} {x y : ℝ} (a : Lin A) (u : Inc A x y 1)
    (b : ∀ p ∈ X, -(n : ℝ) < A p ∧ A p < n) :
    Good (Cover X (cuts (n := n) X A)) := by
  apply (many (I := Idx n) fun i => avoid a u (-(i.val : ℝ))).imp
  intro p hp
  constructor
  · constructor
    · intro h
      obtain ⟨lo,hi⟩ := b p h
      have l := Int.floor_le (A p)
      have r := Int.lt_floor_add_one (A p)
      have t : -n ≤ ⌊A p⌋ := Int.le_floor.mpr (by push_cast; linarith)
      have v : ⌊A p⌋ ≤ n := by exact_mod_cast (show (⌊A p⌋ : ℝ) ≤ n by linarith)
      let i : Idx n := ⟨-⌊A p⌋,by constructor <;> omega⟩
      refine ⟨i,h,?_⟩
      have z := hp i
      dsimp [i,band] at *
      push_cast at *
      constructor <;> linarith [show (⌊A p⌋ : ℝ) < A p from lt_of_le_of_ne l (by intro eq; apply z; linarith)]
    · exact fun ⟨_,h⟩ => h.1
  · rintro i j ⟨_,a₁,a₂⟩ ⟨_,b₁,b₂⟩
    apply Subtype.ext
    have l : i.val < j.val + 1 := by
      exact_mod_cast (show (i.val : ℝ) < (j.val : ℝ) + 1 by linarith)
    have r : j.val < i.val + 1 := by
      exact_mod_cast (show (j.val : ℝ) < (i.val : ℝ) + 1 by linarith)
    omega

def opp {n : ℤ} (i : Idx n) : Idx n :=
  ⟨-i.val,by obtain ⟨a,b⟩ := i.property; constructor <;> omega⟩

lemma bound {A B C : Form} {k : ℝ} {n : ℤ}
    (e : ∀ p, C p = A p + k * B p) (h : |k| + 1 < (n : ℝ)) :
    ∀ p ∈ box B A, -(n : ℝ) < C p ∧ C p < n := by
  rintro p ⟨⟨b,c⟩,a,d⟩
  have t : |k * B p| ≤ |k| := by
    rw [abs_mul,abs_of_pos b]
    exact mul_le_of_le_one_right (abs_nonneg _) c.le
  rw [e]
  constructor <;> linarith [(abs_le.mp t).1,(abs_le.mp t).2]

lemma shear {A B C : Form} (a : Lin A) (b : Lin B)
    (x y k : ℝ) (u : Inc A x y 1) (v : Inc B x y 0)
    (e : ∀ p, C p = A p + k * B p) : R true (box B A) (box B C) := by
  have c : Lin C := by
    obtain ⟨l,m,f⟩ := a
    obtain ⟨r,s,g⟩ := b
    exact ⟨l+k*r,m+k*s,fun p => by rw [e,f,g]; ring⟩
  have w : Inc C x y 1 := fun p r => by rw [e,u,v,e]; ring
  obtain ⟨n,h⟩ := exists_int_gt (|k| + 1)
  refine ⟨Idx n,inferInstance,cuts (box B A) C,fun i => cuts (box B C) A (opp i),
    fun i => move (i.val*x) (i.val*y),fun i => (boxPoly b a).inter (c.slice _),
    fun _ _ => rfl,?_,cutCover c w (bound e h),?_⟩
  · intro i p
    simp only [cuts,Set.mem_inter_iff,Set.mem_ofPred_eq,box,opp,FoliationIso.apply,move,
      Int.cast_one,one_mul,Int.cast_neg,u p,v p,w p,mul_zero,add_zero,mul_one,add_neg_cancel_right]
    tauto
  · have m := cutCover a u (bound (B := B) (A := C) (C := A) (k := -k)
      (fun p => by rw [e]; ring) (n := n) (by rwa [abs_neg]))
    apply m.imp
    intro p hp
    have inv : ∀ i : Idx n, opp (opp i) = i := fun i => Subtype.ext (neg_neg _)
    constructor
    · rw [hp.1]
      exact ⟨fun ⟨i,hi⟩ => ⟨opp i,by simpa only [inv] using hi⟩,fun ⟨_,hi⟩ => ⟨_,hi⟩⟩
    · exact fun i j l r => Function.LeftInverse.injective inv (hp.2 _ _ l r)

noncomputable def hor (a : ℝ) : Form := fun p => p.1/a
noncomputable def ver (b : ℝ) : Form := fun p => p.2/b

lemma lh (a : ℝ) : Lin (hor a) :=
  ⟨1/a,0,fun p => by simp [hor,div_eq_mul_inv,mul_comm]⟩
lemma lv (a : ℝ) : Lin (ver a) :=
  ⟨0,1/a,fun p => by simp [ver,div_eq_mul_inv,mul_comm]⟩

lemma rectBox {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    openRect 0 0 a b = box (hor a) (ver b) := by
  ext p
  simp [openRect,box,hor,ver,band, lt_div_iff₀ ha, lt_div_iff₀ hb,
    div_lt_iff₀ ha,div_lt_iff₀ hb,and_assoc]

lemma rect {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (eq : a*b = c*d) : R true (openRect 0 0 a b) (openRect 0 0 c d) := by
  let D : Form := fun p => ver b p - hor c p
  have l : Lin D := ⟨-(1/c),1/b,fun p => by dsimp [D,hor,ver]; ring⟩
  have ac : a/c = d/b := (div_eq_div_iff hc.ne' hb.ne').mpr (by linarith)
  have f : ∀ p, D p = ver b p + (-a/c) * hor a p := by
    intro p
    dsimp [D,ver,hor]
    field_simp
    ring
  have r := shear (lv b) (lh a) 0 b _ (by
    intro p r; dsimp [ver]; field_simp) (by simp [Inc,hor]) f
  have g : ∀ p, ver d p = hor a p + (b/d) * D p := by
    intro p
    rw [f,neg_div,ac]
    dsimp [ver]
    field_simp
    ring
  have s := shear (lh a) l a d _ (by
    intro p r; dsimp [hor]; field_simp) (by
    intro p r
    rw [f,f,neg_div,ac]
    dsimp [hor,ver]
    field_simp
    ring) g
  let N : Form := fun p => -hor c p
  have j : ∀ p, N p = D p + (-d/b) * ver d p := by
    intro p
    dsimp [N,D,ver]
    field_simp
    ring
  have w := shear l (lv d) (-c) 0 _ (by
    intro p r; dsimp [D,hor,ver]; field_simp; ring) (by simp [Inc,ver]) j
  rw [rectBox ha hb,rectBox hc hd]
  refine r.trans ?_
  rw [flipBox]
  refine s.trans ?_
  rw [flipBox]
  refine w.trans (single (move c 0) (fun _ => rfl)
    (boxPoly (lv d) ⟨-(1/c),0,fun p => by dsimp [N,hor]; ring⟩) ?_)
  intro p
  simp only [box,Set.mem_ofPred_eq,N,ver,hor,move,FoliationIso.apply,Int.cast_one,
    one_mul,add_zero,add_div,div_self hc.ne',band]
  constructor <;> rintro ⟨⟨a₁,a₂⟩,b₁,b₂⟩ <;> exact ⟨⟨by linarith, by linarith⟩,by linarith,by linarith⟩

lemma shift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    R true (openRect 0 0 a b) (openRect x y a b) := by
  refine single (move x y) (fun _ => rfl) (by
    rw [rectBox ha hb]; exact boxPoly (lh a) (lv b)) ?_
  intro p
  simp [openRect,move,FoliationIso.apply]
  grind

lemma adjacent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Split (openRect 0 0 (a+b) 1) (openRect 0 0 a 1) (openRect a 0 b 1) := by
  apply (avoid (lh 1) (x := 1) (y := 0) (by simp [Inc,hor]) a).imp
  intro p hp
  simp [hor] at hp
  simp [openRect]
  grind

lemma assemble {n : ℕ} (x y a b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hd : ∀ i j, i ≠ j → Disjoint (openRect (x i) (y i) (a i) (b i))
      (openRect (x j) (y j) (a j) (b j))) (s : Finset (Fin n)) :
    R true (⋃ i ∈ s, openRect (x i) (y i) (a i) (b i))
      (openRect 0 0 (∑ i ∈ s, a i * b i) 1) := by
  induction s using Finset.induction_on with
  | empty =>
    have eq : openRect 0 0 0 1 = ∅ := by
      ext p
      simp [openRect]
      grind
    simp only [Finset.sum_empty,eq,Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
    exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,Empty.elim,
      by simp,by simp,by simp,everywhere (by simp [Cover]),everywhere (by simp [Cover])⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm]
    have pos := mul_pos (ha i) (hb i)
    refine join ?_ (adjacent (Finset.sum_nonneg fun j _ =>
      (mul_pos (ha j) (hb j)).le) pos.le) ih (((shift (ha i) (hb i) (x i) (y i)).symm.trans
        (rect (ha i) (hb i) pos zero_lt_one (mul_one _).symm)).trans
          (shift pos zero_lt_one _ _))
    apply everywhere
    intro p
    constructor
    · simp [or_comm]
    · intro h hp
      obtain ⟨j,hj,hp'⟩ := Set.mem_iUnion₂.mp h
      exact Set.disjoint_left.mp (hd i j (by rintro rfl; contradiction)) hp hp'

lemma tri {b h : ℝ} (x : ℝ) (hb : 0 < b) (hh : 0 < h) :
    R false (openTri b h x) (openRect 0 0 b (h/2)) := by
  let T : Form := fun p => (h*p.1-x*p.2)/(b*h)
  let S := ver (h/2)
  let L : Form := fun p => T p + S p / 2
  have hh' : 0 < h/2 := by positivity
  have sh := shear (lh b) (lv (h/2)) b 0 (-x/(2*b))
    (by intro p r; dsimp [hor]; field_simp) (by simp [Inc,ver])
    (C := T) (by intro p; dsimp [T,hor,ver]; field_simp; ring)
  have pl : Poly (box S T) := boxPoly (lv _) ⟨h/(b*h),-x/(b*h),
    fun p => by dsimp [T]; ring⟩
  have ll : Lin L := ⟨h/(b*h),-x/(b*h)+1/h,fun p => by dsimp [L,T,S,ver]; ring⟩
  let A := box S T ∩ {p | L p < 1}
  let B := box S T ∩ {p | 1 < L p}
  have pa : Poly A := by
    apply pl.inter
    obtain ⟨a,c,e⟩ := ll
    exact ⟨[⟨a,c,1⟩],by simp [PolyPiece.set,e]⟩
  have pb : Poly B := by
    apply pl.inter
    obtain ⟨a,c,e⟩ := ll
    refine ⟨[⟨-a,-c,-1⟩],fun p => ?_⟩
    simp [PolyPiece.set,e]
    constructor <;> intro u <;> linarith
  let g : G := ⟨-1,.inr rfl,x+b,h⟩
  have ss : ∀ p, S (g.apply p) = 2 - S p := by
    intro p
    simp [S,ver,g,FoliationIso.apply]
    field_simp
    ring
  have tt : ∀ p, T (g.apply p) = 1 - T p := by
    intro p
    simp [T,g,FoliationIso.apply]
    field_simp
    ring
  have eq : ∀ p, p ∈ openTri b h x ↔
      0 < S p ∧ S p < 2 ∧ 0 < T p ∧ T p + S p / 2 < 1 := by
    intro p
    have e : T p + S p / 2 = (h*p.1 + (b-x)*p.2)/(b*h) := by
      dsimp [T,S,ver]
      field_simp
      ring
    rw [e]
    simp only [openTri,Set.mem_ofPred_eq,S,ver,T,lt_div_iff₀ hh',div_lt_iff₀ hh',
      lt_div_iff₀ (mul_pos hb hh),div_lt_iff₀ (mul_pos hb hh)]
    constructor <;> rintro ⟨a,c,d,f⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  rw [rectBox hb hh',flipBox]
  refine R.trans ?_ sh.symm.relax
  refine join (A := A) (B := g.apply ⁻¹' B) (C := A) (D := B) ?_ ?_
    (single (move 0 0) (by simp) pa (by simp [move,FoliationIso.apply]))
    (single g (by simp) (pb.pull g) (fun _ => Iff.rfl))
  · apply (avoid (lv (h/2)) (x := 0) (y := h/2)
      (by intro p r; dsimp [ver]; field_simp) 1).imp
    intro p hp
    change S p ≠ 1 at hp
    rw [eq]
    simp only [A,B,Set.mem_inter_iff,Set.mem_preimage,box,Set.mem_ofPred_eq,L,band,tt,ss]
    grind
  · apply (avoid ll (x := b) (y := 0) (by
      intro p r; dsimp [L,S,T,ver]; field_simp; ring) 1).imp
    intro p hp
    simp only [A,B,Set.mem_inter_iff,Set.mem_ofPred_eq]
    grind

end Scissors

open Scissors

theorem OMA.solution : type_of% @OMA.S_mo_404393.main := by
  refine ⟨fun _ _ _ r => (fromRaw r).symm.raw,
    fun _ _ _ _ r s => ((fromRaw r).trans (fromRaw s)).raw,
    fun _ _ r => (fromRaw r).relax.raw,
    fun _ _ _ _ a b c d e => (rect a b c d e).raw,?_,
    fun _ _ x a b => (tri x a b).raw,?_,?_⟩
  · intro n x y a b ha hb hd
    simpa using (assemble x y a b ha hb hd Finset.univ).raw
  · intro b h x c d y hb hh hc hd eq
    exact ((tri x hb hh).trans ((rect hb (half_pos hh) hc (half_pos hd)
      (by linarith)).relax.trans (tri y hc hd).symm)).raw
  · have h : 0 < Real.sqrt 2 := by positivity
    exact (rect zero_lt_one zero_lt_one h (by positivity) (by field_simp)).raw
