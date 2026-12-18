import OMAStatements.S_mo_417721
import Mathlib

open OMA.S_mo_417721
namespace BW

local instance group (A : AbGrp) : AddCommGroup A.Carrier := by
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI := AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg
  exact { ‹AddGroup A.Carrier› with add_comm := A.add_comm }

variable {A B C G J : AbGrp}

lemma ma (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y

lemma mz (f : AbHom A B) : f.toFun 0 = 0 := by
  have h := ma f 0 0
  simpa using h.symm

def comp (g : AbHom B C) (f : AbHom A B) : AbHom A C :=
  ⟨fun x => g.toFun (f.toFun x), by intros; rw [f.map_add, g.map_add]⟩

variable {X : Type} [DecidableEq X]

def gen (x : X) : (freeAbGrp X).Carrier := Quot.mk FreeAbRel [(x, 1)]

def total (f : X → G.Carrier) (l : List (X × ℤ)) :=
  (l.map fun p => p.2 • f p.1).sum

lemma expand (f : X → G.Carrier) (l : List (X × ℤ)) (s : Finset X)
    (h : ∀ p ∈ l, p.1 ∈ s) :
    total (G := G) f l = ∑ x ∈ s, evalList l x • f x := by
  induction l with
  | nil => simp [total, evalList]
  | cons p t ih =>
    have hp := h p (by simp)
    change p.2 • f p.1 + total (G := G) f t = _
    rw [ih (fun q hq => h q (by simp [hq]))]
    simp [evalList, add_smul, Finset.sum_add_distrib, ite_smul, hp]

def liftF (f : X → G.Carrier) : AbHom (freeAbGrp X) G where
  toFun := Quot.lift (total (G := G) f) (by
    intro l r e
    let s := (l.map Prod.fst ++ r.map Prod.fst).toFinset
    rw [expand f l s (fun p hp => by simp [s]; exact Or.inl ⟨p.2,hp⟩),
        expand f r s (fun p hp => by simp [s]; exact Or.inr ⟨p.2,hp⟩),
        show evalList l = evalList r from funext e])
  map_add a b := by
    induction a using Quot.ind with | _ l =>
    induction b using Quot.ind with | _ r =>
    change total (G := G) f (l ++ r) = total (G := G) f l + total (G := G) f r
    simp [total]

lemma lg (f : X → G.Carrier) (x : X) : (liftF f).toFun (gen x) = f x := by
  change total (G := G) f [(x,1)] = _
  simp [total]

def bundled (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  ⟨⟨f.toFun, mz f⟩, ma f⟩

lemma uniqueF (f g : AbHom (freeAbGrp X) G)
    (h : ∀ x, f.toFun (gen x) = g.toFun (gen x)) (d : (freeAbGrp X).Carrier) :
    f.toFun d = g.toFun d := by
  induction d using Quot.ind with | _ l =>
  induction l with
  | nil => exact (mz f).trans (mz g).symm
  | cons p t ih =>
    let k : ℤ →+ (freeAbGrp X).Carrier :=
      { toFun := fun n => Quot.mk FreeAbRel [(p.1,n)]
        map_zero' := by apply Quot.sound; intro x; simp [evalList]
        map_add' := by
          intro a b
          change Quot.mk FreeAbRel [(p.1,a+b)] = Quot.mk FreeAbRel [(p.1,a),(p.1,b)]
          apply Quot.sound
          intro x
          simp [evalList]; split <;> simp }
    change f.toFun (k p.2 + (show (freeAbGrp X).Carrier from Quot.mk FreeAbRel t)) =
      g.toFun (k p.2 + (show (freeAbGrp X).Carrier from Quot.mk FreeAbRel t))
    rw [ma, ma, ih, show k p.2 = p.2 • gen p.1 from
      (by simpa only [smul_eq_mul, mul_one] using (map_zsmul k p.2 (1 : ℤ)) :
        k p.2 = p.2 • k 1)]
    change bundled f (p.2 • gen p.1) + _ = bundled g (p.2 • gen p.1) + _
    rw [map_zsmul, map_zsmul, show bundled f (gen p.1) = bundled g (gen p.1) from h _]

def point (o x : X) : (div0Grp X).Carrier :=
  ⟨gen x + -gen o, rfl⟩

def inc (X : Type) [DecidableEq X] : AbHom (div0Grp X) (freeAbGrp X) :=
  ⟨fun d => d.val, fun _ _ => rfl⟩

lemma spanD (o : X) (f g : AbHom (div0Grp X) G)
    (h : ∀ x, x ≠ o → f.toFun (point o x) = g.toFun (point o x))
    (d : (div0Grp X).Carrier) : f.toFun d = g.toFun d := by
  let r := liftF (point o)
  let k : AbHom (freeAbGrp X) (freeAbGrp X) :=
    ⟨fun a => a + -(show ℤ from freeAbDeg.toFun a) • gen o, by
      intro a b
      have m : (show ℤ from freeAbDeg.toFun ((freeAbGrp X).add a b)) =
          (show ℤ from freeAbDeg.toFun a) + (show ℤ from freeAbDeg.toFun b) :=
        freeAbDeg.map_add a b
      change a + b + _ = (_ : (freeAbGrp X).Carrier) + _
      rw [m, neg_add, add_smul, add_add_add_comm]⟩
  have hd : r.toFun d.val = d := by
    apply Subtype.ext
    have e := uniqueF (comp (inc X) r) k (by
      intro x
      change (inc X).toFun ((liftF (point o)).toFun (gen x)) = gen x + -(1 : ℤ) • gen o
      rw [lg, neg_one_zsmul]; rfl) d.val
    refine e.trans ?_
    change d.val + -(show ℤ from freeAbDeg.toFun d.val) • gen o = d.val
    rw [show (show ℤ from freeAbDeg.toFun d.val) = 0 from d.property]
    simp
  have e := uniqueF (comp f r) (comp g r) (by
    intro x
    dsimp only [comp, r]
    rw [lg]
    by_cases hx : x = o
    · subst x
      rw [show point o o = 0 from Subtype.ext (add_neg_cancel (gen o)), mz, mz]
    exact h x hx) d.val
  change f.toFun (r.toFun d.val) = g.toFun (r.toFun d.val) at e
  rwa [hd] at e

def extendD (_o : X) (f : X → G.Carrier) := comp (liftF f) (inc X)

lemma ep (o : X) (f : X → G.Carrier) (hf : f o = 0) (x : X) :
    (extendD o f).toFun (point o x) = f x := by
  change (liftF f).toFun (gen x + -gen o) = _
  rw [ma, lg, show (liftF f).toFun (-gen o) = -(liftF f).toFun (gen o)
    from map_neg (bundled (liftF f)) (gen o), lg, hf, neg_zero, add_zero]

def isoD (o : X) : AbIso (div0Grp X) (freeAbGrp {x // x ≠ o}) := by
  let f : X → (freeAbGrp {x // x ≠ o}).Carrier :=
    fun x => if h : x ≠ o then gen ⟨x,h⟩ else 0
  let g : {x // x ≠ o} → (div0Grp X).Carrier := fun x => point o x.val
  have e (x : X) (h : x ≠ o) : (extendD o f).toFun (point o x) = gen (⟨x,h⟩ : {x // x ≠ o}) :=
    (ep o f (by simp [f]) x).trans (dif_pos h)
  refine ⟨extendD o f, liftF g, ?_, ?_⟩
  · apply spanD o (comp (liftF g) (extendD o f))
      (⟨id, fun _ _ => rfl⟩ : AbHom (div0Grp X) (div0Grp X))
    intro x h
    dsimp only [comp]
    rw [e x h, lg]; rfl
  · apply uniqueF (comp (extendD o f) (liftF g)) (⟨id, fun _ _ => rfl⟩ : AbHom _ _)
    intro x
    dsimp only [comp]
    rw [lg]
    exact e _ x.property

lemma splitD (o : X) (c : SymCocycle (div0Grp X) G) :
    Splits (schreierIn c) (schreierProj c) := by
  let f : X → (schreierExt c).Carrier := fun x => (G.zero, point o x)
  have hf : f o = 0 := Prod.ext rfl (Subtype.ext (add_neg_cancel (gen o)))
  refine ⟨extendD o f, ?_⟩
  apply spanD o (comp (schreierProj c) (extendD o f)) (⟨id, fun _ _ => rfl⟩ : AbHom _ _)
  intro x _
  dsimp only [comp]
  rw [ep o f hf]; rfl

def defect (f : A.Carrier → G.Carrier) (x y : A.Carrier) := f x + f y - f (x+y)

lemma rel (c d : SymCocycle A G) :
    CocycleRel A G c d ↔ ∃ f : A.Carrier → G.Carrier,
      ∀ x y, c.fn x y - d.fn x y = defect f x y := by
  unfold CocycleRel IsCoboundary
  apply exists_congr
  intro f
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  change c.fn x y + -d.fn x y + f (x+y) = f x + f y ↔ _
  rw [← sub_eq_add_neg, defect, eq_sub_iff_add_eq]

def cls (c : SymCocycle A G) : Ext1Carrier A G := Quot.mk _ c

lemma exactRel (c d : SymCocycle A G) (h : cls c = cls d) : CocycleRel A G c d := by
  let s : Setoid (SymCocycle A G) :=
    ⟨CocycleRel A G, by
      constructor
      · intro a
        exact (rel a a).mpr ⟨fun _ => 0, by simp [defect]⟩
      · intro a b hab
        obtain ⟨f,hf⟩ := (rel a b).mp hab
        refine (rel b a).mpr ⟨fun x => -f x, fun x y => ?_⟩
        rw [← neg_sub, hf]; dsimp only [defect]; abel
      · intro a b d hab hbd
        obtain ⟨f,hf⟩ := (rel a b).mp hab
        obtain ⟨g,hg⟩ := (rel b d).mp hbd
        refine (rel a d).mpr ⟨fun x => f x + g x, fun x y => ?_⟩
        rw [← sub_add_sub_cancel (a.fn x y) (b.fn x y) (d.fn x y), hf, hg]
        dsimp only [defect]; abel⟩
  exact @Quotient.exact _ s c d h

lemma trivialClass (c : SymCocycle A G) :
    cls c = ext1Zero A G ↔ ∃ f : A.Carrier → G.Carrier, ∀ x y, c.fn x y = defect f x y := by
  let z : SymCocycle A G := ⟨fun _ _ => G.zero, fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  have e : cls c = cls z ↔ CocycleRel A G c z := ⟨exactRel c z, Quot.sound⟩
  change cls c = cls z ↔ _
  rw [e, rel]
  simp only [show ∀ x y, z.fn x y = 0 from fun _ _ => rfl, sub_zero]

lemma vanish (o : X) (e : Ext1Carrier (div0Grp X) G) : e = ext1Zero (div0Grp X) G := by
  induction e using Quot.ind with | _ c =>
  obtain ⟨s,h⟩ := splitD o c
  apply (trivialClass c).mpr
  let f : (div0Grp X).Carrier → G.Carrier := fun x => (s.toFun x).1
  refine ⟨fun x => -f x, fun x y => ?_⟩
  have m : f (x+y) = f x + f y + c.fn ((s.toFun x).2) ((s.toFun y).2) :=
    congrArg Prod.fst (s.map_add x y)
  change ∀ x, (s.toFun x).2 = x at h
  dsimp only [defect]
  rw [m, h, h]; abel

lemma cz (c : SymCocycle A G) (x : A.Carrier) : c.fn 0 x = 0 := by
  have h : c.fn 0 x + c.fn 0 (0+x) = c.fn 0 0 + c.fn (0+0) x := c.cocycle 0 0 x
  simpa [show c.fn 0 0 = 0 from c.norm_zero] using h

lemma ms (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x-y) = f.toFun x - f.toFun y := map_sub (bundled f) x y

lemma connect (i : AbHom A B) (q : AbHom B J) (ex : ShortExactSeq i q)
    (u : J.Carrier → B.Carrier) (hu : ∀ j, q.toFun (u j) = j)
    (hv : ∀ e : Ext1Carrier B G, e = ext1Zero B G) :
    ∃ δ : (homAbGrp A G).Carrier → Ext1Carrier J G,
      (∀ e, ∃ φ : AbHom A G, δ φ = e) ∧
      (∀ φ : AbHom A G, δ φ = ext1Zero J G ↔
        ∃ ψ : AbHom B G, ∀ a, ψ.toFun (i.toFun a) = φ.toFun a) := by
  let s := fun j => u j - u 0
  have hs (j) : q.toFun (s j) = j := by simp [s, ms, hu]
  have sz : s 0 = 0 := sub_self _
  have qi (a) : q.toFun (i.toFun a) = 0 := (ex.2.1 _).mpr ⟨a,rfl⟩
  have hr (b : B.Carrier) : ∃ a, i.toFun a = s (q.toFun b) - b :=
    (ex.2.1 _).mp (by rw [ms, hs, sub_self]; rfl)
  choose r hr using hr
  let t := fun x y => r (s x + s y)
  have ht (x y) : i.toFun (t x y) = s (x+y) - (s x + s y) := by
    simp only [t, hr, ma, hs]
  have rt (b d) : r (b+d) = r b + r d + t (q.toFun b) (q.toFun d) := by
    apply ex.1
    rw [hr, ma, ma, ma, hr, hr, ht]; abel
  let c : SymCocycle J A :=
    { fn := t
      cocycle := by
        intro x y z
        change t y z + t x (y+z) = t x y + t (x+y) z
        apply ex.1
        simp only [ma, ht, add_assoc]
        abel
      symm := by intro x y; simp only [t, add_comm (s x) (s y)]
      norm_zero := by
        change t 0 0 = 0
        apply ex.1
        simp [ht, sz, mz] }
  let D (φ : AbHom A G) : SymCocycle J G :=
    { fn := fun x y => φ.toFun (t x y)
      cocycle := by
        intro x y z
        rw [← φ.map_add, ← φ.map_add]
        exact congrArg φ.toFun (c.cocycle x y z)
      symm := fun x y => congrArg φ.toFun (c.symm x y)
      norm_zero := (congrArg φ.toFun c.norm_zero).trans (mz φ) }
  refine ⟨fun φ => cls (D φ), ?_, ?_⟩
  · intro e
    induction e using Quot.ind with | _ a =>
    obtain ⟨f,h⟩ := (trivialClass (ext1PullbackFun q a)).mp (hv _)
    have m (x y) : f (x+y) = f x + f y - a.fn (q.toFun x) (q.toFun y) := by
      change ∀ x y, a.fn (q.toFun x) (q.toFun y) = f x + f y - f (x+y) at h
      rw [h]; abel
    let φ : AbHom A G := ⟨fun x => f (i.toFun x), by
      intro x y
      change f (i.toFun (x+y)) = f (i.toFun x) + f (i.toFun y)
      rw [ma, m, qi, cz, sub_zero]⟩
    refine ⟨φ, Quot.sound ((rel (D φ) a).mpr ⟨fun x => -f (s x), fun x y => ?_⟩)⟩
    have l := m (i.toFun (t x y)) (s x + s y)
    rw [qi, cz, sub_zero, m (s x), hs, hs, ht, sub_add_cancel] at l
    change f (i.toFun (t x y)) - a.fn x y = -f (s x) + -f (s y) - -f (s (x+y))
    rw [ht, l]; abel
  · intro φ
    rw [trivialClass]
    constructor
    · rintro ⟨f,h⟩
      change ∀ x y, φ.toFun (t x y) = f x + f y - f (x+y) at h
      have fz : f 0 = 0 := by
        have z := h 0 0
        rw [show t 0 0 = 0 from c.norm_zero, mz] at z
        simpa using z.symm
      let ψ : AbHom B G := ⟨fun b => -φ.toFun (r b) - f (q.toFun b), by
        intro x y
        change -φ.toFun (r (x+y)) - f (q.toFun (x+y)) =
          -φ.toFun (r x) - f (q.toFun x) + (-φ.toFun (r y) - f (q.toFun y))
        rw [rt, ma, ma, ma, h]; abel⟩
      refine ⟨ψ, fun a => ?_⟩
      have ra : r (i.toFun a) = 0 - a := by
        apply ex.1
        rw [hr, qi, sz, ms, mz]
      change -φ.toFun (r (i.toFun a)) - f (q.toFun (i.toFun a)) = _
      rw [ra, qi, fz, ms, mz]; abel
    · rintro ⟨ψ,h⟩
      refine ⟨fun x => -ψ.toFun (s x), fun x y => ?_⟩
      change φ.toFun (t x y) = -ψ.toFun (s x) + -ψ.toFun (s y) - -ψ.toFun (s (x+y))
      rw [← h, ht, ms, ma]; abel

variable {U : AbGrp} {u : U.Carrier}

lemma semi (L : AHPair A U u) (h : InPic0 L) (x y) :
    L.semi (A.add x y) = U.add (L.semi x) (L.semi y) := by
  rw [L.semi_add, h, show halfMul U u 0 = U.zero from rfl, U.add_comm _ U.zero, U.zero_add]

lemma pic (hu : U.add u u = U.zero) (L : AHPair A U u) :
    IsPrimitive hu L ↔ InPic0 L := by
  constructor
  · intro h x y
    have e := h.1 (x,A.zero) (A.zero,y)
    dsimp only [ahPullback, ahAdd, addHom, fstHom, sndHom] at e
    rw [A.add_comm x A.zero, A.zero_add, A.zero_add] at e
    have l := L.form.add_left A.zero A.zero y
    have r := L.form.add_right x A.zero A.zero
    rw [A.zero_add] at l r
    omega
  · intro h
    constructor
    · intro x y
      dsimp only [ahPullback, ahAdd]
      rw [h, h, h]; rfl
    · intro x
      exact semi L h x.1 x.2

lemma hm (hu : U.add u u = U.zero) (a b : ℤ) :
    halfMul U u (a+b) = U.add (halfMul U u a) (halfMul U u b) := by
  unfold halfMul
  split_ifs <;> first | omega | exact hu.symm | exact (U.zero_add _).symm |
    exact (U.add_comm _ U.zero |>.trans (U.zero_add _)).symm

def det (x y : ℤ × ℤ) := x.1*y.2 - x.2*y.1
def quad (x : ℤ × ℤ) := x.1*x.2

def pol (hu : U.add u u = U.zero) : AHPair z2Lattice U u where
  form :=
    { eval := fun x y => det x y
      add_left := by
        suffices ∀ x y z : ℤ × ℤ, det (x+y) z = det x z + det y z from this
        intros; simp only [det, Prod.fst_add, Prod.snd_add]; ring
      add_right := by
        suffices ∀ x y z : ℤ × ℤ, det x (y+z) = det x y + det x z from this
        intros; simp only [det, Prod.fst_add, Prod.snd_add]; ring
      alt := by intro x; exact sub_eq_zero.mpr (mul_comm _ _) }
  semi x := halfMul U u (quad x)
  semi_add := by
    suffices ∀ x y : ℤ × ℤ, halfMul U u (quad (x+y)) =
      U.add (U.add (halfMul U u (quad x)) (halfMul U u (quad y))) (halfMul U u (det x y)) from this
    intro x y
    rw [← hm hu, ← hm hu, show quad (x+y) =
      quad x + quad y + det x y + 2*(x.2*y.1) by
        simp only [quad, det, Prod.fst_add, Prod.snd_add]; ring]
    unfold halfMul
    rw [show (quad x + quad y + det x y + 2*(x.2*y.1)) % 2 =
      (quad x + quad y + det x y) % 2 by omega]

def carry : SymCocycle z2AbGrp z2AbGrp where
  fn x y := (x && y)
  cocycle := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  symm := by intro x y; cases x <;> cases y <;> rfl
  norm_zero := rfl

lemma nonzero : cls carry ≠ ext1Zero z2AbGrp z2AbGrp := by
  intro e
  obtain ⟨f,h⟩ := (trivialClass carry).mp e
  have a := h false false
  have b := h true true
  change false = xor (xor (f false) (f false)) (f false) at a
  change true = xor (xor (f true) (f true)) (f false) at b
  cases h₁ : f false <;> cases h₂ : f true <;> rw [h₁] at a <;> rw [h₁,h₂] at b <;> contradiction

def parity : AbHom (div0Grp Bool) z2AbGrp := extendD false (G := z2AbGrp) id

lemma onto : IsSurjective parity := by
  intro b
  exact ⟨point false b, ep false (G := z2AbGrp) id rfl b⟩

lemma seq (c : SymCocycle A G) : ShortExactSeq (schreierIn c) (schreierProj c) := by
  refine ⟨fun x y h => congrArg Prod.fst h, ?_, fun x => ⟨(G.zero,x),rfl⟩⟩
  intro b
  exact ⟨fun h => ⟨b.1, Prod.ext rfl h.symm⟩, by rintro ⟨x,rfl⟩; rfl⟩

end BW
open BW

theorem OMA.solution : type_of% @OMA.S_mo_417721.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A U u hu
    refine ⟨pic hu, fun L h => ⟨⟨L.semi, semi L h⟩, fun _ => rfl⟩, ?_⟩
    intro φ
    let L : AHPair A U u :=
      { form := ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
        semi := φ.toFun
        semi_add := by
          intro x y
          change φ.toFun (A.add x y) = U.add (U.add (φ.toFun x) (φ.toFun y)) U.zero
          rw [φ.map_add, U.add_comm _ U.zero, U.zero_add] }
    exact ⟨L, (pic hu L).mpr (fun _ _ => rfl), fun _ => rfl,
      fun K h e => ⟨(pic hu K).mp h,e⟩⟩
  · intro U u hu
    have d (L : AHPair z2Lattice U u) (h : IsPrimitive hu L) : ellipticDeg L = 0 :=
      (pic hu L).mp h ((1 : ℤ),(0 : ℤ)) ((0 : ℤ),(1 : ℤ))
    exact ⟨d, pol hu, rfl, fun h => absurd (d _ h) (show (1 : ℤ) ≠ 0 by decide)⟩
  · intro X _ o G
    exact ⟨⟨isoD o⟩, vanish o, fun c => ⟨seq c, splitD o c⟩, fun _ _ _ => vanish o _⟩
  · intro X _ o P J G i q ex s hs
    exact connect i q ex s hs (vanish o)
  · refine ⟨parity, cls carry, onto, nonzero, vanish false _, ?_⟩
    rintro ⟨f,h⟩
    obtain ⟨a,ha⟩ := h (cls carry)
    obtain ⟨b,hb⟩ := h (ext1Zero _ _)
    exact nonzero (ha.symm.trans ((congrArg f ((vanish false a).trans (vanish false b).symm)).trans hb))
