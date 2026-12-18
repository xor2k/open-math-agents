import OMAStatements.S_mo_361572
import Mathlib

open OMA.S_mo_361572
namespace TorusProof

local instance (G : Grp) : Group G.G :=
  letI : Mul G.G := ⟨G.mul⟩
  letI : Inv G.G := ⟨G.inv⟩
  letI : One G.G := ⟨G.one⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

local instance (R : CommRingData) : CommRing R.R :=
  letI : Add R.R := ⟨R.add⟩
  letI : Neg R.R := ⟨R.neg⟩
  letI : Zero R.R := ⟨R.zero⟩
  letI : Mul R.R := ⟨R.mul⟩
  letI : One R.R := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
    R.mul_assoc R.one_mul (mul_comm := R.mul_comm) (left_distrib := R.left_distrib)

lemma zp (G : Grp) (g : G.G) (k : ℤ) : G.zpow g k = g ^ k := by
  have hn (n : ℕ) : G.npow g n = g ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change g * G.npow g n = _
      rw [ih, pow_succ']
  cases k with
  | ofNat n => exact (hn n).trans (zpow_natCast g n).symm
  | negSucc n =>
    change (G.npow g (n+1))⁻¹ = g ^ (-(↑(n+1) : ℤ))
    rw [hn, zpow_neg, zpow_natCast]

variable {H : Grp}

def letter (f : Gen2 → H.G) (s : SignedGen2) : H.G :=
  if s.2 then f s.1 else (f s.1)⁻¹

def ev (f : Gen2 → H.G) : List SignedGen2 → H.G
  | [] => 1
  | s :: w => letter f s * ev f w

lemma evAct (f : Gen2 → H.G) (w : List SignedGen2) (v : ReducedWord2) :
    ev f (actRawWord w v).word = ev f w * ev f v.word := by
  have step (s : SignedGen2) (l : List SignedGen2) :
      ev f (reduceCons s l) = letter f s * ev f l := by
    cases l with
    | nil => rfl
    | cons t l =>
      simp only [reduceCons]
      split
      · rename_i h
        have e : s = invertGen t := by simpa using h
        subst s
        rcases t with ⟨g,b⟩
        cases b <;> simp [ev, letter, invertGen]
      · rfl
  induction w with
  | nil => exact (one_mul _).symm
  | cons s w ih =>
    change ev f (reduceCons s (actRawWord w v).word) = _
    rw [step, ih, ev, mul_assoc]

def wordHom (f : Gen2 → H.G) : FreeGroup2.G →* H.G where
  toFun w := ev f w.word
  map_one' := rfl
  map_mul' u v := evAct f u.word v

variable {R : CommRingData}

def D (u : UnitElem R) : (SL2Grp R).G := diagMat R u

def J (R : CommRingData) : (SL2Grp R).G :=
  (⟨0, 1, -1, 0, by
    change (0 : R.R) * 0 + -(1 * -1) = 1
    simp⟩ : SL2Mat R)

lemma flipD (u : UnitElem R) : SemiconjBy (J R) (D u) (D u)⁻¹ := by
  change sl2Mul R (J R) (D u) = sl2Mul R (sl2Inv R (D u)) (J R)
  have z : R.zero = 0 := rfl
  have m : R.mul = (· * ·) := rfl
  have a : R.add = (· + ·) := rfl
  have n : R.neg = Neg.neg := rfl
  simp [J, D, sl2Mul, sl2Inv, diagMat, z, m, a, n]

lemma dc (u v : UnitElem R) : Commute (D u) (D v) := by
  change sl2Mul R (D u) (D v) = sl2Mul R (D v) (D u)
  have z : R.zero = 0 := rfl
  have m : R.mul = (· * ·) := rfl
  have a : R.add = (· + ·) := rfl
  simp [D, sl2Mul, diagMat, z, m, a, mul_comm]

lemma square (u x : UnitElem R) (h : R.mul u.val u.val = x.val) :
    D u * D u = D x := by
  change u.val * u.val = x.val at h
  have hu : u.val * u.inv = 1 := u.mul_inv
  have hx : x.val * x.inv = 1 := x.mul_inv
  have hi : u.inv * u.inv = x.inv := by
    calc
      _ = (u.val * u.inv) * (u.val * u.inv) * x.inv := by
        rw [← h] at hx
        calc
          _ = (u.val * u.val * x.inv) * (u.inv * u.inv) := by rw [hx, one_mul]
          _ = _ := by ring
      _ = _ := by rw [hu, one_mul, one_mul]
  change sl2Mul R (D u) (D u) = diagMat R x
  have z : R.zero = 0 := rfl
  have m : R.mul = (· * ·) := rfl
  have a : R.add = (· + ·) := rfl
  simp [D, sl2Mul, diagMat, z, m, a, h, hi]

def W : TorusBundleOverPuncturedTorus :=
  ⟨sl2IntOne, ⟨-1,0,0,-1, by decide⟩, rfl⟩

def images (u : UnitElem R) : Gen2 → (SL2Grp R).G
  | .a => D u
  | .b => J R

def fiber (y z : UnitElem R) (v : ℤ × ℤ) : (SL2Grp R).G :=
  D y ^ v.1 * D z ^ v.2

lemma compat (u y z : UnitElem R) (w : List SignedGen2) (v : ℤ × ℤ) :
    SemiconjBy (ev (images u) w) (fiber y z v)
      (fiber y z (sl2IntAct (monodromyWord W w) v)) := by
  have ha (p : ℤ × ℤ) : Commute (D u) (fiber y z p) :=
    ((dc u y).zpow_right _).mul_right ((dc u z).zpow_right _)
  have hb (p : ℤ × ℤ) : SemiconjBy (J R) (fiber y z p) (fiber y z (-p.1,-p.2)) := by
    simp only [fiber, zpow_neg, ← inv_zpow]
    exact ((flipD y).zpow_right _).mul_right ((flipD z).zpow_right _)
  induction w with
  | nil =>
    simp [monodromyWord, sl2IntAct, sl2IntOne, ev, SemiconjBy]
  | cons s w ih =>
    rw [ev]
    refine SemiconjBy.mul_left ?_ ih
    let p := sl2IntAct (monodromyWord W w) v
    have idAct (M : SL2IntMat) :
        sl2IntAct (sl2IntMul W.Ma M) v = sl2IntAct M v := by
      simp [W, sl2IntOne, sl2IntMul, sl2IntAct]
    have negAct (M : SL2IntMat) :
        sl2IntAct (sl2IntMul W.Mb M) v = (-(sl2IntAct M v).1, -(sl2IntAct M v).2) := by
      simp [W, sl2IntMul, sl2IntAct, add_comm]
    rcases s with ⟨g,b⟩
    cases g <;> cases b <;>
      simp only [monodromyWord, show sl2IntInv W.Ma = W.Ma from rfl,
        show sl2IntInv W.Mb = W.Mb from rfl, idAct, negAct]
    · exact (ha p).inv_left
    · exact ha p
    · have h := (hb (-p.1,-p.2)).inv_symm_left
      simp only [neg_neg, Prod.mk.eta] at h
      exact h
    · exact hb p

def extRep (u y z : UnitElem R) : GrpHom (pi1W W) (SL2Grp R) where
  toFun t := fiber y z t.1 * wordHom (images u) t.2
  map_mul := by
    rintro ⟨v,w⟩ ⟨p,q⟩
    let F := wordHom (images u)
    let t := sl2IntAct (monodromyWord W w.word) p
    have hc : F w * fiber y z p = fiber y z t * F w := compat u y z w.word p
    have hf : fiber y z (v.1+t.1,v.2+t.2) = fiber y z v * fiber y z t := by
      simp only [fiber, zpow_add]
      rw [mul_assoc, ← mul_assoc (D y ^ t.1), ((dc y z).zpow_zpow t.1 v.2).eq]
      simp only [mul_assoc]
    change fiber y z (v.1+t.1,v.2+t.2) * F (w*q) =
      fiber y z v * F w * (fiber y z p * F q)
    rw [hf, map_mul, mul_assoc (fiber y z v) (F w), ← mul_assoc (F w), hc]
    simp only [mul_assoc]

lemma onLoop (u x : UnitElem R) (h : R.mul u.val u.val = x.val) :
    wordHom (images u) boundaryLoopF2 = D x := by
  let F := wordHom (images u)
  change F (genA * genB * (genA⁻¹ * genB⁻¹)) = _
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  have fa : F genA = D u := mul_one _
  have fb : F genB = J R := mul_one _
  have he : J R * (D u)⁻¹ = D u * J R := by
    simpa only [SemiconjBy, inv_inv] using (flipD u).inv_right
  rw [fa, fb, mul_assoc, ← mul_assoc (J R), he, mul_inv_cancel_right, square u x h]

lemma extend (x y z u : UnitElem R) (h : R.mul u.val u.val = x.val) (v : Z3Grp.G) :
    (extRep u y z).toFun ((boundaryIncl W).toFun v) = (diagT3Rep R x y z).toFun v := by
  rcases v with ⟨i,j,k⟩
  change D y ^ j * D z ^ k * wordHom (images u) (FreeGroup2.zpow boundaryLoopF2 i) =
    (SL2Grp R).zpow (D x) i * (SL2Grp R).zpow (D y) j * (SL2Grp R).zpow (D z) k
  rw [zp, map_zpow, onLoop u x h, zp, zp, zp, mul_assoc (D x ^ i)]
  exact (((dc x y).zpow_zpow i j).mul_right ((dc x z).zpow_zpow i k)).symm.eq

lemma noncomm (u y z : UnitElem R) (h : u.val ≠ u.inv) :
    let f := (extRep u y z).toFun
    f ((0,0),genA) * f ((0,0),genB) ≠ f ((0,0),genB) * f ((0,0),genA) := by
  have hh (g : Gen2) : fiber y z (0,0) * ev (images u) [(g,true)] = images u g := by
    simp [fiber, ev, letter]
  change (fiber y z (0,0) * ev (images u) [(.a,true)]) *
    (fiber y z (0,0) * ev (images u) [(.b,true)]) ≠
    (fiber y z (0,0) * ev (images u) [(.b,true)]) *
    (fiber y z (0,0) * ev (images u) [(.a,true)])
  rw [hh, hh]
  intro e
  have t : D u * J R = (D u)⁻¹ * J R := e.trans (flipD u)
  have e' : D u = (D u)⁻¹ := mul_right_cancel t
  exact h (congrArg (SL2Mat.a (R := R)) e')

lemma ab (A : Grp) (ha : isAbelian A) (f : GrpHom (pi1W W) A) :
    f.toFun ((boundaryIncl W).toFun z3e1) = A.one := by
  let G := pi1W W
  let a : G.G := ((0,0),genA)
  let b : G.G := ((0,0),genB)
  have he : f.toFun G.one = (1 : A.G) := by
    have e := f.map_mul G.one G.one
    rw [G.one_mul] at e
    exact mul_left_cancel ((mul_one (f.toFun G.one)).trans e).symm
  change f.toFun (G.mul (G.mul a b) (G.mul (G.inv a) (G.inv b))) = _
  rw [f.map_mul, f.map_mul a b, ha (f.toFun a) (f.toFun b), ← f.map_mul, ← f.map_mul]
  change f.toFun (b * a * (a⁻¹ * b⁻¹)) = _
  rw [← mul_assoc, mul_inv_cancel_right, mul_inv_cancel]
  exact he

lemma vanish {G A : Grp} (f : GrpHom G A) (ω : AltTrilinearForm A)
    (a b c : G.G) (h : isBarBoundary3 G (t3Cycle G a b c)) :
    ω.eval (f.toFun a) (f.toFun b) (f.toFun c) = 0 := by
  let φ : G.G × G.G × G.G → ℤ := fun t =>
    ω.eval (f.toFun t.1) (f.toFun t.2.1) (f.toFun t.2.2)
  have zero (d : BarChain4 G) : evalChain3Fn φ (barBoundary4 G d) = 0 := by
    induction d with
    | nil => rfl
    | cons t d ih =>
      rcases t with ⟨n,w,x,y,z⟩
      simp only [barBoundary4, barBoundary4Gen, List.cons_append, List.nil_append,
        evalChain3Fn, ih]
      simp only [φ, f.map_mul, ω.add_left, ω.add_mid, ω.add_right]
      ring
  have s (x y z : A.G) : ω.eval x y z + ω.eval y x z = 0 := by
    have e := ω.alt_12 (A.mul x y) z
    rw [ω.add_left, ω.add_mid, ω.add_mid, ω.alt_12, ω.alt_12] at e
    omega
  have t (x y z : A.G) : ω.eval x y z + ω.eval x z y = 0 := by
    have e := ω.alt_23 x (A.mul y z)
    rw [ω.add_mid, ω.add_right, ω.add_right, ω.alt_23, ω.alt_23] at e
    omega
  obtain ⟨d,hd⟩ := h
  have e := (hd φ).trans (zero d)
  simp only [t3Cycle, evalChain3Fn, φ, one_mul, neg_mul] at e
  generalize f.toFun a = x, f.toFun b = y, f.toFun c = z at e ⊢
  have := s x y z
  have := t x y z
  have := s x z y
  have := t y x z
  have := s y z x
  omega

def volume : AltTrilinearForm Z3Grp where
  eval a b c := a.1 * (b.2.1*c.2.2 - b.2.2*c.2.1) -
    a.2.1 * (b.1*c.2.2 - b.2.2*c.1) + a.2.2 * (b.1*c.2.1 - b.2.1*c.1)
  add_left := by intros; dsimp [Z3Grp]; ring
  add_mid := by intros; dsimp [Z3Grp]; ring
  add_right := by intros; dsimp [Z3Grp]; ring
  alt_12 := by intros; ring
  alt_23 := by intros; ring
  alt_13 := by intros; ring

end TorusProof

open TorusProof

theorem OMA.solution : type_of% @OMA.S_mo_361572.main := by
  refine ⟨⟨W, ?_, ab⟩, ?_, ?_, volume, rfl⟩
  · intro R x y z u h
    exact ⟨extRep u y z, extend x y z u h, noncomm u y z⟩
  · intro G ι h A _ f ω
    exact vanish f ω _ _ _ h
  · rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    exact Prod.ext (Int.add_comm a d) (Prod.ext (Int.add_comm b e) (Int.add_comm c f))
