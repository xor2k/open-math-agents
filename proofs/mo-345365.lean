import OMAStatements.S_mo_345365
import Mathlib

namespace Node345365

def L (K : Type) := K × K

variable {K : Type} [Field K]

def pair (x y : K) : L K := (x, y)
def re (x : L K) := (show K × K from x).1
def im (x : L K) := (show K × K from x).2

instance : Zero (L K) := ⟨pair 0 0⟩
instance : One (L K) := ⟨pair 1 0⟩
instance : Add (L K) := ⟨fun x y => pair (re x + re y) (im x + im y)⟩
instance : Neg (L K) := ⟨fun x => pair (-re x) (-im x)⟩
instance : Mul (L K) := ⟨fun x y =>
  pair (re x * re y + -(im x * im y)) (re x * im y + im x * re y)⟩

omit [Field K] in
lemma lext {x y : L K} (h : re x = re y) (g : im x = im y) : x = y :=
  Prod.ext h g

lemma parts (x y : L K) :
    re (x + y) = re x + re y ∧ im (x + y) = im x + im y ∧
    re (x * y) = re x * re y + -(im x * im y) ∧
    im (x * y) = re x * im y + im x * re y := ⟨rfl,rfl,rfl,rfl⟩

lemma negparts (x : L K) : re (-x) = -re x ∧ im (-x) = -im x := ⟨rfl,rfl⟩

lemma basic (K : Type) [Field K] :
    re (0 : L K) = 0 ∧ im (0 : L K) = 0 ∧
    re (1 : L K) = 1 ∧ im (1 : L K) = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

omit [Field K] in
lemma coords (a b : K) : re (pair a b) = a ∧ im (pair a b) = b := ⟨rfl,rfl⟩

instance : CommRing (L K) := by
  apply CommRing.ofMinimalAxioms
  all_goals intros; apply lext <;> simp only [basic, negparts, parts] <;> ring

instance : Nontrivial (L K) :=
  ⟨⟨1, 0, fun h => one_ne_zero (α := K) (congrArg re h)⟩⟩

abbrev Good (K : Type) [Field K] := Fact (∀ c : K, c * c + 1 ≠ 0)

variable [Good K]

lemma unitL (x : L K) (hx : x ≠ 0) : IsUnit x := by
  have hn : re x * re x + im x * im x ≠ 0 := by
    intro h
    by_cases b : im x = 0
    · simp [b] at h
      exact hx (lext h b)
    · apply (Fact.out (p := ∀ c : K, c * c + 1 ≠ 0)) (re x / im x)
      field_simp
      linear_combination h
  refine isUnit_iff_exists_inv.mpr ⟨pair (re x / (re x * re x + im x * im x))
    (-im x / (re x * re x + im x * im x)), ?_⟩
  have hn' : re x ^ 2 + im x ^ 2 ≠ 0 := by simpa [sq] using hn
  apply lext <;> simp only [basic, parts, coords, ← sq] <;> field_simp
  ring

instance : NoZeroDivisors (L K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    by_cases e : x = 0
    · exact Or.inl e
    · exact Or.inr ((unitL x e).mul_right_inj.mp (h.trans (mul_zero x).symm))

abbrev S (K : Type) := ℕ → L K

def C (x : L K) : S K := fun n => if n = 0 then x else 0
def T : S K := fun n => if n = 1 then 1 else 0
def accum (n : ℕ) (f : S K) : L K :=
  Nat.rec 0 (fun k a => a + f k) n
def conv (f g : S K) : S K := fun n =>
  accum (n+1) (fun k => f k * g (n-k))

omit [Good K] in
lemma conv0 (f g : S K) : conv f g 0 = f 0 * g 0 := zero_add _

omit [Good K] in
lemma convSum (f g : S K) (n : ℕ) :
    conv f g n = ∑ k ∈ Finset.range (n+1), f k * g (n-k) := by
  have aux (m : ℕ) (a : S K) : accum m a = ∑ k ∈ Finset.range m, a k := by
    induction m with
    | zero => simp [accum]
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl
  exact aux _ _

open PowerSeries in
omit [Good K] in
lemma coeffConv (f g : S K) (n : ℕ) :
    coeff n (mk f * mk g) = conv f g n := by
  rw [coeff_mul, convSum]
  simp only [coeff_mk]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) n

open PowerSeries in
lemma domain (f g : S K) (h : conv f g = 0) : f = 0 ∨ g = 0 := by
  have e : mk f * mk g = 0 := by
    ext n
    rw [coeffConv, h, map_zero]; rfl
  have aux (a : S K) (ha : mk a = 0) : a = 0 := by
    funext n
    rw [← coeff_mk n a, ha, map_zero]; rfl
  exact (mul_eq_zero.mp e).imp (aux f) (aux g)

open PowerSeries in
lemma inverse (f : S K) (hf : f 0 ≠ 0) : ∃ g, conv f g = C 1 := by
  have hu : IsUnit (mk f) := isUnit_iff_constantCoeff.mpr (unitL _ hf)
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨fun n => coeff n g, ?_⟩
  have e : mk (fun n => coeff n g) = g := by ext n; rw [coeff_mk]
  funext n
  rw [← coeffConv, e, hg, coeff_one]; rfl

omit [Good K] in
lemma c0 (x : L K) : C x 0 = x := rfl

omit [Good K] in
lemma tz : (T : S K) 0 = 0 := rfl

omit [Good K] in
lemma tne : (T : S K) ≠ 0 :=
  fun h => one_ne_zero (α := L K) (congrFun h 1)

lemma tcanc (f : S K) (h : conv T f = 0) : f = 0 :=
  (domain _ _ h).resolve_left tne

def Poly (f : S K) := ∃ N : ℕ, ∀ n, N ≤ n → f n = 0

section
omit [Good K]

lemma tzero (f : S K) : conv T f 0 = 0 := by
  rw [conv0,tz,zero_mul]

lemma tim (f : S K) : im (conv T f 0) = 0 := by
  rw [tzero]; rfl

lemma cp (x : L K) : Poly (C x) :=
  ⟨1, fun n h => if_neg (by omega)⟩

lemma tp : Poly (T : S K) :=
  ⟨2, fun n h => if_neg (by omega)⟩

lemma padd {f g : S K} (hf : Poly f) (hg : Poly g) : Poly (f + g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b, fun n h => by simp [ha n (by omega), hb n (by omega)]⟩

lemma pneg {f : S K} (hf : Poly f) : Poly (-f) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a, fun n h => by simp [ha n h]⟩

lemma pmul {f g : S K} (hf : Poly f) (hg : Poly g) : Poly (conv f g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b, fun n h => ?_⟩
  rw [convSum]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : a ≤ k
  · rw [ha k e, zero_mul]
  · rw [hb (n-k) (by omega), mul_zero]

lemma integral (f : S K) :
    ∃ a b : S K, (Poly f → Poly a ∧ Poly b) ∧ im (a 0) = 0 ∧ im (b 0) = 0 ∧
      conv f f + (conv a f + b) = 0 := by
  let a := C (pair (-(re (f 0) + re (f 0))) 0)
  refine ⟨a, -(conv f f + conv a f), fun h =>
    ⟨cp _, pneg (padd (pmul h h) (pmul (cp _) h))⟩, rfl, ?_, ?_⟩
  · simp only [Pi.neg_apply, Pi.add_apply, conv0, a, c0, negparts, parts, coords]
    ring
  · abel

end

omit [Good K] in
lemma realInv {x y : L K} (h : x * y = 1) (hx : im x = 0) : im y = 0 := by
  have hn : re x ≠ 0 := fun e => (left_ne_zero_of_mul_eq_one h) (lext e hx)
  have he := congrArg im h
  simp only [parts, basic, hx, zero_mul, add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hn

lemma localA (f : S K) (hf : im (f 0) = 0) (hn : f 0 ≠ 0) :
    ∃ g, im (g 0) = 0 ∧ conv f g = C 1 := by
  obtain ⟨g,hg⟩ := inverse f hn
  refine ⟨g, realInv ?_ hf, hg⟩
  rw [← conv0, hg, c0]

lemma maximal (f : S K) (hf : Poly f ∧ im (f 0) = 0)
    (hn : ¬ (Poly f ∧ f 0 = 0)) :
    ∃ g h : S K, (Poly g ∧ im (g 0) = 0) ∧ (Poly h ∧ h 0 = 0) ∧
      conv f g + h = C 1 := by
  obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp (unitL (f 0) (fun e => hn ⟨hf.1,e⟩))
  refine ⟨C x, C 1 + -(conv f (C x)), ⟨cp _, realInv hx hf.2⟩,
    ⟨padd (cp _) (pneg (pmul hf.1 (cp _))), ?_⟩, ?_⟩
  · simp [conv0, c0, hx]
  · abel

lemma unique (D P : S K → Prop) (dc : ∀ x, D (C x))
    (dm : ∀ f g, D f → D g → D (conv f g))
    (mul : ∀ f g, D f → D g → P g → P (conv f g))
    (agree : ∀ f, D f → im (f 0) = 0 → (P f ↔ f 0 = 0))
    (f : S K) (hf : D f) : P f ↔ f 0 = 0 := by
  constructor
  · intro hp
    by_contra hn
    obtain ⟨x,hx⟩ := isUnit_iff_exists_inv'.mp (unitL _ hn)
    have h : conv (C x) f 0 = 1 := by rw [conv0,c0,hx]
    have e := (agree _ (dm _ _ (dc x) hf) (by rw [h]; rfl)).mp (mul _ _ (dc x) hf hp)
    exact one_ne_zero (h.symm.trans e)
  · intro h
    exact (agree f hf (by rw [h]; rfl)).mpr h

section
omit [Good K]

def sep (z : L K × L K) :=
  (z.1 + z.2 * pair 0 1, z.1 + -(z.2 * pair 0 1))

def joinPair (p : L K × L K) :=
  (pair ((re p.1 + re p.2) / 2) ((im p.1 + im p.2) / 2),
   pair ((im p.1 - im p.2) / 2) ((re p.2 - re p.1) / 2))

set_option maxHeartbeats 800000 in
lemma splitIso (ht : (1 : K) + 1 ≠ 0) :
    (∀ z : L K × L K, joinPair (sep z) = z) ∧
    (∀ p : L K × L K, sep (joinPair p) = p) ∧
    (∀ x y : L K × L K, sep (x.1*y.1 + -(x.2*y.2), x.1*y.2 + x.2*y.1) =
      ((sep x).1 * (sep y).1, (sep x).2 * (sep y).2)) := by
  have hn : (2 : K) ≠ 0 := by rwa [one_add_one_eq_two] at ht
  refine ⟨?_, ?_, ?_⟩
  · intro z
    apply Prod.ext <;> apply lext <;>
      simp only [sep, joinPair, parts, coords, negparts] <;> field_simp <;> ring
  · intro p
    apply Prod.ext <;> apply lext <;>
      simp only [sep, joinPair, parts, coords, negparts] <;> field_simp <;> ring
  · intro x y
    apply Prod.ext <;> apply lext <;>
      simp only [sep, parts, coords, negparts] <;> ring

abbrev B (K : Type) := S K × S K
def times (p q : B K) : B K := (conv p.1 q.1, conv p.2 q.2)
def E : B K := (C 1, C 1)
def diag (p : B K) := p.1 0 = p.2 0
def M₁ (p : B K) := p.1 0 = 0
def M₂ (p : B K) := p.2 0 = 0
def both (p : B K) := M₁ p ∧ M₂ p

lemma integralB (p : B K) :
    ∃ a b, diag a ∧ diag b ∧ times p p + (times a p + b) = 0 := by
  let f := -(p.1 + p.2)
  refine ⟨(f,f), -(times p p + times (f,f) p), rfl, ?_, by abel⟩
  simp only [diag, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
    times, Pi.neg_apply, Pi.add_apply, conv0, f]
  ring

lemma distinct : ∃ p : B K, M₁ p ∧ ¬ M₂ p :=
  ⟨(0, C 1), rfl, one_ne_zero (α := L K)⟩

end

lemma localB (p : B K) (hp : diag p) (hn : ¬ both p) :
    ∃ q, diag q ∧ times p q = E := by
  have h : p.1 0 ≠ 0 := fun e => hn ⟨e, hp.symm.trans e⟩
  obtain ⟨f,hf⟩ := inverse p.1 h
  obtain ⟨g,hg⟩ := inverse p.2 (fun e => h (hp.trans e))
  refine ⟨(f,g), ?_, Prod.ext hf hg⟩
  change f 0 = g 0
  apply (unitL _ h).mul_right_inj.mp
  rw [← conv0, hf, hp, ← conv0, hg]

section
omit [Good K]

lemma cz (f : S K) : conv f 0 = 0 ∧ conv 0 f = 0 := by
  constructor <;> funext n <;> simp [convSum]

lemma classify (P : B K → Prop)
    (add : ∀ p q, P p → P q → P (p + q))
    (prime : ∀ p q, P (times p q) → P p ∨ P q)
    (agree : ∀ p, diag p → (P p ↔ both p)) :
    (∀ p, P p ↔ M₁ p) ∨ (∀ p, P p ↔ M₂ p) := by
  have d (f : S K) : P (f,f) ↔ f 0 = 0 := by
    simpa only [both, M₁, M₂, and_self] using agree (f,f) rfl
  by_cases h : ∀ g, P (0,g)
  · left
    rintro ⟨f,g⟩
    change P (f,g) ↔ f 0 = 0
    rw [← d]
    exact ⟨fun e => by simpa using add _ _ e (h (f-g)),
      fun e => by simpa using add _ _ e (h (g-f))⟩
  · push Not at h
    obtain ⟨g,hg⟩ := h
    have allF (f : S K) : P (f,0) := by
      apply Or.resolve_right (prime (f,0) (0,g) ?_) hg
      change P (conv f 0, conv 0 g)
      rw [(cz f).1, (cz g).2]
      exact (d 0).mpr rfl
    right
    rintro ⟨a,b⟩
    change P (a,b) ↔ b 0 = 0
    rw [← d]
    exact ⟨fun e => by simpa using add _ _ e (allF (b-a)),
      fun e => by simpa using add _ _ e (allF (a-b))⟩

lemma noSurj :
    ¬ ∃ φ : (S K → Prop) → B K → Prop, ∀ Q : B K → Prop,
      ((∀ p, Q p ↔ M₁ p) ∨ (∀ p, Q p ↔ M₂ p)) →
      ∃ P : S K → Prop, (∀ f, Poly f → (P f ↔ Poly f ∧ f 0 = 0)) ∧
        (∀ f, P f → Poly f) ∧ (∀ p, φ P p ↔ Q p) := by
  rintro ⟨φ,h⟩
  obtain ⟨P,hP,pP,eP⟩ := h M₁ (.inl fun _ => Iff.rfl)
  obtain ⟨Q,hQ,pQ,eQ⟩ := h M₂ (.inr fun _ => Iff.rfl)
  have he : P = Q := by
    funext f
    apply propext
    exact ⟨fun e => (hQ f (pP f e)).mpr ((hP f (pP f e)).mp e),
      fun e => (hP f (pQ f e)).mpr ((hQ f (pQ f e)).mp e)⟩
  subst Q
  obtain ⟨p,h₁,h₂⟩ := distinct (K := K)
  exact h₂ ((eQ p).mp ((eP p).mpr h₁))

end

lemma max₁ (p : B K) (h : ¬ M₁ p) :
    ∃ q r, M₁ r ∧ times p q + r = E := by
  obtain ⟨f,hf⟩ := inverse p.1 h
  exact ⟨(f,0), (0,C 1), rfl, Prod.ext (by simp [times, E, hf]) (by simp [times, E, cz])⟩

lemma max₂ (p : B K) (h : ¬ M₂ p) :
    ∃ q r, M₂ r ∧ times p q + r = E := by
  obtain ⟨f,hf⟩ := inverse p.2 h
  exact ⟨(0,f), (C 1,0), rfl, Prod.ext (by simp [times, E, cz]) (by simp [times, E, hf])⟩

lemma fiberPoly (P : S K → Prop)
    (mul : ∀ f g, Poly f → Poly g → P g → P (conv f g))
    (agree : ∀ f, Poly f ∧ im (f 0) = 0 → (P f ↔ Poly f ∧ f 0 = 0))
    (f : S K) (hf : Poly f) : P f ↔ Poly f ∧ f 0 = 0 := by
  have e := unique Poly P cp (fun _ _ => pmul) mul
    (fun g hg h => (agree g ⟨hg,h⟩).trans (and_iff_right hg)) f hf
  exact e.trans (and_iff_right hf).symm

lemma fiberHat (P : S K → Prop)
    (mul : ∀ f g, P g → P (conv f g))
    (agree : ∀ f, im (f 0) = 0 → (P f ↔ f 0 = 0))
    (f : S K) : P f ↔ f 0 = 0 :=
  unique (fun _ => True) P (fun _ => trivial) (fun _ _ _ _ => trivial)
    (fun a b _ _ => mul a b) (fun g _ => agree g) f trivial

end Node345365

open Node345365

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_345365.main := by
  constructor
  · intro K z o a m n i ha _ hz hn hm hc ho hd hi ht hs
    classical
    let : Zero K := ⟨z⟩
    let : One K := ⟨o⟩
    let : Add K := ⟨a⟩
    let : Mul K := ⟨m⟩
    let : Neg K := ⟨n⟩
    let : Inv K := ⟨fun x => if x = z then z else i x⟩
    have ne : o ≠ z := fun e => ht (by rw [e, hz])
    let : Field K := Field.ofMinimalAxioms K ha hz hn hm hc ho
      (fun x hx => by
        change m x (if x = z then z else i x) = o
        change x ≠ z at hx
        rw [if_neg hx, hc, hi x hx])
      (if_pos rfl) hd ⟨o,z,ne⟩
    let : Good K := ⟨hs⟩
    intros
    refine ⟨⟨?_, ?_, ?_, maximal (K := K), ?_⟩,
      ⟨localA (K := K), ?_, ?_, ?_⟩,
      ⟨⟨joinPair (K := K), splitIso (K := K) ht⟩,
        localB (K := K), integralB (K := K), ?_, ?_, max₁ (K := K),
        ?_, max₂ (K := K), distinct (K := K), ?_, noSurj (K := K)⟩⟩
    · exact fun f g _ _ => domain (K := K) f g
    · intro f hf
      obtain ⟨u,v,hp,hu,hv,e⟩ := integral (K := K) f
      exact ⟨u,v,⟨(hp hf).1,hu⟩,⟨(hp hf).2,hv⟩,e⟩
    · exact ⟨⟨tp (K := K),rfl⟩, tne (K := K), fun f hf =>
        ⟨pmul (K := K) (f := T) (g := f) tp hf, tim (K := K) f⟩⟩
    · exact fun P _ => fiberPoly (K := K) P
    · intro f
      obtain ⟨u,v,_,hu,hv,e⟩ := integral (K := K) f
      exact ⟨u,v,hu,hv,e⟩
    · exact ⟨rfl, tcanc (K := K), tim (K := K)⟩
    · exact fun P _ => fiberHat (K := K) P
    · refine ⟨rfl, ?_, ?_⟩
      · intro p h
        exact Prod.ext (tcanc (K := K) p.1 (congrArg Prod.fst h))
          (tcanc (K := K) p.2 (congrArg Prod.snd h))
      · intro p
        exact (tzero (K := K) p.1).trans (tzero (K := K) p.2).symm
    · exact fun p h => ⟨fun e => ⟨e,h.symm.trans e⟩, And.left⟩
    · exact fun p h => ⟨fun e => ⟨h.trans e,e⟩, And.right⟩
    · exact fun P add _ => classify (K := K) P add
  · refine ⟨Fin 3, 0, 1, (· + ·), (· * ·), Neg.neg, id, ?_⟩
    decide
