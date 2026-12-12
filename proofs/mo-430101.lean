import OMAStatements.S_mo_430101
import Mathlib

open OMA.S_mo_430101
namespace H430

abbrev M (R : Type) := R × R × R × R
abbrev Z := M ℤ
abbrev F := ZMod 2
abbrev B := M F
def mul {R : Type} [CommRing R] (x y : M R) : M R :=
  (x.1*y.1+x.2.1*y.2.2.1, x.1*y.2.1+x.2.1*y.2.2.2,
   x.2.2.1*y.1+x.2.2.2*y.2.2.1, x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
def det {R : Type} [CommRing R] (x : M R) := x.1*x.2.2.2-x.2.1*x.2.2.1
def adj {R : Type} [CommRing R] (x : M R) : M R :=
  (x.2.2.2,-x.2.1,-x.2.2.1,x.1)
def r (n : ℕ) (x : Z) : M (ZMod n) := (x.1,x.2.1,x.2.2.1,x.2.2.2)

lemma dm (x y : Z) : matDet (matMul x y) = matDet x * matDet y := by
  simp [matDet,matMul]; ring
lemma da (x : Z) : matDet (matAdj x) = matDet x := by
  simp [matDet,matAdj]; ring
lemma ass (x y z : Z) : matMul (matMul x y) z = matMul x (matMul y z) := by
  simp [matMul]; constructor <;> repeat' first | constructor | ring
lemma rm (n : ℕ) (x y : Z) : r n (matMul x y) = mul (r n x) (r n y) := by
  simp [r,matMul,mul]
lemma ra (n : ℕ) (x : Z) : r n (matAdj x) = adj (r n x) := by
  simp [r,matAdj,adj]
lemma rd (n : ℕ) (x : Z) : det (r n x) = (matDet x : ZMod n) := by
  simp [r,det,matDet]

inductive L | lo | up | th
open L
def G : L → Z → Prop
  | lo => inGamma0
  | up => inGammaUpper0
  | th => inGammaTheta
def D : L → ℕ → Z → Prop
  | lo => inDelta0
  | up => inDeltaUpper0
  | th => inDeltaTheta
def U : L → Z → Prop
  | lo => inDelta0Two
  | up => inDeltaUpper0Two
  | th => inDeltaThetaTwo
def u : L → Bool → Z
  | lo => repU2Gamma0
  | up => repU2GammaUpper0
  | th => repU2GammaTheta

abbrev P (l : L) (x : B) : Prop :=
  match l with
  | lo => x.2.2.1 = 0
  | up => x.2.1 = 0
  | th => x.1 = x.2.2.2 ∧ x.2.1 = x.2.2.1
abbrev Q (l : L) (x : B) : Prop :=
  match l with
  | lo => x.1 = 1 ∧ x.2.2.1 = 0
  | up => x.2.2.2 = 1 ∧ x.2.1 = 0
  | th => x.1 = x.2.2.1 ∧ x.2.1 = x.2.2.2 ∧ x.1+x.2.2.2 = 1

instance (l : L) (x : B) : Decidable (P l x) := by cases l <;> simp only [P] <;> infer_instance
instance (l : L) (x : B) : Decidable (Q l x) := by cases l <;> simp only [Q] <;> infer_instance

lemma e0 (x : ℤ) : x % 2 = 0 ↔ (x : F) = 0 := by
  simpa using (ZMod.intCast_eq_intCast_iff' x 0 2).symm
lemma e1 (x : ℤ) : x % 2 = 1 ↔ (x : F) = 1 := by
  simpa using (ZMod.intCast_eq_intCast_iff' x 1 2).symm
lemma ee (x y : ℤ) : x % 2 = y % 2 ↔ (x : F) = y :=
  (ZMod.intCast_eq_intCast_iff' x y 2).symm

lemma gu (l : L) (x : Z) : U l x ↔ matDet x = 2 ∧ Q l (r 2 x) := by
  cases l <;> simp only [U,inDelta0Two,inDeltaUpper0Two,inDeltaThetaTwo,
    Q,r,e0,e1,ee,Int.cast_add]
lemma gd (l : L) (p : ℕ) (x : Z) : D l p x ↔ matDet x = p ∧ P l (r 2 x) := by
  cases l <;> simp only [D,inDelta0,inDeltaUpper0,inDeltaTheta,P,r,e0,ee]
lemma gg (l : L) (x : Z) : G l x ↔ matDet x = 1 ∧ P l (r 2 x) := by
  cases l
  · simp only [G,inGamma0,inSL2Z,P,r,e0]
  · simp only [G,inGammaUpper0,inSL2Z,P,r,e0]
  simp only [G,inGammaTheta,inSL2Z,e0,e1]
  refine and_congr_right fun h => ?_
  have t : ∀ a : B, det a = 1 →
      (((a.1 = 1 ∧ a.2.1 = 0 ∧ a.2.2.1 = 0 ∧ a.2.2.2 = 1) ∨
       (a.1 = 0 ∧ a.2.1 = 1 ∧ a.2.2.1 = 1 ∧ a.2.2.2 = 0)) ↔ P th a) := by
    decide
  exact t (r 2 x) (by rw [rd,h,Int.cast_one])

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
lemma table (l : L) : ∀ a b : B, det a = 1 → P l a →
    (P l b → P l (mul a b) ∧ P l (mul b a)) ∧
    (Q l b → Q l (mul a b) ∧ Q l (mul b a)) := by
  cases l <;> decide

lemma one {l x} (h : G l x) : matDet x = 1 := ((gg l x).mp h).1
lemma unit {x : Z} (h : matDet x = 1) : det (r 2 x) = 1 := by rw [rd,h,Int.cast_one]
lemma groupL (l : L) : G l matId ∧
    (∀ x y, G l x → G l y → G l (matMul x y)) ∧ (∀ x, G l x → G l (matAdj x)) := by
  refine ⟨by rw [gg]; cases l <;> decide, ?_, ?_⟩
  · intro x y hx hy
    rw [gg,dm,one hx,one hy,rm]
    exact ⟨rfl,(table l _ _ (unit (one hx)) ((gg ..).mp hx).2).1 ((gg ..).mp hy).2 |>.1⟩
  · intro x hx
    rw [gg,da,ra]
    have t : ∀ a : B, P l a → P l (adj a) := by cases l <;> decide
    exact ⟨one hx,t _ ((gg ..).mp hx).2⟩

abbrev Closed (l : L) (d : Z → Prop) := ∀ g x, G l g → d x →
    d (matMul g x) ∧ d (matMul x g)
lemma cd (l p) : Closed l (D l p) := by
  intro g x h k
  rw [gd] at k
  rw [gd,gd,dm,dm,one h,one_mul,mul_one,rm,rm]
  have z := (table l _ _ (unit (one h)) ((gg ..).mp h).2).1 k.2
  exact ⟨⟨k.1,z.1⟩,k.1,z.2⟩
lemma cu (l) : Closed l (U l) := by
  intro g x h k
  rw [gu] at k
  rw [gu,gu,dm,dm,one h,one_mul,mul_one,rm,rm]
  have z := (table l _ _ (unit (one h)) ((gg ..).mp h).2).2 k.2
  exact ⟨⟨k.1,z.1⟩,k.1,z.2⟩

structure Link (l k : L) (s : Z) : Prop where
  sl : matDet s = 1
  g : ∀ x, G l x ↔ G k (matConj s x)
  d : ∀ p : ℕ, p % 2 = 1 → ∀ x, D l p x ↔ D k p (matConj s x)
  u : ∀ x, U l x ↔ U k (matConj s x)

lemma oddF {p : ℕ} (h : p % 2 = 1) : (p : F) = 1 := by
  have t := (e1 p).mp (by exact_mod_cast h)
  simpa using t

lemma link {l k s} (h : matDet s = 1)
    (a : ∀ x : B, det x = 1 → (P l x ↔ P k (mul (mul (r 2 s) x) (adj (r 2 s)))))
    (b : ∀ x : B, det x = 0 → (Q l x ↔ Q k (mul (mul (r 2 s) x) (adj (r 2 s))))) :
    Link l k s := by
  refine ⟨h,?_,?_,?_⟩
  · intro x
    simp only [gg,matConj,dm,da,h,one_mul,mul_one,rm,ra]
    exact and_congr_right fun t => a _ (unit t)
  · intro p o x
    simp only [gd,matConj,dm,da,h,one_mul,mul_one,rm,ra]
    exact and_congr_right fun t => a _ (by rw [rd,t,Int.cast_natCast,oddF o])
  · intro x
    simp only [gu,matConj,dm,da,h,one_mul,mul_one,rm,ra]
    exact and_congr_right fun t => b _ (by rw [rd,t]; decide)

lemma ls : Link lo up matS := link (by decide) (by decide) (by decide)
lemma lt : Link up th matT := link (by decide) (by decide) (by decide)
lemma lg : Link lo th matGTheta := link (by decide) (by decide) (by decide)

abbrev Index (l : L) (s t : Z) :=
  (∀ x, inSL2Z x → G l x ∨ G l (matMul x (matAdj s)) ∨ G l (matMul x (matAdj t))) ∧
  ¬ G l s ∧ ¬ G l t ∧ ¬ G l (matMul s (matAdj t))

lemma idx {l s t} (hs : matDet s = 1) (ht : matDet t = 1)
    (a : ∀ x : B, det x = 1 → P l x ∨ P l (mul x (adj (r 2 s))) ∨ P l (mul x (adj (r 2 t))))
    (b : ¬ P l (r 2 s) ∧ ¬ P l (r 2 t) ∧ ¬ P l (r 2 (matMul s (matAdj t)))) :
    Index l s t := by
  refine ⟨?_,fun h => b.1 ((gg ..).mp h).2,fun h => b.2.1 ((gg ..).mp h).2,
    fun h => b.2.2 ((gg ..).mp h).2⟩
  intro x hx
  unfold inSL2Z at hx
  simp only [gg,dm,da,hs,ht,hx,one_mul,true_and,rm,ra]
  exact a _ (unit hx)
lemma i0 : Index lo matS (matMul matS matT) := idx (by decide) (by decide) (by decide) (by decide)
lemma i1 : Index up matT matS := idx (by decide) (by decide) (by decide) (by decide)
lemma i2 : Index th matT matGTheta := idx (by decide) (by decide) (by decide) (by decide)

def sc (n : ℤ) (x : Z) : Z := (n*x.1,n*x.2.1,n*x.2.2.1,n*x.2.2.2)
lemma back (x y : Z) : matMul (matMul x y) (matAdj y) = sc (matDet y) x := by
  simp [matMul,matAdj,matDet,sc]; repeat' first | constructor | ring
lemma left (x y : Z) : matMul (matAdj x) (matMul x y) = sc (matDet x) y := by
  simp [matMul,matAdj,matDet,sc]; repeat' first | constructor | ring
lemma sc1 (x) : sc 1 x = x := by simp [sc]
lemma cancel {x y z : Z} (hz : matDet z ≠ 0) (h : matMul x z = matMul y z) : x = y := by
  have t := congrArg (fun w => matMul w (matAdj z)) h
  simp only [back,sc,Prod.mk.injEq,mul_right_inj' hz] at t
  exact Prod.ext t.1 (Prod.ext t.2.1 (Prod.ext t.2.2.1 t.2.2.2))

abbrev Fit (p : ℕ) (x y : Z) := r p (matMul x (matAdj y)) = (0,0,0,0)
lemma fits {p : ℕ} {y : Z} (h : matDet y = p) (x : Z) : Fit p (matMul x y) y := by
  unfold Fit
  rw [back,h]
  simp [r,sc]
lemma splitR {p : ℕ} {x y : Z} (h : matDet y = p) (hp : 0 < p) (t : Fit p x y) :
    ∃ g, x = matMul g y := by
  have div : ∀ a : Z, r p a = (0,0,0,0) → ∃ g, a = sc p g := by
    rintro ⟨a,b,c,d⟩ e
    simp only [r,Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd] at e
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,m,hm⟩ := e
    exact ⟨(i,j,k,m),by simp [sc,hi,hj,hk,hm]⟩
  obtain ⟨g,e⟩ := div _ t
  refine ⟨g,cancel (z := matAdj y) (by rw [da,h]; positivity) ?_⟩
  rw [e,back,h]

lemma strip {p : ℕ} {a x y : Z} (h : (matDet a : ZMod p) ≠ 0) [Fact p.Prime]
    (t : Fit p (matMul a x) y) : Fit p x y := by
  unfold Fit at *
  rw [ass] at t
  have e : r p (sc (matDet a) (matMul x (matAdj y))) = (0,0,0,0) := by
    rw [← left,rm,t]
    simp [mul]
  simpa [r,sc,h] using e


def w : L → ℤ
  | lo => 1
  | _ => 2
def finR : L → ℕ → ℕ → Z
  | lo => repTp0
  | _ => repTpEven
lemma fr (l p j) : finR l p j = ((1,w l * j,0,p) : Z) := by
  cases l <;> simp [finR,w,repTp0,repTpEven]
abbrev I (p : ℕ) := Option (Fin p)
def R (l : L) (p : ℕ) : I p → Z
  | none => repTpInf p
  | some i => finR l p i

lemma mem (l : L) {p : ℕ} (o : p % 2 = 1) (i : I p) : D l p (R l p i) := by
  rw [gd]
  cases i <;> cases l <;> simp [R,fr,repTpInf,matDet,P,r,w,oddF o,show (2 : F) = 0 by decide]

variable {p q : ℕ}
lemma prime (h : isPrimeNat p) : p.Prime := Nat.prime_def.mpr h

lemma weight (l : L) (h : isPrimeNat p) (o : p % 2 = 1) : (w l : ZMod p) ≠ 0 := by
  have ht : 2 < p := by have := h.1; omega
  have : Fact p.Prime := ⟨prime h⟩
  have t : (2 : ZMod p) ≠ 0 := by
    have e := ZMod.val_natCast_of_lt ht
    norm_num at e
    intro z
    simp [z] at e
  cases l <;> simp [w,t]

lemma slope {K : Type} [Field K] (a b c d k : K) (hk : k ≠ 0) (h : a*d-b*c = 0) :
    (a = 0 ∧ c = 0) ∨ ∃ j, b = a*(k*j) ∧ d = c*(k*j) := by
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · exact .inl ⟨ha,hc⟩
    have hb : b = 0 := by simpa [ha,hc] using h
    exact .inr ⟨d/(c*k),by simp [ha,hb],by field_simp⟩
  · exact .inr ⟨b/(a*k),by field_simp,by field_simp; linear_combination h⟩

lemma cover (l : L) (h : isPrimeNat p) (o : p % 2 = 1) {x : Z}
    (t : (matDet x : ZMod p) = 0) : ∃ i, Fit p x (R l p i) := by
  have : Fact p.Prime := ⟨prime h⟩
  rw [← rd] at t
  rcases slope _ _ _ _ _ (weight l h o) t with ⟨ha,hc⟩ | ⟨j,hb,hd⟩
  · exact ⟨none,by rw [Fit,rm,ra]; simp [mul,adj,R,repTpInf,r] at *; grind⟩
  · refine ⟨some ⟨j.val,j.val_lt⟩,?_⟩
    rw [Fit,rm,ra]
    simp [r] at hb hd
    simp [mul,adj,R,fr,r,hb,hd]

lemma uniqueR (l : L) (h : isPrimeNat p) (o : p % 2 = 1)
    {i j : I p} (e : Fit p (R l p i) (R l p j)) : i = j := by
  have : Fact p.Prime := ⟨prime h⟩
  rw [Fit,rm,ra] at e
  cases i <;> cases j <;> simp [R,fr,repTpInf,mul,adj,r] at e ⊢
  rename_i i j
  have z : (i.val : ZMod p) = j.val := by
    apply mul_left_cancel₀ (weight l h o)
    linear_combination e
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using
    congrArg ZMod.val z

abbrev Sep {A : Type} (f : A → Z) := ∀ i j g, f i = matMul g (f j) → i = j
abbrev Spans {A : Type} (l : L) (d : Z → Prop) (f : A → Z) :=
  ∀ x, d x → ∃ i g, G l g ∧ x = matMul g (f i)
structure Sys {A : Type} (l : L) (d : Z → Prop) (f : A → Z) : Prop where
  pos : ∀ i, 0 < matDet (f i)
  ok : ∀ i, d (f i)
  sep : Sep f
  span : Spans l d f

lemma dr (l : L) (o : p % 2 = 1) (i) : matDet (R l p i) = p :=
  ((gd ..).mp (mem l o i)).1

lemma factor (l : L) (h : isPrimeNat p) (o : p % 2 = 1) {x : Z} {n : ℤ}
    (d : matDet x = n * p) (t : P l (r 2 x)) :
    ∃ i g, matDet g = n ∧ P l (r 2 g) ∧ x = matMul g (R l p i) := by
  obtain ⟨i,hi⟩ := cover l h o (x := x) (by simp [d])
  obtain ⟨g,e⟩ := splitR (dr l o i) (prime h).pos hi
  subst x
  rw [dm,dr l o] at d
  have b : ∀ a c : B, det c = 1 → P l c → P l (mul a c) → P l a := by
    cases l <;> decide
  rw [rm] at t
  exact ⟨i,g,mul_right_cancel₀ (by exact_mod_cast (prime h).ne_zero) d,
    b _ _ (by rw [rd,dr l o,Int.cast_natCast,oddF o]) ((gd ..).mp (mem l o i)).2 t,rfl⟩

lemma sys (l) (h : isPrimeNat p) (o : p % 2 = 1) : Sys l (D l p) (R l p) := by
  refine ⟨fun i => by rw [dr l o]; exact_mod_cast (prime h).pos, mem l o,?_,?_⟩
  · intro i j g e
    exact uniqueR l h o (i := i) (j := j) (by rw [e]; exact fits (dr l o j) g)
  · intro x hx
    rw [gd] at hx
    obtain ⟨i,g,d,a,e⟩ := factor l h o (n := 1) (by rw [one_mul,hx.1]) hx.2
    exact ⟨i,g,(gg ..).mpr ⟨d,a⟩,e⟩

lemma du (l i) : matDet (u l i) = 2 := by cases l <;> cases i <;> decide
set_option maxHeartbeats 1500000 in
lemma su (l) : Sys l (U l) (u l) := by
  refine ⟨fun i => by rw [du]; decide,?_,?_,?_⟩
  · intro i; rw [gu]; cases l <;> cases i <;> decide
  · intro i j g e
    have t : ∀ a : B, r 2 (u l i) = mul a (r 2 (u l j)) → i = j := by
      cases l <;> cases i <;> cases j <;> decide
    exact t (r 2 g) (by rw [e,rm])
  · intro x hx
    rw [gu] at hx
    have a : ∀ c : B, det c = 0 → Q l c →
        ∃ i, mul c (adj (r 2 (u l i))) = (0,0,0,0) := by cases l <;> decide
    obtain ⟨i,hi⟩ := a (r 2 x) (by rw [rd,hx.1]; decide) hx.2
    obtain ⟨g,e⟩ := splitR (p := 2) (x := x) (du l i) (by decide)
      (by rw [Fit,rm,ra]; exact hi)
    subst x
    rw [dm,du,rm] at hx
    have b : ∀ y : B, det y = 1 → Q l (mul y (r 2 (u l i))) → P l y := by
      cases l <;> cases i <;> decide
    have d : matDet g = 1 := by omega
    exact ⟨i,g,(gg ..).mpr ⟨d,b _ (unit d) hx.2⟩,rfl⟩

lemma decomp (l) (h : isPrimeNat p) (o : p % 2 = 1) :
    (∀ j, j < p → D l p (finR l p j)) ∧ D l p (repTpInf p) ∧
    (∀ x, D l p x → (∃ g, G l g ∧ x = matMul g (repTpInf p)) ∨
      ∃ j, j < p ∧ ∃ g, G l g ∧ x = matMul g (finR l p j)) ∧
    (∀ i j, i < p → j < p → ∀ g, G l g →
      finR l p i = matMul g (finR l p j) → i = j) ∧
    (∀ j, j < p → ∀ g, G l g → finR l p j ≠ matMul g (repTpInf p)) := by
  have a := sys l h o
  refine ⟨fun j hj => a.ok (some ⟨j,hj⟩),a.ok none,?_,?_,?_⟩
  · intro x hx
    obtain ⟨_|i,g,t,e⟩ := a.span x hx
    · exact .inl ⟨g,t,e⟩
    · exact .inr ⟨i,i.isLt,g,t,e⟩
  · intro i j hi hj g _ e
    exact congrArg Fin.val (Option.some.inj (a.sep (some ⟨i,hi⟩) (some ⟨j,hj⟩) g e))
  · intro j hj g _ e
    cases a.sep (some ⟨j,hj⟩) none g e

lemma decU (l) : (∀ b, U l (u l b)) ∧ Spans l (U l) (u l) ∧
    (∀ g, G l g → u l false ≠ matMul g (u l true)) :=
  ⟨(su l).ok,(su l).span,fun g _ h => Bool.false_ne_true ((su l).sep _ _ g h)⟩

def pairR (l : L) (p q : ℕ) (i : I p × I q) := matMul (R l q i.2) (R l p i.1)
lemma pairs (l) (h : isPrimeNat p) (o : p % 2 = 1)
    (k : isPrimeNat q) (v : q % 2 = 1) (ne : p ≠ q) :
    Sys l (D l (p*q)) (pairR l p q) := by
  have a := sys l h o
  have b := sys l k v
  refine ⟨fun i => by rw [pairR,dm]; exact mul_pos (b.pos _) (a.pos _),?_,?_,?_⟩
  · intro i
    rw [gd,pairR,dm,dr l o,dr l v,Nat.cast_mul,mul_comm,rm]
    exact ⟨rfl,((table l _ _ (by rw [rd,dr l v,Int.cast_natCast,oddF v])
      ((gd ..).mp (b.ok i.2)).2).1 ((gd ..).mp (a.ok i.1)).2).1⟩
  · rintro ⟨i,j⟩ ⟨m,n⟩ g e
    change matMul (R l q j) (R l p i) = matMul g (matMul (R l q n) (R l p m)) at e
    rw [← ass] at e
    have : Fact p.Prime := ⟨prime h⟩
    have t : (matDet (R l q j) : ZMod p) ≠ 0 := by
      rw [dr l v,Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff,
        Nat.prime_dvd_prime_iff_eq (prime h) (prime k)]
      exact ne
    have z : i = m := uniqueR l h o (strip t (by rw [e]; exact fits (dr l o m) _))
    subst m
    exact Prod.ext rfl (b.sep j n g (cancel (a.pos i).ne' e))
  · intro x hx
    rw [gd,Nat.cast_mul,mul_comm] at hx
    obtain ⟨i,g,d,t,e⟩ := factor l h o hx.1 hx.2
    obtain ⟨j,y,s,rj⟩ := b.span g ((gd ..).mpr ⟨d,t⟩)
    exact ⟨(i,j),y,s,by rw [e,rj,ass]; rfl⟩

lemma slide {l k s} (h : Link l k s) {g} (t : G k g) :
    ∃ y, G l y ∧ matMul (matAdj s) g = matMul y (matAdj s) := by
  let y := matMul (matMul (matAdj s) g) s
  have e : matMul y (matAdj s) = matMul (matAdj s) g := by
    unfold y; rw [back,h.sl,sc1]
  refine ⟨y,(h.g _).mpr ?_,e.symm⟩
  rw [matConj,ass,e,← ass]
  have z : matMul (matMul s (matAdj s)) g = sc (matDet s) g := by
    simp [matMul,matAdj,matDet,sc]; repeat' first | constructor | ring
  rwa [z,h.sl,sc1]

section Acts
variable {V : Type} [AddCommMonoid V] {act : V → Z → V}
structure Laws (a : V → Z → V) : Prop where
  comp : ∀ f x y, 0 < matDet x → 0 < matDet y → a (a f x) y = a f (matMul x y)
  add : ∀ f g x, 0 < matDet x → a (f + g) x = a f x + a g x
  zero : ∀ x, 0 < matDet x → a 0 x = 0

abbrev Inv (a : V → Z → V) (l : L) (f : V) := ∀ g, G l g → a f g = f
variable {A C : Type} [Fintype A] [Fintype C] {l k : L} {s : Z}
def op (a : V → Z → V) (X : A → Z) (f : V) := ∑ i, a f (X i)
lemma gp {g} (h : G l g) : 0 < matDet g := by rw [one h]; decide

variable (H : Laws act)
include H

lemma mapOp (X : A → Z) (px : ∀ i, 0 < matDet (X i)) (f : V) {g} (hg : 0 < matDet g) :
    act (op act X f) g = op act (fun i => matMul (X i) g) f := by
  let a : V →+ V := ⟨⟨fun x => act x g,H.zero g hg⟩,fun x y => H.add x y g hg⟩
  change a (∑ i, act f (X i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => H.comp f _ _ (px i) hg

lemma compareOp {X : A → Z} {Y : C → Z} {f : V} (hf : Inv act l f)
    (card : Fintype.card A = Fintype.card C)
    (hx : Sep X) (hy : ∀ i, 0 < matDet (Y i))
    (h : ∀ i, ∃ j g, G l g ∧ X i = matMul g (Y j)) :
    op act X f = op act Y f := by
  choose m g t e using h
  have inj : Function.Injective m := by
    intro i j ij
    apply hx i j (matMul (g i) (matAdj (g j)))
    rw [e j,ass,left,one (t j),sc1,e i,ij]
  let b := Equiv.ofBijective m ((Fintype.bijective_iff_injective_and_card m).mpr ⟨inj,card⟩)
  apply Fintype.sum_equiv b
  intro i
  change act f (X i) = act f (Y (m i))
  rw [e,← H.comp _ _ _ (gp (t i)) (hy _),hf _ (t i)]

variable {d d' : Z → Prop} {X Y : A → Z}
lemma preserve (a : Sys l d X) (c : Closed l d) (f : V) (hf : Inv act l f) :
    Inv act l (op act X f) := by
  intro g hg
  rw [mapOp H X a.pos f (gp hg)]
  exact compareOp H hf rfl (fun i j y e =>
    a.sep i j y (cancel (gp hg).ne' (e.trans (ass _ _ _).symm))) a.pos
    (fun i => a.span _ (c g _ hg (a.ok i)).2)

lemma transfer (h : Link l k s) {f : V} (hf : Inv act l f) :
    Inv act k (act f (matAdj s)) := by
  intro g hg
  obtain ⟨y,hy,e⟩ := slide h hg
  have z : 0 < matDet (matAdj s) := by rw [da,h.sl]; decide
  rw [H.comp _ _ _ z (gp hg),e,← H.comp _ _ _ (gp hy) z,hf _ hy]

lemma intertwine (h : Link l k s) (a : Sys l d X) (b : Sys k d' Y)
    (c : ∀ x, d x ↔ d' (matConj s x)) {f : V} (hf : Inv act l f) :
    op act Y (act f (matAdj s)) = act (op act X f) (matAdj s) := by
  have z : 0 < matDet (matAdj s) := by rw [da,h.sl]; decide
  rw [mapOp H X a.pos f z]
  have eq : op act Y (act f (matAdj s)) = op act (fun i => matMul (matAdj s) (Y i)) f :=
    Finset.sum_congr rfl fun i _ => H.comp _ _ _ z (b.pos i)
  rw [eq]
  symm
  refine compareOp H hf rfl (fun i j y e =>
    a.sep i j y (cancel z.ne' (e.trans (ass _ _ _).symm)))
    (fun i => by rw [dm]; exact mul_pos z (b.pos i)) ?_
  intro i
  obtain ⟨j,g,t,e⟩ := b.span _ ((c _).mp (a.ok i))
  obtain ⟨y,hy,u'⟩ := slide h t
  refine ⟨j,y,hy,?_⟩
  rw [← ass,← u',ass,← e,matConj,ass,left,h.sl,sc1]

lemma composed (l) (h : isPrimeNat p) (o : p % 2 = 1) (k : isPrimeNat q)
    (v : q % 2 = 1) (f : V) :
    op act (R l p) (op act (R l q) f) = op act (pairR l p q) f := by
  unfold op
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ =>
    mapOp H _ (sys l k v).pos f ((sys l h o).pos i)

def T (a : V → Z → V) (l : L) (p : ℕ) (f : V) :=
  sumNat 0 (· + ·) p (fun j => a f (finR l p j)) + a f (repTpInf p)
def W (a : V → Z → V) (l : L) (f : V) := a f (u l false) + a f (u l true)

omit H in
lemma tOp (l p) (f : V) : T act l p f = op act (R l p) f := by
  have z (n : ℕ) (b : ℕ → V) : sumNat 0 (· + ·) n b = ∑ i ∈ Finset.range n, b i := by
    induction n with
    | zero => simp [sumNat]
    | succ n ih => rw [sumNat,ih,Finset.sum_range_succ]
  rw [T,op,Fintype.sum_option,add_comm,z,← Fin.sum_univ_eq_sum_range]
  rfl
omit H in
lemma wOp (l) (f : V) : W act l f = op act (u l) f := by
  simp [W,op,add_comm]

lemma invT (l) (h : isPrimeNat p) (o : p % 2 = 1) (f : V) (hf : Inv act l f) :
    Inv act l (T act l p f) := by
  rw [tOp]; exact preserve H (sys l h o) (cd l p) f hf
lemma invW (l) (f : V) (hf : Inv act l f) : Inv act l (W act l f) := by
  rw [wOp]; exact preserve H (su l) (cu l) f hf
lemma linkT (a : Link l k s) {f : V} (hf : Inv act l f) (p) (h : isPrimeNat p)
    (o : p % 2 = 1) :
    T act k p (act f (matAdj s)) = act (T act l p f) (matAdj s) := by
  rw [tOp,tOp]; exact intertwine H a (sys l h o) (sys k h o) (a.d p o) hf
lemma linkW (a : Link l k s) {f : V} (hf : Inv act l f) :
    W act k (act f (matAdj s)) = act (W act l f) (matAdj s) := by
  rw [wOp,wOp]; exact intertwine H a (su l) (su k) a.u hf

lemma commT (l) (h : isPrimeNat p) (o : p % 2 = 1) (k : isPrimeNat q)
    (v : q % 2 = 1) (ne : p ≠ q) (f : V) (hf : Inv act l f) :
    T act l p (T act l q f) = T act l q (T act l p f) := by
  simp only [tOp]
  rw [composed H l h o k v,composed H l k v h o]
  have a := pairs l h o k v ne
  have b := pairs l k v h o ne.symm
  exact compareOp H hf (by rw [Fintype.card_prod,Fintype.card_prod,mul_comm])
    a.sep b.pos (fun i => b.span _ (by rw [mul_comm q p]; exact a.ok i))
end Acts
end H430

open H430 H430.L

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_430101.main := by
  refine ⟨⟨groupL lo,groupL up,groupL th,ls.g,lt.g,lg.g,i0,i1,i2⟩,?_,
    ⟨ls.u,lt.u,lg.u,cu lo,cu up,cu th,decU lo,decU up,decU th⟩,?_⟩
  · intro p h o
    exact ⟨ls.d p o,lt.d p o,lg.d p o,cd lo p,cd up p,cd th p,
      decomp lo h o,decomp up h o,decomp th h o⟩
  intro V z add act ha hc hz hm hd he
  let : Zero V := ⟨z⟩
  let : Add V := ⟨add⟩
  let : AddCommMonoid V :=
    { add := add
      zero := z
      add_assoc := ha
      add_comm := hc
      zero_add := hz
      add_zero := fun x => (hc x z).trans (hz x)
      nsmul := nsmulRec }
  have H : Laws act := ⟨hm,hd,he⟩
  refine ⟨⟨?_,invW H lo,invW H up,invW H th⟩,⟨?_,?_⟩,?_⟩
  · intro p h o
    exact ⟨invT H lo h o,invT H up h o,invT H th h o⟩
  · intro f hf
    exact ⟨transfer H ls hf,transfer H lg hf,
      fun p h o => ⟨linkT H ls hf p h o,linkT H lg hf p h o⟩,
      linkW H ls hf,linkW H lg hf⟩
  · intro f hf
    exact ⟨transfer H lt hf,linkT H lt hf,linkW H lt hf⟩
  · intro p q h o k v ne
    exact ⟨commT H lo h o k v ne,commT H up h o k v ne,commT H th h o k v ne⟩
