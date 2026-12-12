import OMAStatements.S_mo_433548
import Mathlib
open OMA.S_mo_433548
namespace Polygon

variable {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]
lemma uniq {n : ℕ} {c s d t : F} (h : ArchimedesPair n c s) (k : ArchimedesPair n d t) :
    c = d ∧ s = t := by
  induction n generalizing c s d t with
  | zero => simp [ArchimedesPair] at *; grind
  | succ n ih =>
    rw [ArchimedesPair] at h k
    obtain ⟨a,b,p,u,v,w,z⟩ := h
    obtain ⟨e,f,q,i,j,l,m⟩ := k
    obtain ⟨rfl,rfl⟩ := ih p q
    constructor <;> nlinarith

lemma pairs (E : IsEuclideanField F) (n : ℕ) :
    ∃ c s : F, ArchimedesPair n c s ∧ c*c+s*s=1 ∧ 0 ≤ c ∧ 0 < s ∧ c < 1 ∧
      (1 ≤ n → 0 < c) := by
  induction n with
  | zero => exact ⟨0,1,by norm_num [ArchimedesPair]⟩
  | succ n ih =>
    obtain ⟨a,b,h,_,p,_,q,_⟩ := ih
    obtain ⟨c,hc⟩ := E ((1+a)/2) (by linarith)
    obtain ⟨s,hs⟩ := E ((1-a)/2) (by linarith)
    have u : 0 < |c| := abs_pos.mpr (by intro e; rw [e] at hc; linarith)
    have v : 0 < |s| := abs_pos.mpr (by intro e; rw [e] at hs; linarith)
    have ac : |c| * |c| = (1+a)/2 := by rw [← abs_mul,hc,abs_of_pos (by linarith)]
    have as' : |s| * |s| = (1-a)/2 := by rw [← abs_mul,hs,abs_of_pos (by linarith)]
    exact ⟨|c|,|s|,by rw [ArchimedesPair]; exact ⟨a,b,h,u,v,ac,as'⟩,
      by linarith,u.le,v,by nlinarith,fun _ => u⟩

structure Seq (F : Type*) [Field F] [LinearOrder F] [IsOrderedRing F] where
  c : ℕ → F
  s : ℕ → F
  spec : ∀ n, ArchimedesPair n (c n) (s n) ∧ c n*c n+s n*s n=1 ∧
    0 ≤ c n ∧ 0 < s n ∧ c n < 1 ∧ (1 ≤ n → 0 < c n)

lemma build (E : IsEuclideanField F) : Nonempty (Seq F) := by
  choose c s h using pairs E
  exact ⟨⟨c,s,h⟩⟩

namespace Seq
variable (P : Seq F)
def A (n : ℕ) := 2^(n+2)*P.s n
def B (n : ℕ) := 2^(n+2)*(P.s n / P.c n)
lemma ia {n} (h : 1 ≤ n) : IsInscribedPerimeter n (P.A n) :=
  ⟨h,_,_,(P.spec n).1,rfl⟩
lemma ib {n} (h : 1 ≤ n) : IsCircumscribedPerimeter n (P.B n) :=
  ⟨h,_,_,(P.spec n).1,rfl⟩
lemma ea {n a} (h : IsInscribedPerimeter n a) : a = P.A n := by
  obtain ⟨_,c,s,h,rfl⟩ := h
  rw [(uniq h (P.spec n).1).2]; rfl
lemma eb {n b} (h : IsCircumscribedPerimeter n b) : b = P.B n := by
  obtain ⟨_,c,s,h,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := uniq h (P.spec n).1
  rfl

lemma recs (n : ℕ) : P.c (n+1)*P.c (n+1) = (1+P.c n)/2 ∧
    P.A n = P.A (n+1)*P.c (n+1) := by
  have h := (P.spec (n+1)).1
  rw [ArchimedesPair] at h
  obtain ⟨a,b,h,u,v,w,z⟩ := h
  obtain ⟨rfl,rfl⟩ := uniq h (P.spec n).1
  refine ⟨w,?_⟩
  obtain ⟨_,eq,_,p,_⟩ := P.spec n
  have e : P.s n = 2*P.s (n+1)*P.c (n+1) := by
    have d : (2*P.s (n+1)*P.c (n+1))^2 = (P.s n)^2 := by
      rw [mul_pow,mul_pow, sq (P.s (n+1)),sq (P.c (n+1)),z,w]
      nlinarith
    exact (sq_eq_sq₀ p.le (by positivity)).mp d.symm
  unfold A
  rw [e,show n+1+2=n+2+1 by omega,pow_succ]
  ring

lemma pos (n : ℕ) : 0 < P.A n := mul_pos (by positivity) (P.spec n).2.2.2.1
lemma inc (n : ℕ) : P.A n < P.A (n+1) := by
  rw [(P.recs n).2]
  exact mul_lt_of_lt_one_right (P.pos _) (P.spec _).2.2.2.2.1
lemma low (n : ℕ) : 4 ≤ P.A n := by
  have h := (P.spec 0).1
  rw [ArchimedesPair] at h
  calc
    _ = P.A 0 := by norm_num [A,h.2]
    _ ≤ _ := (strictMono_nat_of_lt_succ P.inc).monotone (Nat.zero_le _)

lemma bc (n : ℕ) (hn : 1 ≤ n) : P.B n * P.c n = P.A n := by
  unfold A B
  rw [mul_assoc,div_mul_cancel₀ _ ((P.spec _).2.2.2.2.2 hn).ne']

lemma deficit (n : ℕ) : 1 / (4:F)^n ≤ 1 - P.c n := by
  induction n with
  | zero =>
    have h := (P.spec 0).1
    rw [ArchimedesPair] at h
    simp [h]
  | succ n ih =>
    rw [pow_succ,← div_div] 
    nlinarith [(P.recs n).1,sq_nonneg (1-P.c (n+1))]

lemma da (n : ℕ) : 1 / (4:F)^(n+1) < P.A (n+1)-P.A n := by
  rw [(P.recs n).2,← mul_one_sub]
  exact (P.deficit _).trans_lt (lt_mul_of_one_lt_left
    (by linarith [(P.spec (n+1)).2.2.2.2.1]) (by linarith [P.low (n+1)]))

lemma nextB (n : ℕ) : P.B (n+1)*(1+P.c n) = 2*P.A n := by
  rw [(P.recs n).2,← P.bc (n+1) (by omega)]
  linear_combination -2 * P.B (n+1) * (P.recs n).1

lemma gap {n} (hn : 1 ≤ n) : P.A n < P.B n := by
  have p := (P.spec n).2.2.2.2.2 hn
  have b : 0 < P.B n := by unfold B; have := (P.spec n).2.2.2.1; positivity
  rw [← P.bc n hn]
  exact mul_lt_of_lt_one_right b (P.spec _).2.2.2.2.1

lemma dropB {n} (hn : 1 ≤ n) : P.B n - P.A n < 2*(P.B n-P.B (n+1)) := by
  have b := P.gap hn
  have d : 0 < P.B n-P.B (n+1) := by
    apply pos_of_mul_pos_left _ (show 0 ≤ 1+P.c n by linarith [(P.spec n).2.2.1])
    linarith [P.nextB n,P.bc n hn]
  nlinarith [mul_pos d (sub_pos.mpr (P.spec n).2.2.2.2.1),P.nextB n,P.bc n hn]

lemma db {n} (hn : 1 ≤ n) : 1 / (4:F)^n < P.B n-P.B (n+1) := by
  have h : 2*(1-P.c n) < P.B n*(1-P.c n) :=
    mul_lt_mul_of_pos_right (by linarith [P.gap hn,P.low n])
      (sub_pos.mpr (P.spec n).2.2.2.2.1)
  linarith [P.deficit n,P.bc n hn,P.dropB hn]

lemma small {n} (hn : 1 ≤ n) : P.B n - P.A n < 8/2^n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := (P.spec 0).1
    rw [ArchimedesPair] at h
    have e := P.nextB 0
    simp [h] at e
    norm_num
    linarith [P.low 0,P.inc 0,show P.A 0 = 4 by norm_num [A,h.2]]
  | succ n hn ih =>
    rw [pow_succ,← div_div]
    linarith [P.inc n,P.dropB hn]

lemma sep {a b : F} (ha : InInscribedSet a) (hb : InCircumscribedSet b)
    (Q : Seq F) : a < b := by
  obtain ⟨n,h⟩ := ha
  obtain ⟨m,k⟩ := hb
  rw [Q.ea h,Q.eb k]
  have dec : ∀ i j, 1 ≤ i → i ≤ j → Q.B j ≤ Q.B i := by
    intro i j hi hj
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => linarith [Q.dropB (hi.trans hj),Q.gap (hi.trans hj)]
  rcases le_total n m with l|l
  · exact ((strictMono_nat_of_lt_succ Q.inc).monotone l).trans_lt (Q.gap k.1)
  · exact (Q.gap h.1).trans_le (dec m n k.1 l)

lemma bounds {x : F} (hx : PiGap x) {n} (hn : 1 ≤ n) : P.A n < x ∧ x < P.B n :=
  ⟨lt_of_not_ge fun h => hx.1 ⟨_,⟨n,P.ia hn⟩,h⟩,
   lt_of_not_ge fun h => hx.2 ⟨_,⟨n,P.ib hn⟩,h⟩⟩

lemma between {x : F} (Q : Seq F)
    (h : ∀ n, 1 ≤ n → Q.A n ≤ x ∧ x ≤ Q.B n) : PiGap x := by
  constructor
  · rintro ⟨a,⟨n,ha⟩,l⟩
    rw [Q.ea ha] at l
    exact (Q.inc n).not_ge ((h _ (by omega : 1 ≤ n+1)).1.trans l)
  · rintro ⟨b,⟨n,hb⟩,l⟩
    rw [Q.eb hb] at l
    linarith [(h (n+1) (by omega)).2,Q.dropB hb.1,Q.gap hb.1]

lemma tiny {x y : F} (Q : Seq F) (hx : PiGap x) (hy : PiGap y) (N : ℕ) :
    (N:F)*(y-x) < 1 := by
  let n := 8*N+1
  have hn : 1 ≤ n := by unfold n;omega
  have z : 8*(N:F) < 2^n := by
    have r : 8*N < 2^n := lt_trans (by unfold n; omega : 8*N < n) (Nat.lt_two_pow_self)
    exact_mod_cast r
  have l : y-x < 8/2^n := by
    linarith [Q.small hn,(Q.bounds hx hn).1,(Q.bounds hy hn).2]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg N))
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

end Seq

lemma sm {x : F} (h : IsInfinitesimal x) (n : ℕ) :
    -(1/4^n) < x ∧ x < 1/4^n := by
  have t := h (4^n)
  push_cast at t
  rw [neg_lt,lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  constructor <;> linarith

lemma coset (P : Seq F) (x : F) (hx : PiGap x) (y : F) :
    PiGap y ↔ IsInfinitesimal (y-x) := by
  constructor
  · intro hy N
    exact ⟨by linarith [P.tiny hy hx N],P.tiny hx hy N⟩
  · intro h
    apply P.between
    intro n hn
    obtain ⟨l,u⟩ := P.bounds hx (by omega : 1 ≤ n+1)
    constructor
    · linarith [P.da n,(sm h (n+1)).1]
    · linarith [P.db hn,(sm h n).2]

lemma uniqueGap (P : Seq F) (D : IsArchimedean F) (x y : F)
    (hx : PiGap x) (hy : PiGap y) : x=y := by
  have k : ∀ a b : F, PiGap a → PiGap b → ¬ a < b := by
    intro a b ha hb l
    obtain ⟨n,hn⟩ := D (1/(b-a))
    exact (P.tiny ha hb n).not_ge ((div_lt_iff₀ (sub_pos.mpr l)).mp hn).le
  exact le_antisymm (le_of_not_gt (k y x hy hx)) (le_of_not_gt (k x y hx hy))

lemma huge (D : ¬ IsArchimedean F) : ∃ t : F, 0 < t ∧ IsInfinitesimal t := by
  unfold IsArchimedean at D
  push Not at D
  obtain ⟨x,h⟩ := D
  have p : 0 < x := by simpa using lt_of_lt_of_le (by norm_num : (0:F) < ↑(1:ℕ)) (h 1)
  refine ⟨1/x,by positivity,fun n => ⟨by have : 0 ≤ (n:F)*(1/x) := (by positivity); linarith,?_⟩⟩
  rw [← mul_div_assoc,div_lt_iff₀ p]
  have := h (n+1)
  push_cast at this
  linarith

lemma intTiny {t : F} (h : IsInfinitesimal t) (k : ℤ) : IsInfinitesimal ((k:F)*t) := by
  intro n
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast]
    have l := h (n*k)
    push_cast at *
    constructor <;> linarith
  | negSucc k =>
    have l := h (n*(k+1))
    push_cast at *
    constructor <;> linarith

lemma completeArch (D : IsDedekindComplete F) : IsArchimedean F := by
  intro x
  by_contra! h
  obtain ⟨s,u,l⟩ := D (fun a => ∃ n : ℕ, a = (n:F)) ⟨_,0,rfl⟩
    ⟨x,by rintro _ ⟨n,rfl⟩; exact h n⟩
  have k := l (s-1) (by
    rintro _ ⟨n,rfl⟩
    have := u _ ⟨n+1,rfl⟩
    push_cast at this
    linarith)
  linarith

lemma completeEu (D : IsDedekindComplete F) : IsEuclideanField F := by
  intro x hx
  obtain ⟨s,u,l⟩ := D (fun a => a*a ≤ x) ⟨0,by simpa using hx.le⟩
    ⟨x+1,by intro a ha; nlinarith [sq_nonneg (a-1)]⟩
  have p := u 0 (by simpa using hx.le)
  refine ⟨s,le_antisymm ?_ ?_⟩
  · by_contra! h
    have k := l ((s*s+x)/(2*s)) (by
      intro a ha
      rw [le_div_iff₀ (by nlinarith : 0 < 2*s)]
      nlinarith [sq_nonneg (s-a)])
    rw [le_div_iff₀ (by nlinarith : 0 < 2*s)] at k
    nlinarith
  · by_contra! h
    let d := min 1 ((x-s*s)/(2*s+1))
    have dp : 0 < d := lt_min one_pos (div_pos (by linarith) (by linarith))
    have h1 : d ≤ 1 := min_le_left _ _
    have h2 : d*(2*s+1) ≤ x-s*s :=
      (le_div_iff₀ (by linarith : 0 < 2*s+1)).mp (min_le_right _ _)
    have k := u (s+d) (by nlinarith)
    linarith

lemma completeGap (D : IsDedekindComplete F) :
    IsArchimedean F ∧ IsEuclideanField F ∧ ∃ x : F, PiGap x ∧ ∀ y, PiGap y → y=x := by
  obtain ⟨P⟩ := build (completeEu D)
  obtain ⟨s,u,l⟩ := D InInscribedSet ⟨_,1,P.ia le_rfl⟩
    ⟨P.B 1,fun _ h => (Seq.sep h ⟨1,P.ib le_rfl⟩ P).le⟩
  have hs := P.between (x:=s) fun n hn =>
    ⟨u _ ⟨n,P.ia hn⟩,l _ fun _ h => (Seq.sep h ⟨n,P.ib hn⟩ P).le⟩
  exact ⟨completeArch D,completeEu D,s,hs,fun y hy => uniqueGap P (completeArch D) y s hy hs⟩

lemma far (L t a b : F) (h : t < b-a ∨ t < a-b) :
    (a ≤ L-t/2 ∨ L+t/2 ≤ a) ∨ (b ≤ L-t/2 ∨ L+t/2 ≤ b) := by
  by_contra! k
  rcases h with h|h <;> linarith

lemma dist (x y : F) (h : 0 < y) : EuclidDist (x,y) (x,-y) (2*y) :=
  ⟨by positivity,by dsimp;ring⟩

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
lemma mapped (f : F →+* K) (m : StrictMono f) {n c s} (h : ArchimedesPair n c s) :
    ArchimedesPair n (f c) (f s) := by
  induction n generalizing c s with
  | zero => simp [ArchimedesPair] at *; simp [h]
  | succ n ih =>
    rw [ArchimedesPair] at *
    obtain ⟨a,b,k,u,v,w,z⟩ := h
    refine ⟨_,_,ih k,by simpa using m u,by simpa using m v,?_,?_⟩
    · simpa [map_ofNat] using congrArg f w
    · simpa [map_ofNat] using congrArg f z

lemma ma (P : Seq F) (Q : Seq K) (f : F →+* K) (m : StrictMono f) (n : ℕ) :
    f (P.A n) = Q.A n ∧ f (P.B n) = Q.B n := by
  obtain ⟨u,v⟩ := uniq (mapped f m (P.spec n).1) (Q.spec n).1
  simp [Seq.A,Seq.B,u,v,map_ofNat]

open HahnSeries
variable {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
abbrev G (R : Type*) [Field R] [LinearOrder R] [IsOrderedRing R] :=
  Additive (Units.posSubgroup R)
abbrev H (R : Type*) [Field R] [LinearOrder R] [IsOrderedRing R] :=
  HahnSeries (G R) R

def valG (i : G R) : R := i.toMul.val.val
lemma vp (i : G R) : 0 < valG i := i.toMul.property
def idx (x : R) (h : 0 < x) : G R :=
  Additive.ofMul ⟨Units.mk0 x h.ne', h⟩
lemma half (E : IsEuclideanField R) (i : G R) : ∃ j, j + j = i := by
  obtain ⟨x,h⟩ := E _ (vp i)
  have p : 0 < |x| := abs_pos.mpr (by intro a; have := vp i; rw [← h,a] at this; simp at this)
  refine ⟨idx _ p, ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change |x| * |x| = valG i
  rw [← abs_mul,h,abs_of_pos (vp i)]

scoped instance : IsOrderedAddMonoid (G R) where
  add_le_add_left a b h c := (show valG a * valG c ≤ valG b * valG c from
    mul_le_mul_of_nonneg_right h (vp c).le)
lemma rootUnit (z : H R) (hz : 0 < (z-1).orderTop) : ∃ y : H R, y*y=z := by
  let f := PowerSeries.heval (z-1)
  refine ⟨f (PowerSeries.binomialSeries R (1/2 : ℚ)), ?_⟩
  rw [← map_mul, ← PowerSeries.binomialSeries_add,
    show (1/2 : ℚ) + 1/2 = ↑(1:ℕ) by norm_num, PowerSeries.binomialSeries_nat,
    pow_one, map_add, map_one, PowerSeries.heval_X _ hz]
  ring

noncomputable scoped instance : Field (Lex (H R)) := inferInstanceAs (Field (H R))
lemma eu (E : IsEuclideanField R) : IsEuclideanField (Lex (H R)) := by
  intro x hx
  have p := leadingCoeff_pos_iff.mpr hx
  change ∃ y : H R, y*y = ofLex x
  have nz : ofLex x ≠ 0 := hx.ne'
  obtain ⟨i,hi⟩ := WithTop.ne_top_iff_exists.mp (orderTop_ne_top.mpr nz)
  obtain ⟨j,hj⟩ := half E i
  obtain ⟨a,ha⟩ := E _ p
  let m := single i (ofLex x).leadingCoeff
  have mn : m ≠ 0 := orderTop_ne_top.mp (by rw [show m.orderTop = ↑i from orderTop_single p.ne']; simp)
  let z := ofLex x / m
  have eq : m*z = ofLex x := mul_div_cancel₀ _ mn
  have hz : z.orderTop = 0 := by
    have hh := congrArg HahnSeries.orderTop eq
    rw [orderTop_mul, show m.orderTop = ↑i from orderTop_single p.ne', ← hi] at hh
    exact WithTop.add_left_cancel WithTop.coe_ne_top (hh.trans (add_zero _).symm)
  have hl : m.leadingCoeff = (ofLex x).leadingCoeff := by
    unfold leadingCoeff at *
    rw [show m.orderTop = ↑i from orderTop_single p.ne']
    change (single i (ofLex x).leadingCoeff).coeff i = _
    simp; rfl
  have h := congrArg HahnSeries.leadingCoeff eq
  rw [leadingCoeff_mul, hl] at h
  obtain ⟨y,hy⟩ := rootUnit z ((orderTop_self_sub_one_pos_iff z).mpr
    ⟨hz,mul_left_cancel₀ p.ne' (h.trans (mul_one _).symm)⟩)
  refine ⟨single j a * y, ?_⟩
  rw [mul_mul_mul_comm,single_mul_single,hj,ha,hy]
  exact eq

def twist (w : G R → R) (x : H R) : H R where
  coeff i := w i * x.coeff i
  isPWO_support' := x.isPWO_support.mono (by
    intro i hi
    exact fun h => hi (show w i * x.coeff i = 0 by rw [show x.coeff i = 0 from h,mul_zero]))

lemma tmul (x y : H R) : twist valG (x*y) = twist valG x * twist valG y := by
  have hs (a : H R) : (twist valG a).support = a.support := by
    ext i
    change valG i * a.coeff i ≠ 0 ↔ a.coeff i ≠ 0
    simp [(vp i).ne']
  ext k
  change valG k * (x*y).coeff k = _
  rw [coeff_mul,coeff_mul,Finset.mul_sum]
  apply Finset.sum_congr _ 
  · intro ij hij
    have h := (Finset.mem_antidiagonal.mp hij).2.2
    rw [← h]
    change valG ij.1 * valG ij.2 * _ = valG ij.1 * _ * (valG ij.2 * _)
    ring
  · ext ij
    simp only [Finset.mem_antidiagonal,hs]

noncomputable def aut : OrderFieldAut (Lex (H R)) where
  toFun x := toLex (twist valG (ofLex x))
  invFun x := toLex (twist (fun i => (valG i)⁻¹) (ofLex x))
  left_inv x := by
    change twist _ (twist _ (ofLex x)) = ofLex x
    ext i
    exact inv_mul_cancel_left₀ (vp i).ne' _
  right_inv x := by
    change twist _ (twist _ (ofLex x)) = ofLex x
    ext i
    exact mul_inv_cancel_left₀ (vp i).ne' _
  map_one := by
    change twist valG (single 0 (1:R)) = single 0 1
    ext i
    simp [twist]
    split <;> simp_all [valG]
  map_add x y := by
    change twist valG (ofLex x + ofLex y) = twist valG (ofLex x) + twist valG (ofLex y)
    ext i
    simp [twist,mul_add]
  map_mul x y := tmul _ _
  map_lt x y h := by
    obtain ⟨i,hi,lt⟩ := (HahnSeries.lt_iff _ _).mp h
    exact (HahnSeries.lt_iff _ _).mpr ⟨i,fun j hj => congrArg (valG j * ·) (hi j hj),
      mul_lt_mul_of_pos_left lt (vp i)⟩

noncomputable def emb : R →+* Lex (H R) := (HahnSeries.C : R →+* H R)
noncomputable def tau : Lex (H R) := toLex (single (idx (2:R) (by norm_num)) 1)

lemma em (a : R) (i : G R) : (ofLex (emb a)).coeff i = if i=0 then a else 0 :=
  by
    change (single 0 a).coeff i = _
    rw [coeff_single]; split <;> simp_all

lemma mono : StrictMono (emb (R:=R)) := by
  intro a b h
  apply (HahnSeries.lt_iff _ _).mpr
  exact ⟨0,fun j hj => by simp [em,hj.ne],by simpa [em] using h⟩

lemma res {a b : R} {x : Lex (H R)} (l : emb a < x) (u : x < emb b) :
    a ≤ (ofLex x).coeff 0 ∧ (ofLex x).coeff 0 ≤ b := by
  obtain ⟨i,hi,li⟩ := (HahnSeries.lt_iff _ _).mp l
  obtain ⟨j,hj,lj⟩ := (HahnSeries.lt_iff _ _).mp u
  simp only [em] at *
  have p : 0 ≤ i ∧ 0 ≤ j := by
    rcases lt_trichotomy i j with h|h|h
    · have r : 0 ≤ i := by
        by_contra! e
        rw [hj i h,if_neg e.ne,if_neg e.ne] at li
        exact lt_irrefl _ li
      exact ⟨r,r.trans h.le⟩
    · subst j
      by_cases e : i=0
      · simp [e]
      · simp [e] at li lj; linarith
    · have r : 0 ≤ j := by
        by_contra! e
        rw [← hi j h,if_neg e.ne,if_neg e.ne] at lj
        exact lt_irrefl _ lj
      exact ⟨r.trans h.le,r⟩
  constructor
  · rcases p.1.eq_or_lt with h|h
    · subst i; simpa using li.le
    · exact le_of_eq (by simpa using hi 0 h)
  · rcases p.2.eq_or_lt with h|h
    · subst j; simpa using lj.le
    · exact le_of_eq (by simpa using hj 0 h)

lemma tp : 0 < (tau : Lex (H R)) := by
  let i := idx (2:R) (by norm_num)
  apply (HahnSeries.lt_iff _ _).mpr
  refine ⟨i,?_,?_⟩
  · intro j h
    change (0:H R).coeff j = (single i (1:R)).coeff j
    simp [h.ne]
  · change (0:H R).coeff i < (single i (1:R)).coeff i
    simp

lemma lowTerm (c : R) : IsInfinitesimal (emb c * tau) := by
  intro n
  let i := idx (2:R) (by norm_num)
  have p : 0 < i := (show (1:R) < 2 by norm_num)
  have eq (j : G R) (h : j ≤ 0) : (ofLex ((n:Lex (H R)) * (emb c * tau))).coeff j = 0 := by
    rw [← map_natCast emb n, ← mul_assoc, ← map_mul]
    change (single 0 ((n:R)*c) * single i (1:R)).coeff j = 0
    rw [single_mul_single,zero_add,coeff_single,if_neg (h.trans_lt p).ne]
  rw [← map_one emb,← map_neg]
  constructor
  · apply (HahnSeries.lt_iff _ _).mpr
    exact ⟨0,fun j h => by rw [eq j h.le,em,if_neg h.ne],by rw [eq 0 le_rfl,em];simp⟩
  · apply (HahnSeries.lt_iff _ _).mpr
    exact ⟨0,fun j h => by rw [eq j h.le,em,if_neg h.ne],by rw [eq 0 le_rfl,em];simp⟩

lemma fixed (a : R) : aut.toFun (emb a) = emb a := by
  change twist valG (single 0 a) = single 0 a
  ext i
  simp [twist,coeff_single]
  split <;> simp_all [valG]

lemma moved : aut.toFun (tau : Lex (H R)) = 2*tau := by
  let i := idx (2:R) (by norm_num)
  rw [← map_ofNat emb 2]
  suffices twist valG (single i (1:R)) = (single (0:G R) (2:R) * single i 1 : H R) from this
  rw [single_mul_single,zero_add,mul_one]
  ext j
  simp [twist,coeff_single]
  split
  · subst j; rfl
  · simp

end Polygon
open Polygon

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_433548.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro F _ _ _ E
    obtain ⟨P⟩ := build E
    refine ⟨?_,fun _ _ h k => Seq.sep h k P,?_⟩
    · intro n hn
      obtain ⟨h,e,_,p,_,q⟩ := P.spec n
      exact ⟨_,_,h,fun _ _ k => uniq k h,e,q hn,p,dist _ _ p,dist _ _ (div_pos p (q hn))⟩
    · intro n hn a a' b b' h i j k
      rw [P.ea h,P.ea i,P.eb j,P.eb k]
      exact ⟨P.da n,P.db hn,sub_pos.mpr (P.gap hn),P.small hn⟩
  · intro F _ _ _
    exact ⟨fun E => uniqueGap (Classical.choice (build E)),completeGap⟩
  · intro F _ _ _ E
    obtain ⟨P⟩ := build E
    refine ⟨coset P,?_⟩
    rintro D ⟨x,hx⟩
    obtain ⟨t,p,h⟩ := huge D
    refine ⟨fun k => x+(k:F)*t,fun k => (coset P x hx _).mpr ?_,?_⟩
    · simpa using intTiny h k
    · intro j k e
      exact_mod_cast mul_right_cancel₀ p.ne' (add_left_cancel e)
  · intro F _ _ _ E D
    obtain ⟨P⟩ := build E
    obtain ⟨t,p,h⟩ := huge D
    refine ⟨?_,?_,?_⟩
    · rintro ⟨s,u,l⟩
      have := l (s-t) (by
        rintro a ⟨n,k⟩
        rw [P.ea k]
        linarith [u _ ⟨n+1,P.ia (by omega)⟩,P.da n,(sm h (n+1)).2])
      linarith
    · rintro ⟨s,u,l⟩
      have := l (s+t) (by
        rintro b ⟨n,k⟩
        rw [P.eb k]
        linarith [u _ ⟨n+1,P.ib (by omega)⟩,P.db k.1,(sm h n).2])
      linarith
    · intro L
      refine ⟨t/2,by positivity,?_,?_⟩
      · intro N
        rcases far L t (P.A (N+1)) (P.A (N+1+1))
          (.inl (lt_trans (sm h _).2 (P.da _))) with k|k
        · exact ⟨N+1,by omega,_,P.ia (by omega),k⟩
        · exact ⟨N+1+1,by omega,_,P.ia (by omega),k⟩
      · intro N
        rcases far L t (P.B (N+1)) (P.B (N+1+1))
          (.inr (lt_trans (sm h _).2 (P.db (by omega)))) with k|k
        · exact ⟨N+1,by omega,_,P.ib (by omega),k⟩
        · exact ⟨N+1+1,by omega,_,P.ib (by omega),k⟩
  · intro F _ _ _ E σ
    obtain ⟨P⟩ := build E
    let f : F →+* F :=
      { toFun := σ.toFun
        map_one' := σ.map_one
        map_mul' := σ.map_mul
        map_add' := σ.map_add
        map_zero' := by
          have h := σ.map_add 0 0
          rw [zero_add] at h
          exact (add_left_cancel (h.symm.trans (add_zero _).symm)) }
    have m : StrictMono f := fun _ _ h => σ.map_lt _ _ h
    have e := ma P P f m
    refine ⟨?_,?_,?_⟩
    · rintro a ⟨n,h⟩
      rw [P.ea h]
      exact (e n).1
    · rintro b ⟨n,h⟩
      rw [P.eb h]
      exact (e n).2
    · intro x
      change PiGap x ↔ PiGap (f x)
      constructor
      · intro h
        apply P.between
        intro n hn
        obtain ⟨l,u⟩ := P.bounds h hn
        exact ⟨(e n).1 ▸ (m l).le,(e n).2 ▸ (m u).le⟩
      · intro h
        apply P.between
        intro n hn
        obtain ⟨l,u⟩ := P.bounds h hn
        rw [← (e n).1] at l
        rw [← (e n).2] at u
        exact ⟨(m.lt_iff_lt.mp l).le,(m.lt_iff_lt.mp u).le⟩
  · intro R _ _ _ E
    obtain ⟨P⟩ := build E
    obtain ⟨Q⟩ := build (eu E)
    let ι : OrderFieldEmb R (Lex (H R)) :=
      ⟨emb,map_one emb,map_add emb,map_mul emb,fun _ _ h => Polygon.mono h⟩
    have e := ma P Q emb Polygon.mono
    have liftGap (r : R) (h : PiGap r) : PiGap (emb r) := by
      apply Q.between
      intro n hn
      obtain ⟨l,u⟩ := P.bounds h hn
      rw [← (e n).1,← (e n).2]
      exact ⟨(Polygon.mono l).le,(Polygon.mono u).le⟩
    have ti : IsInfinitesimal (tau : Lex (H R)) := by simpa using lowTerm (1:R)
    refine ⟨Lex (H R),inferInstance,inferInstance,inferInstance,ι,tau,aut,
      eu E,?_,tp,ti,?_,?_,fixed,moved⟩
    · intro D
      obtain ⟨n,hn⟩ := D (1/tau)
      exact (ti n).2.not_ge ((div_lt_iff₀ (tp (R:=R))).mp hn).le
    · constructor
      · rintro ⟨x,h⟩
        refine ⟨(ofLex x).coeff 0,P.between ?_⟩
        intro n hn
        obtain ⟨l,u⟩ := Q.bounds h hn
        rw [← (e n).1] at l
        rw [← (e n).2] at u
        exact res l u
      · rintro ⟨r,h⟩
        exact ⟨_,liftGap r h⟩
    · intro r h c
      change PiGap (emb r + emb c * tau)
      apply (coset Q _ (liftGap r h) _).mpr
      simpa using lowTerm c
