import OMAStatements.S_mo_459519
import Mathlib

open OMA.S_mo_459519
namespace Goldie
noncomputable section
variable {A B : Type}

abbrev ringOf (R : CommRingData A) : CommRing A :=
  @CommRing.ofMinimalAxioms A ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
    R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.mul_comm R.one_mul R.left_distrib

def data (A : Type) [CommRing A] : CommRingData A :=
  ⟨0, 1, (· + ·), Neg.neg, (· * ·), add_assoc, add_comm, zero_add, neg_add_cancel,
    mul_assoc, mul_comm, one_mul, mul_add⟩

section
variable [CommRing A]

lemma nm (n : ℕ) (x : A) : natMul (data A) n x = (n : A) * x := by
  induction n with
  | zero => simp [natMul, data]
  | succ n ih =>
    rw [natMul, ih]
    change _ + x = _
    simp [add_mul]

lemma fs {k : ℕ} (f : Fin k → A) : finSum (data A) f = ∑ i, f i := by
  induction k with
  | zero => simp [finSum, data]
  | succ k ih =>
    rw [finSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma down (m n : ℕ) (h : m ≤ n) (H : HasGoldieDimAtLeast (data A) n) :
    HasGoldieDimAtLeast (data A) m := by
  induction h with
  | refl => exact H
  | step h ih =>
    apply ih
    obtain ⟨I, hn, hi⟩ := H
    refine ⟨fun i => I i.castSucc, fun i => hn _, ?_⟩
    intro f hf hs i
    let g := Fin.snoc (α := fun _ => A) f (0 : A)
    have hg : ∀ j, (I j).mem (g j) := by
      intro j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simpa [g] using (show (I _).mem (0 : A) from (I _).zero_mem)
      · simpa [g] using hf l
    have hz : finSum (data A) g = 0 := by
      rw [fs, Fin.sum_univ_castSucc]
      rw [fs] at hs
      simpa [g, data] using hs
    simpa [g] using hi g hg hz i.castSucc

def princ (a : A) : IdealData (data A) where
  mem x := ∃ r, r * a = x
  zero_mem := ⟨0, zero_mul _⟩
  add_mem := by
    rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩
    exact ⟨r+s, add_mul _ _ _⟩
  neg_mem := by
    rintro _ ⟨r,rfl⟩
    exact ⟨-r, neg_mul _ _⟩
  mul_mem := by
    rintro t _ ⟨r,rfl⟩
    exact ⟨t*r, mul_assoc _ _ _⟩

def meet (A : Type) [CommRing A] :=
  ∀ I J : IdealData (data A), NonzeroIdeal (data A) I → NonzeroIdeal (data A) J →
    ∃ z, I.mem z ∧ J.mem z ∧ z ≠ (0 : A)

lemma uniform (h : (1 : A) ≠ 0) : IsUniformRing (data A) ↔ meet A := by
  constructor
  · intro hu I J hi hj
    by_contra hn
    apply hu.2
    refine ⟨![I,J], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hi
      · exact hj
    intro f hf hs
    rw [fs, Fin.sum_univ_two] at hs
    have he : f 0 = -f 1 := eq_neg_of_add_eq_zero_left hs
    have hz : f 0 = 0 := by
      by_contra hd
      exact hn ⟨_, hf 0, he.symm ▸ (show J.mem (-f 1) from J.neg_mem (hf 1)), hd⟩
    have hz' : f 1 = 0 := by simpa [hz, data] using hs
    intro i
    fin_cases i
    · exact hz
    · exact hz'
  · refine fun hm => ⟨h, ?_⟩
    rintro ⟨I, hn, hi⟩
    obtain ⟨z,hz,hj,ne⟩ := hm _ _ (hn 0) (hn 1)
    apply ne
    apply hi ![z,-z] _ _ 0
    · intro i
      fin_cases i
      · exact hz
      · exact (I 1).neg_mem hj
    · rw [fs, Fin.sum_univ_two]
      exact add_neg_cancel z

lemma common (h : (1 : A) ≠ 0) : IsUniformRing (data A) ↔
    ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ r s : A, r*a = s*b ∧ r*a ≠ 0 := by
  rw [uniform h]
  constructor
  · intro H a b ha hb
    obtain ⟨z,⟨r,hr⟩,⟨s,hs⟩,hz⟩ := H (princ a) (princ b)
      ⟨a,⟨1,one_mul _⟩,ha⟩ ⟨b,⟨1,one_mul _⟩,hb⟩
    exact ⟨r,s,hr.trans hs.symm,hr.symm ▸ hz⟩
  · rintro H I J ⟨a,ia,ha⟩ ⟨b,jb,hb⟩
    obtain ⟨r,s,e,n⟩ := H a b ha hb
    exact ⟨r*a, I.mul_mem r ia, e.symm ▸ (show J.mem (s*b) from J.mul_mem s jb), n⟩

lemma bez {m n : ℕ} (h : m.gcd n = 1) :
    ∃ a b : ℤ, a * m + b * n = 1 := by
  refine ⟨m.gcdA n, m.gcdB n, ?_⟩
  simpa [h, mul_comm] using (Nat.gcd_eq_gcd_ab m n).symm

lemma lower {k : ℕ} (m : Fin k → ℕ)
    (hc : ∀ i j, i ≠ j → Nat.gcd (m i) (m j) = 1)
    (hx : ∀ i, ∃ x : A, x ≠ 0 ∧ natMul (data A) (m i) x = 0) :
    HasGoldieDimAtLeast (data A) k := by
  choose x hn ht using hx
  refine ⟨fun i => princ (x i), fun i => ⟨_,⟨1,one_mul _⟩,hn i⟩, ?_⟩
  intro f hf hs i
  have kill (j) : (m j : A) * f j = 0 := by
    obtain ⟨r,hr⟩ := hf j
    rw [← hr, mul_left_comm, ← nm, ht, mul_zero]
  let d := ∏ j ∈ Finset.univ.erase i, m j
  have hd : (m i).Coprime d :=
    Nat.Coprime.prod_right fun j hj => hc i j (Finset.mem_erase.mp hj).1.symm
  have hz : (d : A) * f i = 0 := by
    rw [fs] at hs
    calc
      _ = ∑ j, (d : A) * f j := by
        symm
        apply Finset.sum_eq_single i
        · intro j hj ne
          obtain ⟨t,ht'⟩ : m j ∣ d := Finset.dvd_prod_of_mem m (by simp [ne])
          rw [ht', Nat.cast_mul, mul_comm (m j : A), mul_assoc, kill, mul_zero]
        · simp
      _ = 0 := by rw [← Finset.mul_sum, hs]; exact mul_zero _
  obtain ⟨a,b,e⟩ := bez hd
  have he : (a : A) * m i + (b : A) * d = 1 := by
    simpa using congrArg (fun z : ℤ => (z : A)) e
  rw [← one_mul (f i), ← he, add_mul, mul_assoc, mul_assoc, kill, hz, mul_zero, mul_zero, zero_add]
  rfl

end

lemma bounded [CommRing A] [CommRing B] (p e : ℕ) (φ : RingHomData (data A) (data B))
    (h : (1 : B) ≠ 0) (ht : ∀ a : B, natMul (data B) p a = 0 → a = 0)
    (hk : ∃ x : A, x ≠ 0 ∧ φ.toFun x = 0)
    (hb : ∀ x, φ.toFun x = 0 → natMul (data A) (p ^ e) x = 0) :
    HasGoldieDimAtLeast (data A) 2 := by
  have h0 : φ.toFun 0 = 0 := φ.map_zero
  have h1 : φ.toFun 1 = 1 := φ.map_one
  have hm (x y) : φ.toFun (x*y) = φ.toFun x * φ.toFun y := φ.map_mul _ _
  have hn (n : ℕ) : φ.toFun n = n := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (φ.map_add _ _).trans (congrArg₂ (· + ·) ih h1)
  have free (n : ℕ) (x : B) (hx : (↑(p^n : ℕ) : B) * x = 0) : x = 0 := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      apply ih
      apply ht
      rw [nm, ← mul_assoc, ← Nat.cast_mul, ← pow_succ']
      exact hx
  obtain ⟨x,nx,kx⟩ := hk
  by_contra hn2
  have nu : (1 : A) ≠ 0 := fun he => h (h1.symm.trans ((congrArg φ.toFun he).trans h0))
  have ne : (↑(p^e : ℕ) : A) ≠ 0 := by
    intro he
    apply h
    apply free e
    rw [mul_one, ← hn, he, h0]
  obtain ⟨r,s,eq,neq⟩ := (common nu).mp ⟨nu,hn2⟩ _ _ ne nx
  apply neq
  rw [mul_comm, ← nm]
  apply hb
  apply free e
  rw [mul_comm, ← hn, ← hm, eq, hm, kx, mul_zero]

variable {M : Type} [AddCommGroup M] (u : B ≃ ℤ)

def base : CommRingData B where
  zero := u.symm 0
  one := u.symm 1
  add a b := u.symm (u a + u b)
  neg a := u.symm (-u a)
  mul a b := u.symm (u a * u b)
  add_assoc := by intros; simp [add_assoc]
  add_comm := by intros; simp [add_comm]
  zero_add := by intros; simp
  add_left_neg := by intros; simp
  mul_assoc := by intros; simp [mul_assoc]
  mul_comm := by intros; simp [mul_comm]
  one_mul := by intros; simp
  left_distrib := by intros; simp [mul_add]

def extR (M : Type) [AddCommGroup M] : CommRingData (B × M) where
  zero := (u.symm 0, 0)
  one := (u.symm 1, 0)
  add x y := (u.symm (u x.1 + u y.1), x.2 + y.2)
  neg x := (u.symm (-u x.1), -x.2)
  mul x y := (u.symm (u x.1 * u y.1), u x.1 • y.2 + u y.1 • x.2)
  add_assoc := by intros; simp [add_assoc]
  add_comm := by intros; simp [add_comm]
  zero_add := by intros; simp
  add_left_neg := by intros; simp
  mul_assoc := by
    intro x y z
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq, smul_add, ← mul_smul]
    constructor
    · rw [mul_assoc]
    · ring_nf
      abel
  mul_comm := by intros; simp [mul_comm, add_comm]
  one_mul := by intros; simp
  left_distrib := by intros; simp [mul_add, add_smul, smul_add]; abel

def aug (M : Type) [AddCommGroup M] : RingHomData (extR u M) (base u) :=
  ⟨Prod.fst, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma extension (p : ℕ) [Nontrivial M] (ht : ∀ x : M, ∃ n : ℕ, (p^n : ℕ) • x = 0) :
    IsPLocalTorsionExtension p (extR u M) (base u) (aug u M) := by
  obtain ⟨a,ha⟩ := exists_ne (0 : M)
  refine ⟨fun q => ⟨(q,0),rfl⟩, ⟨(u.symm 0,a),fun e => ha (congrArg Prod.snd e),rfl⟩, ?_, ?_⟩
  · intro x y hx hy
    change x.1 = u.symm 0 at hx
    change y.1 = u.symm 0 at hy
    simp [extR,hx,hy]
  · rintro ⟨x,y⟩ (hx : x = u.symm 0)
    subst x
    have H (n : ℕ) : natMul (extR u M) n (u.symm 0,y) = (u.symm 0,n • y) := by
      induction n with
      | zero => simp [natMul,extR]
      | succ n ih => rw [natMul, ih]; simp [extR, succ_nsmul]
    obtain ⟨n,hn⟩ := ht y
    exact ⟨n, by rw [H,hn]; rfl⟩

section
variable (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Nontrivial (F i)]

def coord (i : ℕ) : IdealData (extR u (∀ j, F j)) where
  mem x := x.1 = u.symm 0 ∧ ∀ j, j ≠ i → x.2 j = 0
  zero_mem := ⟨rfl,fun _ _ => rfl⟩
  add_mem := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨by simp [extR,a,c],fun j h => by simp [extR,b j h,d j h]⟩
  neg_mem := by
    rintro x ⟨a,b⟩
    exact ⟨by simp [extR,a],fun j h => by simp [extR,b j h]⟩
  mul_mem := by
    rintro r x ⟨a,b⟩
    exact ⟨by simp [extR,a],fun j h => by simp [extR,a,b j h]⟩

lemma infinity : HasInfiniteGoldieDim (extR u (∀ j, F j)) := by
  intro k
  refine ⟨fun i => coord u F i.val, ?_, ?_⟩
  · intro i
    obtain ⟨x,hx⟩ := exists_ne (0 : F i)
    refine ⟨(u.symm 0,Pi.single i.val x), ⟨rfl,fun j h => Pi.single_eq_of_ne h _⟩, ?_⟩
    intro e
    apply hx
    simpa [extR] using congrArg (fun z : B × (∀ j, F j) => z.2 i) e
  intro f hf hs i
  refine Prod.ext (hf i).1 (funext fun j => ?_)
  by_cases h : j = i.val
  · subst j
    have H {n : ℕ} (g : Fin n → B × (∀ j, F j)) :
        (finSum (extR u _) g).2 i = ∑ l, (g l).2 i := by
      induction n with
      | zero => simp [finSum,extR]
      | succ n ih =>
        rw [finSum, Fin.sum_univ_castSucc]
        exact congrArg (· + (g (Fin.last n)).2 i) (ih (fun l => g l.castSucc))
    have he := H f
    rw [hs, Finset.sum_eq_single i] at he
    · exact he.symm
    · intro l _ ne
      exact (hf l).2 _ (fun eq => ne (Fin.ext eq.symm))
    · simp
  · exact (hf i).2 _ h
end

lemma syl (n : ℕ) : 2 ≤ sylvester n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sylvester]
    have := Nat.mul_pos (show 0 < sylvester n by omega) (show 0 < sylvester n - 1 by omega)
    omega

open scoped Fin.CommRing

lemma integral : ∃ S : CommRingData SIntNorm,
    S.add = sIntAdd ∧ S.neg = sIntNeg ∧ S.mul = sIntMul ∧ HasInfiniteGoldieDim S := by
  let nz (n : ℕ) : NeZero (sylvester n) := ⟨by have := syl n; omega⟩
  let nt (n : ℕ) : Nontrivial (Fin (sylvester n)) :=
    ⟨⟨⟨0,by have := syl n; omega⟩,⟨1,syl n⟩,by simp⟩⟩
  refine ⟨extR (Equiv.refl ℤ) ((n : ℕ) → Fin (sylvester n)), rfl, rfl, ?_,
    infinity (Equiv.refl ℤ) (fun n => Fin (sylvester n))⟩
  funext x y
  refine Prod.ext rfl (funext fun n => Fin.ext ?_)
  change (x.1 • y.2 n + y.1 • x.2 n).val =
    ((x.1 * (y.2 n).val + y.1 * (x.2 n).val) % (sylvester n : ℤ)).toNat
  rw [← Fin.val_intCast]
  congr 1
  simp [zsmul_eq_mul]

abbrev C := AddCircle (1 : ℚ)

def frac (a : ℤ) (d : ℕ) : C := ((a / (d : ℚ) : ℚ) : C)

lemma fzero (a : ℤ) {d : ℕ} (hd : d ≠ 0) : frac a d = 0 ↔ (d : ℤ) ∣ a := by
  rw [frac, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_div_iff (show (d : ℚ) ≠ 0 by exact_mod_cast hd)]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by rw [mul_comm]; exact_mod_cast h.symm⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,by push_cast; ring⟩

lemma fmul (a b : ℤ) (d : ℕ) : a • frac b d = frac (a*b) d := by
  unfold frac
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_mul, mul_div_assoc]

lemma fsub (a b : ℤ) {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    frac a d - frac b e = frac (a*e-b*d) (d*e) := by
  unfold frac
  rw [← AddCircle.coe_sub]
  congr 1
  push_cast
  rw [div_sub_div _ _ (show (d : ℚ) ≠ 0 by exact_mod_cast hd) (show (e : ℚ) ≠ 0 by exact_mod_cast he), mul_comm (d : ℚ) (b : ℚ)]

variable {p : ℕ} (hp : IsPrimeNat p)
include hp
lemma pn (n : ℕ) : p^n ≠ 0 := pow_ne_zero _ (by have := hp.1; omega)

def groupP (p : ℕ) (hp : IsPrimeNat p) : AddSubgroup C :=
  AddSubgroup.ofSub
    {x | ∃ (a : ℤ) (n : ℕ), frac a (p^n) = x}
    ⟨_,0,0,rfl⟩ (by
      rintro _ ⟨a,n,rfl⟩ _ ⟨b,m,rfl⟩
      rw [← sub_eq_add_neg]
      exact ⟨a*(p^m : ℕ)-b*(p^n : ℕ),n+m,by rw [pow_add, fsub a b (pn hp n) (pn hp m)]⟩)

def evalP (x : PruferRep) : groupP p hp :=
  ⟨frac x.num (p^x.exp),x.num,x.exp,rfl⟩

lemma evalEq (x y : PruferRep) : evalP hp x = evalP hp y ↔ pruferEquiv p x y := by
  rw [Subtype.ext_iff]
  change frac x.num (p^x.exp) = frac y.num (p^y.exp) ↔ _
  rw [← sub_eq_zero, fsub _ _ (pn hp _) (pn hp _), ← pow_add, fzero _ (pn hp _)]
  rfl

def pe : Prufer p hp.1 ≃ groupP p hp :=
  Equiv.ofBijective
    (Quotient.lift (evalP hp) (fun x y h => (evalEq hp x y).mpr h) :
      Prufer p hp.1 → groupP p hp) (by
        constructor
        · intro x y
          refine Quotient.inductionOn₂ x y ?_
          intro a b h
          exact Quotient.sound ((evalEq hp a b).mp h)
        · rintro ⟨x,a,n,rfl⟩
          exact ⟨Quotient.mk _ ⟨a,n⟩,rfl⟩)

lemma reach (a : ℤ) (n : ℕ) (h : frac a (p^n) ≠ 0) :
    ∃ r : ℤ, r • frac a (p^n) = frac 1 p := by
  induction n generalizing a with
  | zero =>
    exact (h ((fzero _ (pn hp 0)).mpr (by simp))).elim
  | succ n ih =>
    have np : p ≠ 0 := by have := hp.1; omega
    by_cases ha : (p : ℤ) ∣ a
    · obtain ⟨b,rfl⟩ := ha
      have e : frac (p*b) (p^(n+1)) = frac b (p^n) := by
        unfold frac
        rw [pow_succ']
        push_cast
        rw [mul_div_mul_left _ _ (show (p : ℚ) ≠ 0 by exact_mod_cast np)]
      rw [e] at h ⊢
      exact ih b h
    · have co := (Nat.prime_def.mpr hp).coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr ha)
      have ic : IsCoprime a (p : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
        exact co.symm
      obtain ⟨r,s,hrs⟩ := ic
      refine ⟨r * (p^n : ℕ), ?_⟩
      rw [fmul, ← sub_eq_zero, fsub _ _ (pn hp _) np, fzero _ (mul_ne_zero (pn hp _) np)]
      refine ⟨-s, ?_⟩
      push_cast
      linear_combination (p:ℤ)^(n+1) * hrs

lemma props {T : Type} [AddCommGroup T] (e : T ≃+ groupP p hp) :
    (∀ x : T, ∃ n : ℕ, (p^n : ℕ) • x = 0) ∧
    (∀ z : ℤ, z ≠ 0 → ∃ x : T, z • x ≠ 0) ∧
    ∃ t : T, t ≠ 0 ∧ ∀ x : T, x ≠ 0 → ∃ r : ℤ, r • x = t := by
  let f : T →+ C := (groupP p hp).subtype.comp e.toAddMonoidHom
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have rep (x : T) : ∃ a n, frac a (p^n) = f x := (e x).property
  have lift (n : ℕ) : ∃ x, f x = frac 1 (p^n) := by
    obtain ⟨x,hx⟩ := e.surjective (evalP hp ⟨1,n⟩)
    exact ⟨x,congrArg Subtype.val hx⟩
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,n,h⟩ := rep x
    refine ⟨n,inj ?_⟩
    rw [map_nsmul,map_zero,← h,← natCast_zsmul, fmul, fzero _ (pn hp _)]
    exact dvd_mul_right _ _
  · intro z hz
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt z.natAbs (show 1 < p from hp.1)
    obtain ⟨x,hx⟩ := lift n
    refine ⟨x, fun he => ?_⟩
    have hh := congrArg f he
    rw [map_zsmul,map_zero,hx,fmul,mul_one,fzero _ (pn hp _),Int.natCast_dvd] at hh
    exact hn.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hh)
  · obtain ⟨t,ht⟩ := lift 1
    rw [pow_one] at ht
    refine ⟨t,?_,?_⟩
    · intro he
      rw [he,map_zero,eq_comm,fzero _ (by have := hp.1; omega),Int.natCast_dvd] at ht
      have := Nat.le_of_dvd (by decide : 0 < (1 : ℤ).natAbs) ht
      have := hp.1
      simp at *
      omega
    · intro x hx
      obtain ⟨a,n,h⟩ := rep x
      obtain ⟨r,hr⟩ := reach hp a n (fun he => hx (inj (by rw [← h,he,map_zero])))
      exact ⟨r,inj (by rw [map_zsmul,← h,hr,ht])⟩
omit hp

lemma uni (faith : ∀ z : ℤ, z ≠ 0 → ∃ x : M, z • x ≠ 0)
    (t : M) (ht : t ≠ 0) (hit : ∀ x : M, x ≠ 0 → ∃ r : ℤ, r • x = t) :
    IsUniformRing (extR u M) := by
  let R := extR u M
  have H (x : B × M) (hx : x ≠ R.zero) : ∃ r, R.mul r x = (u.symm 0,t) := by
    by_cases h : u x.1 = 0
    · have h2 : x.2 ≠ 0 := fun he => hx (Prod.ext (u.eq_symm_apply.mpr h) he)
      obtain ⟨r,hr⟩ := hit _ h2
      exact ⟨(u.symm r,0),by simp [R,extR,hr,h]⟩
    · obtain ⟨y,hy⟩ := faith _ h
      obtain ⟨r,hr⟩ := hit _ hy
      exact ⟨(u.symm 0,r • y),by simp [R,extR,smul_comm (u x.1) r y,hr]⟩
  have h1 : R.one ≠ R.zero := by simp [R,extR]
  letI := ringOf R
  apply (common (A := B × M) h1).mpr
  intro x y hx hy
  obtain ⟨r,hr⟩ := H x hx
  obtain ⟨s,hs⟩ := H y hy
  exact ⟨r,s,hr.trans hs.symm,fun he => ht (congrArg Prod.snd (hr.symm.trans he))⟩

def ze (p : ℕ) : Zp p ≃ ℤ := by
  let : Countable (ZpRep p) :=
    Function.Injective.countable (f := fun x : ZpRep p => (x.num,x.den)) (by
      rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he
      simp at he
      obtain ⟨rfl,rfl⟩ := he
      rfl)
  let : Countable (Zp p) := by unfold Zp; infer_instance
  let : Infinite (Zp p) := Infinite.of_injective
    (fun z : ℤ => (Quotient.mk (zpSetoid p) ⟨z,1,by decide,by simp⟩ : Zp p)) (by
      intro x y he
      have h : x * (↑(1 : ℕ) : ℤ) = y * (↑(1 : ℕ) : ℤ) := Quotient.exact he
      simpa using h)
  exact Nonempty.some (by infer_instance : Nonempty (Zp p ≃ ℤ))

lemma freeBase (n : ℕ) (hn : n ≠ 0) (x : B)
    (h : natMul (base u) n x = (base u).zero) : x = (base u).zero := by
  have H (k : ℕ) : u (natMul (base u) k x) = k * u x := by
    induction k with
    | zero => simp [natMul,base]
    | succ k ih =>
      rw [natMul]
      change u (u.symm (u (natMul (base u) k x) + u x)) = _
      rw [Equiv.apply_symm_apply, ih, Nat.cast_succ, add_mul, one_mul]
  have he := H n
  rw [h] at he
  change u (u.symm 0) = _ at he
  rw [Equiv.apply_symm_apply] at he
  exact u.eq_symm_apply.mpr ((mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hn))

end
end Goldie

open Goldie
open scoped Fin.CommRing

theorem OMA.solution : type_of% @OMA.S_mo_459519.main := by
  refine ⟨?_,?_,?_,integral,?_,?_⟩
  · intro A R m n h H
    letI := ringOf R
    exact down m n h H
  · intro A R h
    letI := ringOf R
    exact ⟨uniform (A := A) h, common (A := A) h⟩
  · intro A R k m _ hc hx
    letI := ringOf R
    exact lower (A := A) m hc hx
  · intro A B p e R S φ _ h ht hk hb
    letI := ringOf R
    letI := ringOf S
    exact bounded p e φ h ht hk hb
  · intro p hp
    have np : p ≠ 0 := by have := hp.1; omega
    let nz : NeZero p := ⟨np⟩
    let nt : Nontrivial (Fin p) := ⟨⟨⟨0,by omega⟩,⟨1,hp.1⟩,by simp⟩⟩
    letI := (pe hp).addCommGroup
    obtain ⟨tors,faith,t,ht,hit⟩ := props hp (pe hp).addEquiv
    let nt' : Nontrivial (Prufer p hp.1) := ⟨⟨t,0,ht⟩⟩
    let v := ze p
    refine ⟨base v,extR v (Prufer p hp.1),extR v (ℕ → Fin p),
      aug v _,aug v _,by simp [base],freeBase v p np,extension v p tors,
      uni v faith t ht hit,extension v p ?_, infinity v (fun _ => Fin p)⟩
    intro x
    refine ⟨1,funext fun i => ?_⟩
    simp [nsmul_eq_mul]
