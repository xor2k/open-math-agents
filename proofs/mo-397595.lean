import OMAStatements.S_mo_397595
import Mathlib

open OMA.S_mo_397595
namespace Bridge
noncomputable section
open Classical
variable (K : ComplexExpSystem)
open ComplexExpSystem (cAdd cMul cNeg cInv cZero cOne cConj cReal cI cNormSq cIntPow cNatPow intCast isUnitCircle)

scoped instance realField : Field K.R :=
  @Field.ofMinimalAxioms K.R ⟨K.add⟩ ⟨K.mul⟩ ⟨K.neg⟩
    ⟨fun a => if a = K.zero then K.zero else K.inv a⟩ ⟨K.zero⟩ ⟨K.one⟩
    K.add_assoc K.zero_add K.add_left_neg K.mul_assoc K.mul_comm K.one_mul
    (fun a h => by
      change a ≠ K.zero at h
      change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
      rw [if_neg h, K.mul_inv_cancel _ h])
    (if_pos rfl) K.left_distrib ⟨_, _, K.zero_ne_one⟩

scoped instance realOrder : LinearOrder K.R where
  le := K.le
  le_refl := K.le_refl
  le_trans := K.le_trans
  le_antisymm := K.le_antisymm
  le_total := K.le_total
  toDecidableLE := fun _ _ => Classical.propDecidable _

scoped instance orderedAdd : IsOrderedAddMonoid K.R where
  add_le_add_left _ _ h c := by rw [add_comm _ c, add_comm _ c]; exact K.add_le_add_left _ _ c h

scoped instance ordered : IsStrictOrderedRing K.R := by
  have hp : ∀ a b : K.R, 0 < a → 0 < b → 0 < a * b := fun a b ha hb =>
    lt_of_le_of_ne (K.mul_nonneg _ _ ha.le hb.le) (mul_ne_zero ha.ne' hb.ne').symm
  have h : (0 : K.R) ≤ 1 := by
    rcases le_total (0 : K.R) 1 with h|h
    · exact h
    · simpa using (show (0 : K.R) ≤ (-1) * (-1) from
        K.mul_nonneg _ _ (neg_nonneg.mpr h) (neg_nonneg.mpr h))
  let : ZeroLEOneClass K.R := ⟨h⟩
  exact IsStrictOrderedRing.of_mul_pos hp

lemma rz : K.zero = 0 := rfl
lemma ro : K.one = 1 := rfl
lemma ra (x y : K.R) : K.add x y = x + y := rfl
lemma rn (x : K.R) : K.neg x = -x := rfl
lemma rm (x y : K.R) : K.mul x y = x * y := rfl
lemma rt : K.two = 2 := by change (1 : K.R) + 1 = 2; ring
lemma ri (x : K.R) (hx : x ≠ 0) : K.inv x = x⁻¹ := (if_neg hx).symm
lemma rc (n : ℕ) : K.natCast n = n := by
  induction n with
  | zero => rfl
  | succ n ih => change K.natCast n + 1 = _; rw [ih, Nat.cast_succ]
lemma ric (n : ℤ) : K.intCast n = n := by
  cases n <;> simp [intCast, rc, rn]

lemma normPos (x : K.R × K.R) (hx : x ≠ K.cZero) : 0 < K.cNormSq x := by
  change 0 < x.1 * x.1 + x.2 * x.2
  by_cases h : x.1 = 0
  · have h' : x.2 ≠ 0 := fun e => hx (Prod.ext h e)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h')
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

lemma cinvEq (x : K.R × K.R) (hx : x ≠ K.cZero) :
    K.cMul x (K.cInv x) = K.cOne := by
  have hn := (normPos K x hx).ne'
  simp only [cInv, cMul, rawCMul, cOne, rm, ra, rn, ro, rz, ri K _ hn]
  apply Prod.ext
  · change x.1 * (x.1 * (K.cNormSq x)⁻¹) + -(x.2 * (-x.2 * (K.cNormSq x)⁻¹)) = 1
    rw [← mul_inv_cancel₀ hn]
    unfold cNormSq
    simp only [ra, rm]
    ring
  · dsimp
    ring

def C := K.R × K.R
def q (x : K.R × K.R) : C K := x
lemma inj : Function.Injective (q K) := fun _ _ h => h

scoped instance cfield : Field (C K) := by
  refine @Field.ofMinimalAxioms (C K) ⟨K.cAdd⟩ ⟨K.cMul⟩ ⟨K.cNeg⟩ ⟨K.cInv⟩
    ⟨K.cZero⟩ ⟨K.cOne⟩
    ?_ ?_ ?_ ?_ ?_ ?_ (cinvEq K) ?_ ?_
    ⟨K.cZero, K.cOne, fun h => K.zero_ne_one (congrArg Prod.fst h)⟩
  · change ∀ x y z, K.cAdd (K.cAdd x y) z = K.cAdd x (K.cAdd y z)
    simp [cAdd, rawCAdd, ra, add_assoc]
  · change ∀ x, K.cAdd K.cZero x = x
    simp [cAdd, cZero, rawCAdd, ra, rz]
  · change ∀ x, K.cAdd (K.cNeg x) x = K.cZero
    simp [cAdd, cNeg, cZero, rawCAdd, ra, rn, rz]
  · change ∀ x y z, K.cMul (K.cMul x y) z = K.cMul x (K.cMul y z)
    intros; ext <;> simp [cMul, rawCMul, ra, rn, rm] <;> ring
  · change ∀ x y, K.cMul x y = K.cMul y x
    intros; ext <;> simp [cMul, rawCMul, ra, rn, rm] <;> ring
  · change ∀ x, K.cMul K.cOne x = x
    simp [cMul, rawCMul, cOne, ra, rn, rm, rz, ro]
  · change K.cInv K.cZero = K.cZero
    simp [cInv, cZero, rm, rn, rz]
  · change ∀ x y z, K.cMul x (K.cAdd y z) = K.cAdd (K.cMul x y) (K.cMul x z)
    intros; ext <;> simp [cMul, rawCMul, cAdd, rawCAdd, ra, rn, rm] <;> ring

variable {K}
lemma qz (K) : q K K.cZero = 0 := rfl
lemma qo (K) : q K K.cOne = 1 := rfl
lemma qa (x y) : q K (K.cAdd x y) = q K x + q K y := rfl
lemma qm (x y) : q K (K.cMul x y) = q K x * q K y := rfl
lemma qn (x) : q K (K.cNeg x) = -q K x := rfl
lemma qi (x) : q K (K.cInv x) = (q K x)⁻¹ := rfl
lemma qs (x y) : q K (K.cSub x y) = q K x - q K y := rfl
lemma nz {x} (h : x ≠ K.cZero) : q K x ≠ 0 := fun e => h (inj K e)

variable (K)
def realC : K.R →+* C K where
  toFun x := q K (K.cReal x)
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    change q K (K.cReal (x+y)) = q K (K.cAdd (K.cReal x) (K.cReal y))
    simp [cReal, cAdd, rawCAdd, ra, rz]
  map_mul' x y := by
    change q K (K.cReal (x*y)) = q K (K.cMul (K.cReal x) (K.cReal y))
    simp [cReal, cMul, rawCMul, ra, rn, rm, rz]

lemma qr (x) : q K (K.cReal x) = realC K x := rfl
lemma qint (n) : q K (K.cReal (K.intCast n)) = (n : ℤ) := by rw [qr, ric, map_intCast]
lemma qpow (x n) : q K (K.cNatPow x n) = q K x ^ n := by
  induction n with
  | zero => rw [cNatPow, qo, pow_zero]
  | succ n ih => rw [cNatPow, qm, ih, pow_succ]
lemma qipow (x n) : q K (K.cIntPow x n) = q K x ^ n := by
  cases n <;> simp [cIntPow, qi, qpow, zpow_negSucc]

def e (x : C K) := q K (K.exp x)
lemma qe (x) : q K (K.exp x) = e K (q K x) := rfl
lemma e0 : e K 0 = 1 := congrArg (q K) K.exp_zero
lemma ea (x y) : e K (x+y) = e K x * e K y := congrArg (q K) (K.exp_add x y)
lemma en (x) : e K (-x) = (e K x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ea, neg_add_cancel, e0]
lemma enz (x) : e K x ≠ 0 := by
  have h : e K x * e K (-x) = 1 := by rw [← ea, add_neg_cancel, e0]
  exact left_ne_zero_of_mul (h ▸ one_ne_zero : e K x * e K (-x) ≠ 0)

lemma enat (x : C K) (n : ℕ) : e K (n * x) = e K x ^ n := by
  induction n with
  | zero => simp [e0]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ea, ih, pow_succ]
lemma eint (x : C K) (n : ℤ) : e K (n * x) = e K x ^ n := by
  cases n with
  | ofNat n => simpa using enat K x n
  | negSucc n => rw [zpow_negSucc, ← enat, ← en]; congr 1; push_cast; ring

def P := realC K K.pi * q K K.cI

lemma period (x y : C K) (n : ℤ) (h : x = y + n * (2 * P K)) :
    e K x = e K y := by
  have hp : e K (P K) = -1 := by
    have u : K.cMul (K.cReal K.pi) K.cI = (K.zero,K.pi) := by
      simp [cMul, rawCMul, cReal, cI, ra, rn, rm, rz, ro]
    change q K (K.exp (K.cMul (K.cReal K.pi) K.cI)) = q K (K.cNeg K.cOne)
    rw [u, K.exp_i_pi]
    simp [cNeg, cOne, rn, rz]
  rw [h, ea, eint, two_mul, ea, hp]
  simp

variable (τ : K.R × K.R)
def A (d : ℤ) (c : K.R × K.R) (mn : ℤ × ℤ) (z : K.R × K.R) : C K :=
  -(2 * P K * (mn.2 * (d * q K z - q K c))) - P K * ((d : C K) * mn.2 * mn.2 * q K τ)

lemma ell (d c mn z) :
    q K (ellipticCocycle K τ d c mn z) = e K (A K τ d c mn z) := by
  simp only [ellipticCocycle, qe, qs, qn, qm, qr, ric, rm, rt, map_mul, map_ofNat,
    map_intCast, Int.cast_mul, A, P, mul_assoc]

lemma shift (mn z) : q K (ellShift K τ mn z) =
    q K z + (mn.1 + mn.2 * q K τ) := by
  simp only [ellShift, qa, qm, qint]

lemma ellLaw (d c) (a b : ℤ × ℤ) (z) :
    ellipticCocycle K τ d c (a.1 + b.1, a.2 + b.2) z =
      K.cMul (ellipticCocycle K τ d c a (ellShift K τ b z)) (ellipticCocycle K τ d c b z) := by
  apply inj K
  rw [qm, ell, ell, ell, ← ea]
  apply period K _ _ (a.2 * d * b.1)
  simp only [A, shift, Int.cast_add, Int.cast_mul]
  ring

def B (l : ℤ) (z : K.R × K.R) :=
  K.cMul (K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI) z

lemma ellChange (d c k l mn z) :
    ellipticCocycle K τ d (K.cAdd c (K.cAdd (K.cReal (K.intCast k))
      (K.cMul (K.cReal (K.intCast l)) τ))) mn z =
    K.cMul (ellipticCocycle K τ d c mn z) (K.cMul
      (K.exp (B K l (ellShift K τ mn z))) (K.cInv (K.exp (B K l z)))) := by
  apply inj K
  simp only [ell, qm, qi, qe, ← en, ← ea]
  apply period K _ _ (mn.2 * k - l * mn.1)
  simp only [A, B, P, qa, qm, qr, rm, rt, ric, map_mul, map_intCast, map_ofNat,
    shift, Int.cast_sub, Int.cast_mul]
  ring

lemma productLaw (t : K.R × K.R → K.R × K.R)
    (ht : ∀ mn z, t (ellShift K τ mn z) =
      K.cMul (ellipticCocycle K τ 1 K.cZero mn z) (t z))
    (D : EllipticDivisor K) (mn z) :
    thetaProduct K t D (ellShift K τ mn z) =
      K.cMul (ellipticCocycle K τ (divDeg D) (divAJ K D) mn z) (thetaProduct K t D z) := by
  induction D with
  | nil =>
    apply inj K
    simp [thetaProduct, divDeg, divAJ, qm, qo, ell, A, qz, e0]
  | cons kp D ih =>
    obtain ⟨k,p⟩ := kp
    have hs : K.cSub (ellShift K τ mn z) p = ellShift K τ mn (K.cSub z p) := by
      apply inj K
      simp only [qs, shift]
      ring
    rw [thetaProduct, thetaProduct, hs, ht, ih]
    apply inj K
    simp only [qm, qipow, ell, divDeg, divAJ, mul_zpow, ← eint]
    have ha : A K τ (k + divDeg D)
        (K.cAdd (K.cMul (K.cReal (K.intCast k)) p) (divAJ K D)) mn z =
        k * A K τ 1 K.cZero mn (K.cSub z p) + A K τ (divDeg D) (divAJ K D) mn z := by
      simp only [A, qs, qa, qm, qint, qz, Int.cast_add, Int.cast_one]
      ring
    rw [ha, ea]
    ring

variable {K} {g : ℕ} {Γ : Lattice K g}
abbrev V (K : ComplexExpSystem) (g : ℕ) := Fin g → K.R × K.R

lemma rightAdd (H : HermitianForm K g) (v w u) :
    H.eval v (vecAdd K w u) = K.cAdd (H.eval v w) (H.eval v u) := by
  rw [H.conj_symm, H.add_left, H.conj_symm v w, H.conj_symm v u]
  simp [cConj, rawCConj, cAdd, rawCAdd, ra, rn, add_comm]

lemma rightMul (H : HermitianForm K g) (a v w) :
    H.eval v (vecSmul K a w) = K.cMul (K.cConj a) (H.eval v w) := by
  rw [H.conj_symm, H.smul_left, H.conj_symm v w]
  ext <;> simp [cConj, rawCConj, cMul, rawCMul, ra, rn, rm]; ring

def imag (H : IntegralHermitianForm K g Γ) : RiemannForm K g Γ where
  eval := hermImEval K H.toHermitianForm
  add_left u v w := by unfold hermImEval; rw [H.add_left]; rfl
  smul_real_left r v w := by
    unfold hermImEval
    rw [H.smul_left]
    simp [cMul, rawCMul, cReal, ra, rm, rz]
  skew v w := by unfold hermImEval; rw [H.conj_symm]; rfl
  cplx_compat v w := by
    unfold hermImEval
    rw [H.smul_left, rightMul]
    simp [cI, cConj, rawCConj, cMul, rawCMul, ra, rn, rm, rz, ro]
  int_on_lattice := H.im_int

lemma recover (H : IntegralHermitianForm K g Γ) (v w) :
    riemannHermEval K (imag H) v w = H.eval v w := by
  simp [riemannHermEval, imag, hermImEval, H.smul_left, cI, cMul, rawCMul, ra, rm, rz, ro]

lemma eSmul (E : RiemannForm K g Γ) (a : K.R × K.R) (v w) :
    E.eval (vecSmul K a v) w =
      a.1 * E.eval v w + a.2 * E.eval (vecSmul K K.cI v) w := by
  have h : vecSmul K a v = vecAdd K (vecSmul K (K.cReal a.1) v)
      (vecSmul K (K.cReal a.2) (vecSmul K K.cI v)) := by
    funext j
    simp [vecSmul, vecAdd, cI, cReal, cMul, rawCMul, cAdd, rawCAdd, ra, rm, rn, rz, ro]
  rw [h, E.add_left, E.smul_real_left, E.smul_real_left]
  rfl

def herm (E : RiemannForm K g Γ) : IntegralHermitianForm K g Γ where
  eval := riemannHermEval K E
  add_left u v w := by
    have h : vecSmul K K.cI (vecAdd K u v) =
        vecAdd K (vecSmul K K.cI u) (vecSmul K K.cI v) := by
      funext i
      apply inj K
      simp only [vecAdd, vecSmul, qa, qm, mul_add]
    unfold riemannHermEval
    rw [h, E.add_left, E.add_left]
    rfl
  smul_left a v w := by
    have h : vecSmul K K.cI (vecSmul K a v) = vecSmul K (K.cMul K.cI a) v := by
      funext i
      apply inj K
      simp only [vecSmul, qm, mul_assoc]
    unfold riemannHermEval
    rw [h, eSmul E (K.cMul _ _), eSmul E a]
    ext <;> simp [cMul, rawCMul, cI, ra, rm, rn, rz, ro]; ring
  conj_symm v w := by
    have h : vecSmul K K.cI (vecSmul K K.cI w) = vecSmul K (K.cReal (-1)) w := by
      funext i
      simp [vecSmul, cMul, rawCMul, cI, cReal, ra, rm, rn, rz, ro]
    unfold riemannHermEval
    rw [← E.cplx_compat (vecSmul K K.cI w) v, h, E.smul_real_left,
      E.skew (vecSmul K K.cI v) w, E.skew v w]
    simp [cConj, rawCConj, rn, rm]
  im_int := E.int_on_lattice

abbrev Data (Γ : Lattice K g) := AppellHumbertDatum K g Γ

def F (D : Data Γ) (l v) :=
  K.cAdd (K.cMul (K.cReal K.pi) (D.H.eval v l))
    (K.cMul (K.cReal (K.mul K.pi (K.inv K.two))) (D.H.eval l l))

lemma factor (D : Data Γ) (l v) :
    q K (canonicalCocycle K D l v) = q K (D.α.val l) * e K (q K (F D l v)) := rfl

lemma phase (D : Data Γ) (l m v) :
    q K (K.zero, K.mul K.pi (D.H.eval m l).2) + q K (F D (vecAdd K l m) v) =
    q K (F D l (vecAdd K v m)) + q K (F D m v) := by
  rw [← qa, ← qa]
  apply congrArg (q K)
  unfold F
  rw [rightAdd, D.H.add_left, rightAdd, rightAdd, D.H.add_left, D.H.conj_symm m l]
  have h : K.two ≠ 0 := by rw [rt]; norm_num
  rw [ri K _ h]
  ext <;> simp [cAdd, rawCAdd, cMul, rawCMul, cReal, cConj, rawCConj,
    rt, ra, rm, rn, rz] <;> ring

lemma law (D : Data Γ) : IsFactorOfAutomorphy K g Γ (canonicalCocycle K D) := by
  constructor
  · intro l v hl h
    have hu := congrArg (q K) (D.α.unit l hl)
    rw [qm, qo] at hu
    have ha : q K (D.α.val l) ≠ 0 := by intro he; simp [he] at hu
    have he := congrArg (q K) h
    rw [factor, qz] at he
    exact mul_ne_zero ha (enz K _) he
  · intro l m v hl hm
    have h : D.α.val (vecAdd K l m) = K.cMul (K.cMul (D.α.val m) (D.α.val l))
        (K.exp (K.zero, K.mul K.pi (D.H.eval m l).2)) := by
      have u : vecAdd K l m = vecAdd K m l := by
        funext i; apply inj K; simp only [vecAdd, qa, add_comm]
      rw [u, D.α.mul_law m l hm hl]
    apply inj K
    rw [qm, factor, factor, factor, h, qm, qm, qe, mul_assoc, ← ea, phase, ea]
    ring

def plusH (D T : Data Γ) : IntegralHermitianForm K g Γ where
  eval v w := K.cAdd (D.H.eval v w) (T.H.eval v w)
  add_left u v w := by
    rw [D.H.add_left, T.H.add_left]
    apply inj K
    simp only [qa]; ring
  smul_left a v w := by
    rw [D.H.smul_left, T.H.smul_left]
    apply inj K
    simp only [qa, qm, mul_add]
  conj_symm v w := by
    rw [D.H.conj_symm, T.H.conj_symm]
    simp [cConj, rawCConj, cAdd, rawCAdd, ra, rn, add_comm]
  im_int v w hv hw := by
    obtain ⟨i,hi⟩ := D.H.im_int v w hv hw
    obtain ⟨j,hj⟩ := T.H.im_int v w hv hw
    exact ⟨i+j, by simp [cAdd, rawCAdd, ra, hi, hj, ric]⟩

def plus (D T : Data Γ) : Data Γ where
  H := plusH D T
  α := {
    val := fun l => K.cMul (D.α.val l) (T.α.val l)
    unit := by
      intro l hl
      have h : ∀ x y, K.cConj (K.cMul x y) = K.cMul (K.cConj x) (K.cConj y) := by
        intros; ext <;> simp [cConj, rawCConj, cMul, rawCMul, ra, rn, rm]; ring
      have a := congrArg (q K) (D.α.unit l hl)
      have b := congrArg (q K) (T.α.unit l hl)
      apply inj K
      rw [h]
      simp only [qm, qo] at a b ⊢
      rw [mul_mul_mul_comm, a, b, one_mul]
    mul_law := by
      intro l m hl hm
      rw [D.α.mul_law l m hl hm, T.α.mul_law l m hl hm]
      have h : (K.zero, K.mul K.pi ((plusH D T).eval l m).2) =
          K.cAdd (K.zero, K.mul K.pi (D.H.eval l m).2)
                 (K.zero, K.mul K.pi (T.H.eval l m).2) := by
        simp [plusH, cAdd, rawCAdd, ra, rm, rz, mul_add]
      rw [h]
      apply inj K
      simp only [qm, qe, qa, ea]
      ring }

lemma plusLaw (D T : Data Γ) (l v) :
    canonicalCocycle K (plus D T) l v =
    mulCocycle K (canonicalCocycle K D) (canonicalCocycle K T) l v := by
  have h : q K (F (plus D T) l v) = q K (F D l v) + q K (F T l v) := by
    simp only [F, plus, plusH, qa, qm]
    ring
  apply inj K
  unfold mulCocycle
  rw [qm, factor, factor, factor, h, ea]
  simp only [plus, qm]
  ring

def trivialH (Γ : Lattice K g) : IntegralHermitianForm K g Γ where
  eval _ _ := K.cZero
  add_left _ _ _ := by apply inj K; simp [qa, qz]
  smul_left _ _ _ := by apply inj K; simp [qm, qz]
  conj_symm _ _ := by simp [cConj, rawCConj, cZero, rn, rz]
  im_int _ _ _ _ := ⟨0, by simp [cZero, rz, ric]⟩

def ofChar (χ : LatticeChar K g Γ) : Data Γ where
  H := trivialH Γ
  α := {
    val := χ.val
    unit := χ.unit
    mul_law := by
      intro l m hl hm
      rw [χ.map_add l m hl hm]
      have h : (K.zero, K.mul K.pi ((trivialH Γ).eval l m).2) = K.cZero := by
        simp [trivialH, cZero, rm, rz]
      apply inj K
      simp only [h, qm, qe, qz, e0, mul_one] }

lemma charLaw (χ : LatticeChar K g Γ) (l v) :
    canonicalCocycle K (ofChar χ) l v = χ.val l := by
  apply inj K
  rw [factor]
  simp [ofChar, F, trivialH, qa, qm, qz, e0]

lemma copies (T : Data Γ) (n : ℕ) :
    ∃ S : Data Γ, ∀ v, (S.H.eval v v).1 = ((n : K.R)+1) * (T.H.eval v v).1 := by
  induction n with
  | zero => exact ⟨T, by simp⟩
  | succ n ih =>
    obtain ⟨S,h⟩ := ih
    refine ⟨plus S T, fun v => ?_⟩
    change (S.H.eval v v).1 + (T.H.eval v v).1 = _
    rw [h, Nat.cast_succ]; ring

lemma sumEq (f : Fin g → K.R) : finSumR K f = ∑ i, f i := by
  induction g with
  | zero => simp [finSumR, rz]
  | succ n ih => rw [finSumR, ra, ih, Fin.sum_univ_castSucc]

lemma normLe (v : V K g) (i : Fin g) : K.cNormSq (v i) ≤ vecNormSq K v := by
  rw [vecNormSq, sumEq]
  exact Finset.single_le_sum (f := fun i => K.cNormSq (v i))
    (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ i)

abbrev Index (g : ℕ) := Fin g × Bool
def coord (v : V K g) (j : Index g) := if j.2 then (v j.1).1 else (v j.1).2
def basisV (K : ComplexExpSystem) (j : Index g) : V K g :=
  fun i => if j.1 = i then if j.2 then (1,0) else (0,1) else 0

lemma coordLe (v : V K g) (j : Index g) : coord v j ^ 2 ≤ vecNormSq K v := by
  apply le_trans _ (normLe v j.1)
  unfold coord
  rw [sq]
  split
  · exact le_add_of_nonneg_right (mul_self_nonneg _)
  · exact le_add_of_nonneg_left (mul_self_nonneg _)

lemma expansion (v : V K g) :
    ∑ j : Index g, coord v j • basisV K j = v := by
  funext i
  simp [Fintype.sum_prod_type, Finset.sum_apply, basisV, coord,
    smul_ite, Finset.sum_add_distrib, Prod.mk_add_mk]

def row (H : HermitianForm K g) (w : V K g) : V K g →ₗ[K.R] K.R where
  toFun v := (H.eval v w).1
  map_add' u v := congrArg Prod.fst (H.add_left u v w)
  map_smul' a v := by
    have h : a • v = vecSmul K (K.cReal a) v := by
      funext i
      ext <;> simp [vecSmul, cReal, cMul, rawCMul, ra, rn, rm, rz]
    rw [h, H.smul_left]
    simp [cReal, cMul, rawCMul, ra, rn, rm, rz]

lemma expandRow (H : HermitianForm K g) (v w : V K g) :
    (H.eval v w).1 = ∑ i : Index g, coord v i * (H.eval (basisV K i) w).1 := by
  have h := congrArg (row H w) (expansion v).symm
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  exact h

lemma estimate (H : HermitianForm K g) :
    ∃ b : K.R, ∀ v, -(b * vecNormSq K v) ≤ (H.eval v v).1 := by
  let a := fun i j : Index g => (H.eval (basisV K j) (basisV K i)).1
  refine ⟨∑ i, ∑ j, (a i j ^ 2 + 1), fun v => ?_⟩
  rw [expandRow H v v, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [H.conj_symm v (basisV K i)]
  change _ ≤ coord v i * (H.eval v (basisV K i)).1
  rw [expandRow, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro j _
  change -((a i j ^ 2 + 1) * vecNormSq K v) ≤ coord v i * (coord v j * a i j)
  have h := mul_le_mul_of_nonneg_left (coordLe v j) (sq_nonneg (a i j))
  linarith only [h, coordLe v i, sq_nonneg (coord v i + coord v j * a i j),
    sq_nonneg (coord v i), sq_nonneg (coord v j * a i j)]

lemma polar (T : Data Γ) (ht : IsCoercivePolarization K g Γ T.H) (D : Data Γ) :
    ∃ S : Data Γ, IsPositiveDefinite K g (plus D S).H.toHermitianForm ∧
      IsPositiveDefinite K g S.H.toHermitianForm := by
  obtain ⟨c,hc,h⟩ := ht
  have cp : (0 : K.R) < c := lt_of_le_of_ne hc.1 hc.2
  obtain ⟨b,hb⟩ := estimate D.H.toHermitianForm
  obtain ⟨n,hn⟩ := K.archimedean (b/c)
  change b / c ≤ K.natCast n at hn
  rw [rc] at hn
  have hbc : b ≤ (n : K.R) * c := (div_le_iff₀ cp).mp hn
  obtain ⟨S,hs⟩ := copies T n
  have np : 0 < (n : K.R) + 1 := by positivity
  have vp : ∀ v : V K g, (∃ i, v i ≠ K.cZero) → 0 < vecNormSq K v := by
    rintro v ⟨i,hi⟩
    exact (normPos K _ hi).trans_le (normLe v i)
  refine ⟨S, ?_, ?_⟩
  · intro v hv
    have hh : c * vecNormSq K v ≤ (T.H.eval v v).1 := h v
    have hp : 0 < (D.H.eval v v).1 + (S.H.eval v v).1 := by
      rw [hs]
      linarith only [hb v, mul_le_mul_of_nonneg_right hbc (vp v hv).le,
        mul_le_mul_of_nonneg_left hh np.le, mul_pos cp (vp v hv)]
    exact ⟨hp.le, hp.ne⟩
  · intro v hv
    have hp : 0 < (S.H.eval v v).1 := by
      rw [hs]
      exact mul_pos np ((mul_pos cp (vp v hv)).trans_le (h v))
    exact ⟨hp.le, hp.ne⟩

end
end Bridge
open Bridge

theorem OMA.solution : type_of% @OMA.S_mo_397595.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K g Γ
    exact ⟨fun H => ⟨imag H, fun _ _ => rfl, recover H⟩,
      fun E => ⟨herm E, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  · intro K g Γ
    exact ⟨law, fun D T => ⟨plus D T, fun _ _ => rfl, fun l v _ => plusLaw D T l v⟩,
      fun χ => ⟨ofChar χ, fun _ _ => rfl, fun l v _ => charLaw χ l v⟩⟩
  · intro K g Γ T ht D
    obtain ⟨S,hd,hs⟩ := polar T ht D
    refine ⟨plus D S, S, hd, hs, ?_⟩
    intro l v hl
    have hn := nz ((law S).1 l v hl)
    unfold mulCocycle
    rw [plusLaw]
    apply inj K
    simp only [mulCocycle, invCocycle, qm, qi, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  · intro K g Γ a b
    constructor
    · rintro ⟨h,hn,hh⟩
      refine ⟨fun t v => K.cMul (h v) (t v), ?_, ?_⟩
      · intro t ht l v hl
        dsimp only
        rw [ht l v hl, hh l v hl]
        apply inj K
        simp only [qm, qi]
        have hv := nz (hn v)
        field_simp
      · intro t v
        constructor
        · intro ht
          apply inj K
          simp [qm, ht, qz]
        · intro ht
          have he := congrArg (q K) ht
          rw [qm, qz] at he
          exact inj K ((mul_eq_zero.mp he).resolve_left (nz (hn v)))
    · intro t u ht hu
      constructor
      · intro l v hl _ _
        rw [ht l v hl, hu l v hl]
        apply inj K
        simp only [mulCocycle, invCocycle, qm, qi, mul_inv_rev]
        ring
      · rintro rfl l v hl ha _
        rw [ht l v hl, hu l v hl]
        apply inj K
        simp only [qm, qi, mul_inv_rev]
        have hn := nz ha
        field_simp
  · intro K τ
    refine ⟨ellLaw K τ, ellChange K τ, ?_⟩
    intro t ht
    have hp := productLaw K τ t ht
    refine ⟨fun D mn z _ => hp D mn z, ?_, ?_⟩
    · intro d c
      let D : EllipticDivisor K := [(d-1,K.cZero),(1,c)]
      have hd : divDeg D = d := by simp [D, divDeg]
      have hc : divAJ K D = c := by
        apply inj K
        simp [D, divAJ, qa, qm, qint, qz]
      refine ⟨D,hd,hc,?_⟩
      intro mn z _ _
      simpa only [hd, hc] using hp D mn z
    · intro D k l hd hc
      dsimp only
      intro mn z _
      have h := ellChange K τ 0 K.cZero k l mn z
      have hz : ∀ x, K.cAdd K.cZero x = x := by
        intro x; apply inj K; simp [qa, qz]
      rw [hz] at h
      unfold B at h
      rw [hp, hd, hc, h]
      apply inj K
      have h0 : q K (ellipticCocycle K τ 0 K.cZero mn z) = 1 := by
        simp [ell, A, qz, e0]
      simp only [qm, h0, qe, qn, qi, en, one_mul]
      have hn := enz K (q K (B K l (ellShift K τ mn z)))
      unfold B at hn
      simp only [qm] at hn
      field_simp
