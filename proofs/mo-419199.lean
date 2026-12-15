import OMAStatements.S_mo_419199
import Mathlib

open OMA.S_mo_419199
namespace SatProof
noncomputable section
open scoped BigOperators
variable {R : CommRingR} {n : ℕ}

scoped instance (S : CommRingR) : CommRing S.Carrier :=
  letI : Add S.Carrier := ⟨S.add⟩
  letI : Mul S.Carrier := ⟨S.mul⟩
  letI : Neg S.Carrier := ⟨S.neg⟩
  letI : Zero S.Carrier := ⟨S.zero⟩
  letI : One S.Carrier := ⟨S.one⟩
  CommRing.ofMinimalAxioms S.add_assoc S.zero_add S.add_left_neg
    S.mul_assoc S.mul_comm S.one_mul S.left_distrib

lemma z (S : CommRingR) : S.zero = 0 := rfl
lemma o (S : CommRingR) : S.one = 1 := rfl
lemma ad (S : CommRingR) : S.add = (· + ·) := rfl
lemma ml (S : CommRingR) : S.mul = (· * ·) := rfl
lemma ng (S : CommRingR) : S.neg = Neg.neg := rfl

lemma pw (a : R.Carrier) (k : ℕ) : ringPow R a k = a ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ringPow, ml, ih, pow_succ']

variable {a b : R.Carrier}
def unitOf (h : R.mul a b = R.one) : R.Carrierˣ :=
  ⟨a,b,h,(R.mul_comm b a).trans h⟩

lemma zp (h : R.mul a b = R.one) (i : ℤ) :
    ringZPow R a b i = ↑(unitOf h ^ i) := by
  cases i with
  | ofNat m => rw [ringZPow, pw, Int.ofNat_eq_natCast, zpow_natCast]; rfl
  | negSucc m =>
    rw [ringZPow, pw, zpow_negSucc, ← inv_pow]
    rfl

lemma listSum {α M : Type} [DecidableEq α] [AddCommMonoid M] (l : List α)
    (hl : l.Nodup) (f : α → M) : (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp [ih hl.2, hl.1]

lemma rs {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (f : α → R.Carrier) :
    ringSum R (l.map f) = ∑ i ∈ l.toFinset, f i := by
  rw [← listSum l hl]
  generalize l.map f = t
  induction t <;> simp [ringSum, z, ad, *]

lemma isum (f : Fin n → ℤ) :
    intListSum ((List.finRange n).map f) = ∑ i, f i := by
  rw [← List.toFinset_finRange, ← listSum _ (List.nodup_finRange n)]
  generalize (List.finRange n).map f = t
  induction t <;> simp [intListSum, *]

lemma weq (x y : Weight n) : weightEqBool x y = true ↔ x = y := by
  simp [weightEqBool, List.all_eq_true, funext_iff]

abbrev A (S : CommRingR) (m : ℕ) := AddMonoidAlgebra S.Carrier (Weight m)
open AddMonoidAlgebra

def enc (p : LaurentPoly R n) : A R n :=
  ∑ w ∈ p.supp.toFinset, single w (p.coeff w)

lemma ec (p : LaurentPoly R n) (w : Weight n) : (enc p).coeff w = p.coeff w := by
  classical
  by_cases hw : w ∈ p.supp
  · simp [enc, coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]
  · have h : p.coeff w = 0 := by exact of_not_not fun h => hw (p.supp_spec w h)
    simp [enc, coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, hw,h]

lemma ee {p q : LaurentPoly R n} : enc p = enc q ↔ lpEq p q := by
  constructor
  · intro h w
    rw [← ec, h, ec]
  · intro h
    ext w
    rw [ec, ec, h]

lemma em (p q : LaurentPoly R n) : enc (lpMul p q) = enc p * enc q := by
  ext w
  rw [ec]
  change ringSum R (p.supp.map _) = _
  rw [rs _ p.supp_nodup]
  conv_rhs => rw [enc, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_single_mul_apply, ec, ml, add_comm, ← sub_eq_add_neg]
  rfl

lemma ea (p q : LaurentPoly R n) : enc (lpAdd p q) = enc p + enc q := by
  ext w
  simp [ec, lpAdd, ad]

lemma eC (c : R.Carrier) : enc (lpConst R n c) = single 0 c := by
  simp [enc, lpConst, weq]
  rfl

lemma scale (c : R.Carrier) (p : LaurentPoly R n) (w : Weight n) :
    (lpMul (lpConst R n c) p).coeff w = c * p.coeff w := by
  rw [← ec, em, eC, coeff_single_mul_apply, ec, neg_zero, zero_add]

lemma rhoAdd (x y : Weight n) : twoRhoPair (x+y) = twoRhoPair x + twoRhoPair y := by
  simp [twoRhoPair, isum, mul_add, Finset.sum_add_distrib]

lemma delta (h : R.mul a b = R.one) (x y : Weight n) :
    deltaBHalf R a b (x+y) = deltaBHalf R a b x * deltaBHalf R a b y := by
  simp only [deltaBHalf, rhoAdd, neg_add, zp h, zpow_add, Units.val_mul]

lemma stMul (h : R.mul a b = R.one) (p q : LaurentPoly R n) :
    lpEq (satakeTransform R a b (lpMul p q))
      (lpMul (satakeTransform R a b p) (satakeTransform R a b q)) := by
  intro w
  simp only [satakeTransform, lpMul, rs _ p.supp_nodup, ml, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e := delta h i (w-i)
  rw [add_sub_cancel] at e
  change deltaBHalf R a b w * (p.coeff i * q.coeff (w-i)) =
    _ * (deltaBHalf R a b (w-i) * q.coeff (w-i))
  rw [e]
  ring

def evChar (χ : UnramChar R n) : Multiplicative (Weight n) →* R.Carrier where
  toFun x := evalWeight χ x.toAdd
  map_one' := by
    change evalWeight χ 0 = 1
    unfold evalWeight
    generalize List.finRange n = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.foldr_cons, ih]
      exact R.one_mul _
  map_mul' x y := by
    change evalWeight χ (x.toAdd + y.toAdd) = _
    unfold evalWeight
    generalize List.finRange n = l
    induction l with
    | nil => simp [o, ml]
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [ih]
      simp only [Pi.add_apply, zp (χ.mul_inv i),
        zpow_add, Units.val_mul, ml]
      ring

lemma evLp (p : LaurentPoly R n) (χ : UnramChar R n) :
    lpEval p χ = lift R.Carrier R.Carrier (Weight n) (evChar χ) (enc p) := by
  simp only [lpEval, rs _ p.supp_nodup, enc, map_sum, lift_single, smul_eq_mul, ml]
  rfl

lemma eigen (a b : R.Carrier) (p : LaurentPoly R n) (χ : UnramChar R n) :
    heckeEigenval R a b p χ = lpEval (satakeTransform R a b p) χ := by
  simp only [heckeEigenval, lpEval, sphericalVecVal, satakeTransform, ml]
  congr 2
  funext w
  ring

def ones (w : Weight n) := Finset.univ.filter fun i => w i = 1

lemma count (w : Weight n) : weightOnesCount w = (ones w).card := by
  unfold weightOnesCount
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  simp [List.toFinset_filter, ones]

lemma bits (w : Weight n) : isZeroOneWeight w = true ↔ ∀ i, w i = 0 ∨ w i = 1 := by
  simp [isZeroOneWeight, List.all_eq_true]

lemma pairs (s : Finset (Fin n)) :
    2 * (∑ i ∈ s, ((s.filter (i < ·)).card : ℤ)) = (s.card : ℤ) * (s.card - 1 : ℤ) := by
  simp_rw [← Finset.sum_boole]
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ s, ((1 : ℤ) - if i = j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> omega
    _ = _ := by simp [Finset.sum_sub_distrib, hi]

lemma free (w : Weight n) (hw : isZeroOneWeight w = true) :
    (hermiteFreeParams w : ℤ) =
      ∑ i ∈ ones w, ((n : ℤ) - 1 - i.val - ((ones w).filter (i < ·)).card) := by
  have fold (l : List ℕ) : l.foldr Nat.add 0 = l.sum := by
    induction l <;> simp [*]
  unfold hermiteFreeParams
  rw [fold, listSum _ (List.nodup_finRange n), List.toFinset_finRange, Nat.cast_sum]
  unfold ones
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [decide_eq_true_eq]
  split
  · rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    simp only [List.toFinset_filter, List.toFinset_finRange, Bool.and_eq_true, decide_eq_true_eq]
    have eq1 : (Finset.univ.filter fun c : Fin n => i.val < c.val ∧ w c = 0) =
        (Finset.Ioi i).filter (fun c => ¬ w c = 1) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]
      have := (bits w).mp hw c
      omega
    have eq2 : ((Finset.univ.filter fun c => w c = 1).filter (i < ·)) =
        (Finset.Ioi i).filter (fun c => w c = 1) := by
      ext c
      simp [and_comm]
    rw [eq1, eq2]
    have ht := Finset.card_filter_add_card_filter_not (s := Finset.Ioi i) (fun c => w c = 1)
    rw [Fin.card_Ioi] at ht
    omega
  · rfl

lemma exponent (w : Weight n) (hw : isZeroOneWeight w = true) :
    -twoRhoPair w + 2 * (hermiteFreeParams w : ℤ) =
      ((ones w).card : ℤ) * (n - ((ones w).card : ℤ)) := by
  have rh : twoRhoPair w = ∑ i ∈ ones w, ((n : ℤ) - 1 - 2 * i.val) := by
    rw [twoRhoPair, isum, ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases (bits w).mp hw i with h|h <;> simp [h]
  rw [rh, free w hw]
  have e := pairs (ones w)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  linear_combination -e

lemma formula (h : R.mul a b = R.one) (k : ℕ) (hk : k ≤ n) (w : Weight n) :
    (satakeTransform R a b (fundamentalHeckeTk R a n k)).coeff w =
      a ^ (k * (n-k)) * (elemSym R n k).coeff w := by
  simp only [satakeTransform, fundamentalHeckeTk, elemSym, Bool.and_eq_true, decide_eq_true_eq,
    ml, z, o, pw]
  split
  · rename_i e
    have ex := exponent w e.1
    rw [← count, e.2] at ex
    have eq : -twoRhoPair w + 2 * (hermiteFreeParams w : ℤ) = ↑(k * (n-k)) := by
      rw [Nat.cast_mul, Nat.cast_sub hk, ex]
    rw [mul_one, deltaBHalf, zp h, ← sq, ← pow_mul]
    change ↑(unitOf h ^ (-twoRhoPair w)) *
      (↑(unitOf h ^ (2 * hermiteFreeParams w : ℕ)) : R.Carrier) =
      ↑(unitOf h ^ (k * (n-k) : ℕ))
    rw [← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add,
      Nat.cast_mul, Nat.cast_ofNat, eq]
  · simp

lemma actOnes (g : WeylPerm n) (w : Weight n) :
    weightOnesCount (weylAct g w) = weightOnesCount w := by
  rw [count, count]
  apply Finset.card_bij' (fun i _ => g.invFun i) (fun i _ => g.toFun i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change w (g.invFun (g.toFun i)) = 1
    rw [g.left_inv]
    exact (Finset.mem_filter.mp hi).2
  · exact fun i _ => g.right_inv i
  · exact fun i _ => g.left_inv i

lemma symT (h : R.mul a b = R.one) (k : ℕ) (hk : k ≤ n) :
    IsWeylInv (satakeTransform R a b (fundamentalHeckeTk R a n k)) := by
  intro g w
  have bi : isZeroOneWeight (weylAct g w) = true ↔ isZeroOneWeight w = true := by
    rw [bits,bits]
    constructor
    · intro H i
      simpa [weylAct, g.left_inv] using H (g.toFun i)
    · exact fun H i => H _
  simp only [formula h k hk, elemSym, Bool.and_eq_true, bi, actOnes]

def uni (n : ℕ) : Weight n := fun _ => 1

lemma top (h : R.mul a b = R.one) :
    enc (satakeTransform R a b (fundamentalHeckeTk R a n n)) = single (uni n) 1 := by
  ext w
  have ht : weightOnesCount w = n ↔ w = uni n := by
    rw [count]
    conv_lhs => rhs; rw [← Fintype.card_fin n]
    rw [Finset.card_eq_iff_eq_univ]
    simp [ones, Finset.ext_iff, uni, funext_iff]
  rw [ec, formula h n le_rfl, coeff_single, Finsupp.single_apply]
  by_cases e : w = uni n
  · subst w
    simp [elemSym, ht.mpr rfl, bits, uni, o]
  · simp [elemSym, ht, e, Ne.symm e, z]

lemma detC (a b : R.Carrier) (w : Weight n) :
    (satakeTransform R a b (detInv R n)).coeff w =
      if w = -uni n then 1 else 0 := by
  have rh : twoRhoPair (-uni n) = 0 := by
    have e := exponent (uni n) (by simp [bits, uni])
    have f : hermiteFreeParams (uni n) = 0 := by
      unfold hermiteFreeParams
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons i l ih => simp [uni] at *
                       exact ih
    simp [f, ones, uni] at e
    have t := rhoAdd (uni n) (-uni n)
    rw [add_neg_cancel, show twoRhoPair (0 : Weight n) = 0 by rw [twoRhoPair, isum]; simp] at t
    omega
  change R.mul _ (if weightEqBool w (-uni n) then R.one else R.zero) = _
  simp only [weq, ml, o, z]
  split
  · subst w
    rw [deltaBHalf, rh, neg_zero, mul_one]
    rfl
  · simp

lemma detE (a b : R.Carrier) :
    enc (satakeTransform R a b (detInv R n)) = single (-uni n) 1 := by
  ext w
  simp [ec, detC, Finsupp.single_apply, eq_comm]

lemma detSym (a b : R.Carrier) : IsWeylInv (satakeTransform R a b (detInv R n)) := by
  intro g w
  have e : weylAct g w = -uni n ↔ w = -uni n := by
    simp only [funext_iff, weylAct, Pi.neg_apply, uni]
    exact ⟨fun h i => by simpa [g.left_inv] using h (g.toFun i), fun h i => h _⟩
  simp only [detC, e]

open MvPolynomial
abbrev P (S : CommRingR) (m : ℕ) := MvPolynomial (Fin m) S.Carrier

def basisW (i : Fin n) : Weight n := Pi.single i 1

def ev (S : CommRingR) (m : ℕ) : P S m →ₐ[S.Carrier] A S m :=
  aeval fun i => single (basisW i) 1

lemma evC (c : R.Carrier) : ev R n (C c) = single 0 c := by
  rw [ev, aeval_C, coe_algebraMap]
  rfl

lemma evM (d : Fin n →₀ ℕ) (c : R.Carrier) :
    ev R n (monomial d c) = single (fun i => (d i : ℤ)) c := by
  rw [ev, aeval_monomial, coe_algebraMap]
  simp only [Function.comp_apply,
    Finsupp.prod, single_pow, one_pow, prod_single, Finset.prod_const_one,
    single_mul_single, zero_add, mul_one]
  congr 1
  funext i
  simp [Finset.sum_apply, basisW, Pi.single_apply, Finsupp.mem_support_iff]
  aesop

def indW (s : Finset (Fin n)) : Weight n := ∑ i ∈ s, basisW i

lemma indA (s : Finset (Fin n)) (i : Fin n) :
    indW s i = if i ∈ s then 1 else 0 := by
  simp [indW, Finset.sum_apply, basisW, Pi.single_apply]

lemma indOnes (w : Weight n) (hw : isZeroOneWeight w = true) : indW (ones w) = w := by
  funext i
  rcases (bits w).mp hw i with e|e <;> simp [indA, ones, e]

lemma onesInd (s : Finset (Fin n)) : ones (indW s) = s := by
  ext i
  simp [ones, indA]

lemma evE (S : CommRingR) (m k : ℕ) :
    ev S m (esymm (Fin m) S.Carrier k) = enc (elemSym S m k) := by
  ext w
  rw [ec, ev, esymm, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [map_prod, aeval_X, prod_single, Finset.prod_const_one, coeff_single,
    Finsupp.single_apply, elemSym, o, z, Bool.and_eq_true, decide_eq_true_eq, count]
  change (∑ s ∈ Finset.univ.powersetCard k, if indW s = w then (1 : S.Carrier) else 0) = _
  have e (s : Finset (Fin m)) : indW s = w ↔ isZeroOneWeight w = true ∧ s = ones w := by
    constructor
    · rintro rfl
      rw [onesInd, bits]
      exact ⟨fun i => by rw [indA]; split <;> simp, rfl⟩
    · rintro ⟨hw,rfl⟩
      exact indOnes w hw
  by_cases hw : isZeroOneWeight w = true <;> simp [e, hw]

def Good (a b : R.Carrier) (x : A R n) : Prop :=
  ∃ p, InSubalg R n (fundamentalSatakeGens R a b n) p ∧ enc p = x

lemma gc (a b c : R.Carrier) : Good (n := n) a b (single 0 c) :=
  ⟨_, .const c _ (fun _ => rfl), eC c⟩

lemma ga {x y : A R n} (hx : Good a b x) (hy : Good a b y) : Good a b (x+y) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  exact ⟨_, .add hp hq (fun _ => rfl), ea p q⟩

lemma gm {x y : A R n} (hx : Good a b x) (hy : Good a b y) : Good a b (x*y) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  exact ⟨_, .mul hp hq (fun _ => rfl), em p q⟩

lemma ge (h : R.mul a b = R.one) (i : Fin n) :
    Good a b (enc (elemSym R n (i.val+1))) := by
  let k := i.val+1
  let t := satakeTransform R a b (fundamentalHeckeTk R a n k)
  have ht : Good a b (enc t) :=
    ⟨t, .gen t (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
      t (fun _ => rfl), rfl⟩
  let d := k * (n-k)
  have e : single (0 : Weight n) (b^d) * enc t = enc (elemSym R n k) := by
    ext w
    rw [coeff_single_mul_apply, neg_zero, zero_add, ec, ec, formula h k i.isLt,
      ← mul_assoc, ← mul_pow, show b*a = 1 from (unitOf h).inv_val, one_pow, one_mul]
  rw [← e]
  exact gm (gc _ _ _) ht

lemma symmetricGood (h : R.mul a b = R.one) (p : P R n) (hp : p.IsSymmetric) :
    Good a b (ev R n p) := by
  let E := esymmAlgEquiv (Fin n) R.Carrier (Fintype.card_fin n)
  obtain ⟨q,hq⟩ := E.surjective ⟨p,hp⟩
  change Good a b (ev R n (⟨p,hp⟩ : symmetricSubalgebra (Fin n) R.Carrier).val)
  rw [← hq]
  clear hq
  induction q using MvPolynomial.induction_on with
  | C c =>
    have e : (E (C c)).val = C c := congrArg Subtype.val (E.commutes c)
    rw [e, evC]
    exact gc _ _ _
  | add p q hp hq =>
    rw [map_add, Subalgebra.coe_add, map_add]
    exact ga hp hq
  | mul_X p i hp =>
    have e : E (X i) = ⟨esymm (Fin n) R.Carrier (i.val+1), esymm_isSymmetric _ _ _⟩ :=
      E.eq_symm_apply.mp (esymmAlgEquiv_symm_apply R.Carrier (Fintype.card_fin n) i).symm
    rw [map_mul, Subalgebra.coe_mul, map_mul, e]
    apply gm hp
    rw [evE]
    exact ge h i

lemma detGood (a b : R.Carrier) (m : ℕ) :
    Good a b (single (m • (-uni n)) 1) := by
  have ht : Good a b (single (-uni n) 1) :=
    ⟨_, .gen _ List.mem_cons_self _ (fun _ => rfl), detE a b⟩
  induction m with
  | zero => rw [zero_smul]; exact gc _ _ _
  | succ m ih => simpa only [succ_nsmul, single_mul_single, one_mul] using gm ih ht

def shift (m : ℕ) (w : Weight n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (w i + m).toNat)

lemma generate (h : R.mul a b = R.one) (p : LaurentPoly R n) (hp : IsWeylInv p) :
    InSubalg R n (fundamentalSatakeGens R a b n) p := by
  classical
  let s := (enc p).coeff.support
  have mem (w : Weight n) : w ∈ s ↔ p.coeff w ≠ 0 := by
    simp [s, ec]
  have sub : s ⊆ p.supp.toFinset :=
    fun w hw => List.mem_toFinset.mpr (p.supp_spec w ((mem w).mp hw))
  let m := s.sup fun w => Finset.univ.sup fun i => (-w i).toNat
  let q : P R n := ∑ w ∈ s, monomial (shift m w) (p.coeff w)
  have sym : q.IsSymmetric := by
    intro g
    unfold q
    rw [map_sum]
    have perm (g : Equiv.Perm (Fin n)) (w : Weight n) : p.coeff (w ∘ g.symm) = p.coeff w :=
      hp ⟨g,g.symm,g.left_inv,g.right_inv⟩ w
    apply Finset.sum_bij' (fun w _ => w ∘ g.symm) (fun w _ => w ∘ g)
    · intro w hw
      rwa [mem, perm, ← mem]
    · intro w hw
      rw [mem, show p.coeff (w ∘ g) = p.coeff w from perm g.symm w, ← mem]
      exact hw
    · intro w _
      funext i
      simp
    · intro w _
      funext i
      simp
    · intro w _
      rw [rename_monomial, perm]
      apply congrArg (fun d => monomial d (p.coeff w))
      apply Finsupp.ext
      intro i
      rw [Finsupp.mapDomain_equiv_apply]
      rfl
  have eq : ev R n q * single (m • (-uni n)) 1 = enc p := by
    unfold q
    rw [map_sum, Finset.sum_mul]
    trans ∑ w ∈ s, single w (p.coeff w)
    · apply Finset.sum_congr rfl
      intro w hw
      rw [evM, single_mul_single, mul_one]
      congr 1
      funext i
      have bound : (-w i).toNat ≤ m :=
        le_trans (Finset.le_sup (f := fun i => (-w i).toNat) (Finset.mem_univ i))
          (Finset.le_sup (f := fun v : Weight n => Finset.univ.sup fun j => (-v j).toNat) hw)
      change ((w i + m).toNat : ℤ) + (m • (-uni n)) i = w i
      simp only [Pi.smul_apply, Pi.neg_apply, uni, nsmul_eq_mul, mul_neg, mul_one]
      omega
    · apply Finset.sum_subset sub
      intro w _ hw
      rw [mem, not_not] at hw
      simp [hw]
  obtain ⟨r, hr, er⟩ := gm (symmetricGood h q sym) (detGood a b m)
  refine .add hr (.const 0 (lpConst R n 0) (fun _ => rfl)) (ee.mp ?_)
  rw [ea, eC, er, eq]
  simp

def score (w : Weight n) := ∑ r ∈ Finset.range (n+1), prefixSum w r

lemma prefixStep (w : Weight n) (i : Fin n) :
    prefixSum w (i.val+1) = prefixSum w i.val + w i := by
  rw [prefixSum, prefixSum, isum, isum]
  have e : w i = ∑ j : Fin n, if j = i then w j else 0 := by simp
  rw [e]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> omega

lemma domEq {u v : Weight n} (h : DomLe u v) (hs : score v ≤ score u) : u = v := by
  have le : ∀ i ∈ Finset.range (n+1), prefixSum u i ≤ prefixSum v i :=
    fun i hi => h.1 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have he := (Finset.sum_eq_sum_iff_of_le le).mp (le_antisymm (Finset.sum_le_sum le) hs)
  funext i
  have e := he (i.val+1) (Finset.mem_range.mpr (by omega))
  rw [prefixStep, prefixStep, he i.val (Finset.mem_range.mpr (by omega))] at e
  exact add_left_cancel e

lemma lc (a b : R.Carrier) (B : Weight n → LaurentPoly R n)
    (l : List (Weight n × R.Carrier)) (w : Weight n) :
    (linearCombSatake R a b B l).coeff w =
      (l.map fun t => t.2 * (satakeTransform R a b (B t.1)).coeff w).sum := by
  induction l with
  | nil => simp [linearCombSatake, lpConst, z]
  | cons t l ih =>
    change R.add ((lpMul (lpConst R n t.2) (satakeTransform R a b (B t.1))).coeff w)
      ((linearCombSatake R a b B l).coeff w) = _
    rw [ad, ih, scale, List.map_cons, List.sum_cons]

lemma inject (h : R.mul a b = R.one) (B : Weight n → LaurentPoly R n)
    (hb : IsDominanceTriangular R a b B) (l : List (Weight n × R.Carrier))
    (hl : (l.map Prod.fst).Nodup) (hd : ∀ t ∈ l, IsDom t.1)
    (hz : lpEq (linearCombSatake R a b B l) (lpConst R n R.zero)) :
    ∀ t ∈ l, t.2 = R.zero := by
  classical
  intro t ht
  by_contra ht0
  let s := l.toFinset.filter fun x => x.2 ≠ R.zero
  obtain ⟨x, hx, mx⟩ := Finset.exists_max_image s (fun y => score y.1)
    ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht,ht0⟩⟩
  obtain ⟨hxl,hx0⟩ := Finset.mem_filter.mp hx
  have hxm := List.mem_toFinset.mp hxl
  have e := hz x.1
  rw [lc, listSum _ (hl.of_map Prod.fst), Finset.sum_eq_single_of_mem x hxl] at e
  · rw [(hb x.1 (hd x hxm)).2, zp h] at e
    simp only [lpConst, ite_self, z] at e
    apply hx0
    rw [z]
    apply (unitOf h ^ twoRhoPair x.1).isUnit.mul_right_cancel
    rwa [zero_mul]
  · intro y hy he
    by_cases h0 : y.2 = R.zero
    · rw [h0,z,zero_mul]
    have hym := List.mem_toFinset.mp hy
    have H := mx y (Finset.mem_filter.mpr ⟨hy,h0⟩)
    have hy0 : (satakeTransform R a b (B y.1)).coeff x.1 = R.zero := by
      by_contra hh
      exact he (List.inj_on_of_nodup_map hl hym hxm
        (domEq ((hb y.1 (hd y hym)).1 _ hh) H).symm)
    rw [hy0,z,mul_zero]

def v (x y : ℤ) : Weight 2 := fun i => if i.val = 0 then x else y

lemma first (h : R.mul a b = R.one) :
    enc (satakeTransform R a b (fundamentalHeckeTk R a 2 1)) =
      single (v 1 0) a + single (v 0 1) a := by
  let t := satakeTransform R a b (fundamentalHeckeTk R a 2 1)
  unfold enc
  rw [← listSum _ t.supp_nodup]
  have hs : t.supp = [v 0 0, v 1 0, v 0 1, v 1 1] := by
    change [_ , _ , _ , _] = _
    simp only [List.cons.injEq]
    refine ⟨?_,?_,?_,?_,trivial⟩ <;> funext i <;> fin_cases i <;> rfl
  rw [hs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, formula h 1 (by decide : 1 ≤ 2)]
  change single (v 0 0) (a^1 * 0) + (single (v 1 0) (a^1 * 1) +
    (single (v 0 1) (a^1 * 1) + (single (v 1 1) (a^1 * 0) + 0))) = _
  simp

lemma twenty (h : R.mul a b = R.one) :
    enc (satakeTransform R a b (gl2HeckeT20 R a)) =
      single (v 2 0) (a*a) + (single (v 1 1) (a*a + -1) + single (v 0 2) (a*a)) := by
  let t := satakeTransform R a b (gl2HeckeT20 R a)
  unfold enc
  rw [← listSum _ t.supp_nodup]
  have hs : t.supp = [v 2 0, v 1 1, v 0 2] := by
    have e : v 1 1 = fun _ => 1 := by funext i; simp [v]
    rw [e]
    rfl
  rw [hs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  change single (v 2 0) ((b * (b * 1)) * (a*a*(a*a))) +
    (single (v 1 1) (1 * (a*a + -1)) + (single (v 0 2) ((a*(a*1))*1) + 0)) = _
  have aux : b * b * (a*a*(a*a)) = a*a := by
    calc
      _ = (a*b)^2 * (a*a) := by ring
      _ = _ := by rw [show a*b = 1 from h]; simp
  simp [aux]

lemma gl (h : R.mul a b = R.one) :
    lpEq (satakeTransform R a b (gl2HeckeT20 R a))
      (lpAdd
        (lpMul (satakeTransform R a b (fundamentalHeckeTk R a 2 1))
               (satakeTransform R a b (fundamentalHeckeTk R a 2 1)))
        (lpMul (lpConst R 2 (R.neg (R.add (R.mul a a) R.one)))
               (satakeTransform R a b (fundamentalHeckeTk R a 2 2)))) := by
  apply ee.mp
  rw [twenty h, ea, em, em, first h, top h, eC, ng, ad, ml, o]
  have addV (i j k l : ℤ) : v i j + v k l = v (i+k) (j+l) := by
    funext x
    simp [v]
    split <;> simp
  simp only [add_mul, mul_add, single_mul_single, zero_add, mul_one, addV]
  change single (v 2 0) (a*a) + (single (v 1 1) (a*a + -1) + single (v 0 2) (a*a)) =
    (single (v 2 0) (a*a) + single (v 1 1) (a*a) +
    (single (v 1 1) (a*a) + single (v 0 2) (a*a))) + single (uni 2) (-(a*a+1))
  have u : uni 2 = v 1 1 := by funext x; simp [uni,v]
  rw [u]
  simp only [single_add, single_neg]
  abel

end
end SatProof

open SatProof
open scoped SatProof

theorem OMA.solution : type_of% @OMA.S_mo_419199.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R a b h n p q χ
    refine ⟨eigen a b p χ, stMul h p q, ?_⟩
    simp only [eigen, evLp, ee.mpr (stMul h p q), SatProof.em, map_mul, ml]
  · intro R a b h n k hk
    refine ⟨?_, symT h k hk, detSym a b, ?_⟩
    · intro w
      rw [formula h k hk, scale, pw]
    · apply ee.mp
      rw [SatProof.em, top h, detE, eC, AddMonoidAlgebra.single_mul_single, add_neg_cancel, o, one_mul]
  · intro R a b h n p hp
    exact generate h p hp
  · intro R a b h n B hb l hl hd hz
    exact SatProof.inject h B hb l hl hd hz
  · intro R a b h
    exact gl h
