import OMAStatements.S_mo_345818
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_345818

namespace ChernProof

local instance cr (R : CRing) : CommRing R.Carrier :=
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

lemma az (R : CRing) : R.zero = 0 := rfl
lemma ao (R : CRing) : R.one = 1 := rfl
lemma aa (R : CRing) (x y : R.Carrier) : R.add x y = x + y := rfl
lemma am (R : CRing) (x y : R.Carrier) : R.mul x y = x * y := rfl
lemma an (R : CRing) (x : R.Carrier) : R.neg x = -x := rfl

lemma fs (R : CRing) (n : ℕ) (f : Fin n → R.Carrier) :
    finSum R n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum, az]
  | succ n ih => rw [finSum, aa, ih, Fin.sum_univ_castSucc]; rfl

lemma cancel {R : CRing} (hd : OMA.S_mo_345818.IsDomain R) {s a b : R.Carrier}
    (hs : s ≠ R.zero) (h : s * a = s * b) : a = b :=
  sub_eq_zero.mp ((hd.2 s (a - b) (by change s * (a - b) = 0; rw [mul_sub, h, sub_self])).resolve_left hs)

lemma power (R : CRing) (s : R.Carrier) (n : ℕ) : rpow R s n = s ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rpow, am, ih, pow_succ]

section Euler
variable {N : ℕ} (X : ProjCoordRing N) (d : ℕ) (j : Fin (N + 1))

def minor (i : Fin (N + 1)) (v : Fin (N + 1) → X.ring.Carrier) :=
  v i * X.coord j ^ d - v j * X.coord i ^ d

lemma related (v w : Fin (N + 1) → X.ring.Carrier) :
    eulerRel X d v w ↔ ∀ k i, minor X d k i v = minor X d k i w := by
  simp only [eulerRel, eulerSatProp, minor, aa, an, am, power]
  constructor
  · intro h k i
    linear_combination h i k
  · intro h i k
    linear_combination h k i

def coord (i : Fin (N + 1)) : (eulerQuotMod X d).Carrier → X.ring.Carrier :=
  Quotient.lift (minor X d j i) (fun v w h => (related X d v w).mp h j i)

lemma cadd (i : Fin (N + 1)) (u v : (eulerQuotMod X d).Carrier) :
    coord X d j i ((eulerQuotMod X d).add u v) =
      coord X d j i u + coord X d j i v := by
  refine Quotient.inductionOn₂ u v fun a b => ?_
  change minor X d j i (fun k => a k + b k) = minor X d j i a + minor X d j i b
  unfold minor
  ring

lemma cscale (i : Fin (N + 1)) (r : X.ring.Carrier) (u : (eulerQuotMod X d).Carrier) :
    coord X d j i ((eulerQuotMod X d).smul r u) = r * coord X d j i u := by
  refine Quotient.inductionOn u fun a => ?_
  change minor X d j i (fun k => r * a k) = r * minor X d j i a
  unfold minor
  ring

lemma cext (u v : (eulerQuotMod X d).Carrier)
    (h : ∀ k i, coord X d k i u = coord X d k i v) : u = v := by
  revert h
  exact Quotient.inductionOn₂ u v fun a b hab => Quotient.sound ((related X d a b).mpr hab)

lemma etf : IsTorsionFree X.ring (eulerQuotMod X d) := by
  intro r u hr hu
  apply cext
  intro k i
  have he := congrArg (coord X d k i) hu
  have hz : coord X d k i (eulerQuotMod X d).zero = 0 := by
    change minor X d k i (fun _ => 0) = 0
    simp [minor]
  rw [cscale, hz] at he
  rw [hz]
  exact (X.isDomain.2 _ _ he).resolve_left hr

lemma cextAt (hj : X.coord j ≠ X.ring.zero) (u v : (eulerQuotMod X d).Carrier)
    (h : ∀ i : Fin N, coord X d j (j.succAbove i) u = coord X d j (j.succAbove i) v) :
    u = v := by
  have hn : X.coord j ^ d ≠ X.ring.zero := by
    clear h u v
    induction d with
    | zero => exact X.isDomain.1
    | succ m ih =>
      rw [pow_succ]
      exact fun he => hj ((X.isDomain.2 _ _ he).resolve_left ih)
  have he : ∀ i, coord X d j i u = coord X d j i v := by
    have hz : ∀ a, coord X d j j a = 0 := by
      intro a
      refine Quotient.inductionOn a fun b => ?_
      change minor X d j j b = 0
      simp [minor]
    exact Fin.succAboveCases j ((hz u).trans (hz v).symm) h
  have idn (a : (eulerQuotMod X d).Carrier) (k i : Fin (N+1)) :
      X.coord j ^ d * coord X d k i a =
        coord X d j i a * X.coord k ^ d - coord X d j k a * X.coord i ^ d := by
    refine Quotient.inductionOn a fun b => ?_
    change X.coord j ^ d * minor X d k i b =
      minor X d j i b * X.coord k ^ d - minor X d j k b * X.coord i ^ d
    unfold minor
    ring
  apply cext
  intro k i
  apply cancel X.isDomain hn
  rw [idn, idn, he, he]

variable (hj : X.coord j ≠ X.ring.zero)

abbrev S := locRing X.ring X.isDomain (X.coord j) hj
abbrev L := locMod X.ring X.isDomain (X.coord j) hj (eulerQuotMod X d) (etf X d)
abbrev frac := locRingSetoid X.ring X.isDomain (X.coord j) hj
abbrev mfrac := locModSetoid X.ring X.isDomain (X.coord j) hj (eulerQuotMod X d) (etf X d)

def chart : RModHom (S X j hj) (L X d j hj) (freeMod (S X j hj) N) where
  toFun := Quotient.lift
    (fun p : (eulerQuotMod X d).Carrier × ℕ => fun i =>
      Quotient.mk (frac X j hj) (coord X d j (j.succAbove i) p.1, p.2))
    (fun p q h => funext fun i => Quotient.sound (by
      have he := congrArg (coord X d j (j.succAbove i)) h
      rw [cscale, cscale] at he
      change coord X d j (j.succAbove i) p.1 * rpow X.ring (X.coord j) q.2 =
        coord X d j (j.succAbove i) q.1 * rpow X.ring (X.coord j) p.2
      rw [mul_comm, he, mul_comm]))
  map_add := by
    intro a b
    refine Quotient.inductionOn₂ a b fun p q => funext fun i => ?_
    apply congrArg (Quotient.mk (frac X j hj))
    apply Prod.ext
    · change coord X d j (j.succAbove i) ((eulerQuotMod X d).add
        ((eulerQuotMod X d).smul (rpow X.ring (X.coord j) q.2) p.1)
        ((eulerQuotMod X d).smul (rpow X.ring (X.coord j) p.2) q.1)) =
        coord X d j (j.succAbove i) p.1 * rpow X.ring (X.coord j) q.2 +
        coord X d j (j.succAbove i) q.1 * rpow X.ring (X.coord j) p.2
      rw [cadd, cscale, cscale, mul_comm, mul_comm (rpow _ _ p.2)]
    · rfl
  map_smul := by
    intro r a
    refine Quotient.inductionOn₂ r a fun c p => funext fun i => ?_
    exact congrArg (Quotient.mk (frac X j hj))
      (Prod.ext (cscale X d j (j.succAbove i) c.1 p.1) rfl)

lemma chartInj : Function.Injective (chart X d j hj).toFun := by
  intro a b
  refine Quotient.inductionOn₂ a b fun p q h => Quotient.sound ?_
  apply cextAt X d j hj
  intro i
  have he := Quotient.exact (s := frac X j hj)
    (a := (coord X d j (j.succAbove i) p.1, p.2))
    (b := (coord X d j (j.succAbove i) q.1, q.2)) (congrFun h i)
  change coord X d j (j.succAbove i) p.1 * rpow X.ring (X.coord j) q.2 =
    coord X d j (j.succAbove i) q.1 * rpow X.ring (X.coord j) p.2 at he
  rw [cscale, cscale, mul_comm, he, mul_comm]

lemma chartSurj : Function.Surjective (chart X d j hj).toFun := by
  intro w
  have rep (i : Fin N) : ∃ p, Quotient.mk (frac X j hj) p = w i :=
    Quotient.exists_rep (s := frac X j hj) (w i)
  choose p hp using rep
  let m := ∑ i, (p i).2
  let v : Fin N → X.ring.Carrier := fun i => (p i).1 * X.coord j ^ (m - (p i).2)
  let u : Fin (N + 1) → X.ring.Carrier :=
    Fin.insertNth (α := fun _ => X.ring.Carrier) j 0 v
  refine ⟨Quotient.mk (mfrac X d j hj)
    (Quotient.mk (eulerSetoid X d) u, m + d), ?_⟩
  funext i
  rw [← hp i]
  apply Quotient.sound
  change minor X d j (j.succAbove i) u * rpow X.ring (X.coord j) (p i).2 =
    (p i).1 * rpow X.ring (X.coord j) (m + d)
  have hi : (p i).2 ≤ m := Finset.single_le_sum (f := fun k => (p k).2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [minor, u, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    zero_mul, sub_zero, v, power]
  rw [mul_right_comm _ (X.coord j ^ d), mul_assoc (p i).1, ← pow_add,
    Nat.sub_add_cancel hi, pow_add, mul_assoc]

end Euler

lemma isoOfBij {R : CRing} {M P : RMod R} (f : RModHom R M P)
    (hi : Function.Injective f.toFun) (hs : Function.Surjective f.toFun) :
    Nonempty (RModIso R M P) := by
  choose g hg using hs
  exact ⟨⟨f, ⟨g, fun a b => hi (by rw [hg, f.map_add, hg, hg]),
    fun r a => hi (by rw [hg, f.map_smul, hg])⟩,
    fun x => hi (hg _), hg⟩⟩

lemma tfFree {R : CRing} (hd : OMA.S_mo_345818.IsDomain R) (n : ℕ) :
    IsTorsionFree R (freeMod R n) := by
  intro c u hc hu
  funext i
  exact (hd.2 c (u i) (congrFun hu i)).resolve_left hc

lemma tfSum {R : CRing} {U V : RMod R}
    (hu : IsTorsionFree R U) (hv : IsTorsionFree R V) :
    IsTorsionFree R (directSum R U V) := by
  intro c u hc he
  exact Prod.ext (hu c u.1 hc (congrArg Prod.fst he)) (hv c u.2 hc (congrArg Prod.snd he))

lemma tfList {N : ℕ} (X : ProjCoordRing N) (ds : List ℕ) :
    IsTorsionFree X.ring (listDirectSum X.ring (ds.map (eulerQuotMod X))) := by
  induction ds with
  | nil => exact tfFree X.isDomain 0
  | cons d ds ih => exact tfSum (etf X d) ih

lemma intNeg (R : CRing) (n : ℤ) (x : R.Carrier) :
    intSmul R (-n) x = -intSmul R n x := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact (neg_zero : -(0 : R.Carrier) = 0).symm
    | succ m => rfl
  | negSucc m => exact (neg_neg (natSmul R (m + 1) x)).symm

variable {D : ℕ} (A : TruncGradedRing D) (c : A.ring.Carrier)

lemma psum (i n : ℕ) (f : Fin n → A.ring.Carrier) :
    A.proj i (finSum A.ring n f) = finSum A.ring n (fun j => A.proj i (f j)) := by
  induction n with
  | zero => exact A.proj_zero i
  | succ n ih => rw [finSum, A.proj_add, ih, finSum]

lemma homogeneous (a b : ℕ) (x y : A.ring.Carrier) :
    A.proj (a + b) (A.ring.mul (A.proj a x) (A.proj b y)) =
      A.ring.mul (A.proj a x) (A.proj b y) := by
  apply A.ext_proj
  intro r hr
  rw [A.proj_proj]
  split
  · rfl
  next h =>
    rw [A.proj_mul r _ _ hr, fs]
    symm
    rw [az]
    apply Finset.sum_eq_zero
    intro j _
    rw [A.proj_proj, A.proj_proj]
    by_cases hj : j.val = a
    · have hne : r - j.val ≠ b := by omega
      rw [if_neg hne, am, az, mul_zero]
    · rw [if_neg hj, am, az, zero_mul]

lemma component (n : ℕ) : A.proj n (chernInvComp A c n) = chernInvComp A c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [chernInvComp, A.proj_one_zero]
    | succ m =>
      rw [chernInvComp, A.proj_neg, psum]
      apply congrArg A.ring.neg
      apply congrArg (finSum A.ring (m+1))
      funext j
      have he : j.val + 1 + (m - j.val) = m + 1 := by omega
      have hp := homogeneous A (j.val + 1) (m - j.val) c (chernInvComp A c (m - j.val))
      rw [he, ih (m - j.val) (by omega)] at hp
      exact hp

lemma projInv (i : ℕ) (hi : i ≤ D) :
    A.proj i (chernInv A c) = chernInvComp A c i := by
  rw [chernInv, psum, fs, Finset.sum_eq_single (⟨i, by omega⟩ : Fin (D+1))]
  · rw [A.proj_proj, if_pos rfl, component]
  · intro j _ hj
    rw [A.proj_proj, if_neg (show i ≠ j.val from fun he => hj (Fin.ext he.symm)), az]
  · simp

lemma invZero : A.proj 0 (chernInv A c) = A.ring.one := by
  rw [projInv A c 0 (Nat.zero_le _), chernInvComp]

lemma invMul (hc : A.proj 0 c = A.ring.one) :
    A.ring.mul c (chernInv A c) = A.ring.one := by
  apply A.ext_proj
  intro i hi
  rw [A.proj_mul i _ _ hi]
  cases i with
  | zero => simp [finSum, hc, invZero, A.proj_one_zero, A.ring.zero_add, A.ring.one_mul]
  | succ n =>
    rw [fs, Fin.sum_univ_succ, A.proj_one_pos _ (by omega)]
    simp only [Fin.val_zero, Nat.sub_zero, hc, A.ring.one_mul, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub]
    rw [projInv _ _ _ hi, chernInvComp, an, fs, az]
    apply neg_add_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro j _
    rw [projInv A c (n - j.val) (by omega)]

lemma uniqueInv (hc : A.proj 0 c = A.ring.one) (b : A.ring.Carrier)
    (hb : A.ring.mul c b = A.ring.one) : b = chernInv A c := by
  rw [← A.ring.one_mul b, ← invMul A c hc, A.ring.mul_comm c, A.ring.mul_assoc,
    hb, A.ring.mul_comm, A.ring.one_mul]

lemma leading (k : ℕ) (hk : 1 ≤ k) (hD : k ≤ D)
    (hv : ∀ i, 1 ≤ i → i < k → A.proj i c = A.ring.zero) :
    A.proj k (chernInv A c) = A.ring.neg (A.proj k c) := by
  cases k with
  | zero => omega
  | succ n =>
    rw [projInv _ _ _ hD, chernInvComp, fs, Finset.sum_eq_single (Fin.last n)]
    · simp [chernInvComp, am, ao]
    · intro j _ hj
      have hne : j.val ≠ n := fun he => hj (Fin.ext he)
      rw [hv (j.val + 1) (by omega) (by omega), am, az, zero_mul]
    · simp

lemma low (k : ℕ) (hk : 1 ≤ k) (hD : k ≤ D)
    (hv : ∀ i, 1 ≤ i → i < k → A.proj i c = A.ring.zero) :
    (∀ i, 1 ≤ i → i < k → A.proj i (chernInv A c) = A.ring.zero) ∧
    A.proj k (chernInv A c) = A.ring.neg (A.proj k c) := by
  refine ⟨?_, leading A c k hk hD hv⟩
  intro i hi hik
  rw [leading A c i hi (by omega) (fun j hj hji => hv j hj (by omega)),
    hv i hi hik, an, az, neg_zero]

lemma prodZero (x y : A.ring.Carrier) (hx : A.proj 0 x = A.ring.one)
    (hy : A.proj 0 y = A.ring.one) :
    A.proj 0 (A.ring.mul x y) = A.ring.one := by
  rw [A.proj_mul 0 _ _ (Nat.zero_le _)]
  simp [finSum, hx, hy, A.ring.zero_add, A.ring.one_mul]

lemma invOne : chernInv A A.ring.one = A.ring.one :=
  (uniqueInv A _ A.proj_one_zero _ (A.ring.one_mul _)).symm

variable (h : A.ring.Carrier)

lemma twZero (hh : IsDegOne A h) (d : ℕ) : A.proj 0 (twistChern A h d) = A.ring.one := by
  have he : A.proj 0 (natSmul A.ring d h) = A.ring.zero := by
    induction d with
    | zero => exact A.proj_zero 0
    | succ d ih => rw [natSmul, A.proj_add, ih, A.ring.zero_add, hh 0 (by decide)]
  rw [twistChern, intSmul, A.proj_add, A.proj_one_zero, A.proj_neg, he, aa, an, az,
    neg_zero, add_zero]

lemma sumZero (hh : IsDegOne A h) (ds : List ℕ) :
    A.proj 0 (sumTwistChern A h ds) = A.ring.one := by
  induction ds with
  | nil => exact A.proj_one_zero
  | cons d ds ih => exact prodZero A _ _ (twZero A h hh d) ih

lemma resZero (hh : IsDegOne A h) (r : List (List ℕ)) :
    A.proj 0 (resChern A h r) = A.ring.one := by
  cases r with
  | nil => exact A.proj_one_zero
  | cons ds r => exact prodZero A _ _ (sumZero A h hh ds) (invZero A _)

lemma blanks (n : ℕ) (ds : List ℕ) :
    sumTwistChern A h (List.replicate n 0 ++ ds) = sumTwistChern A h ds := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, sumTwistChern, ih, twistChern,
      intSmul, natSmul, aa, an, az, neg_zero, add_zero, A.ring.one_mul]

lemma single (ds : List ℕ) : resChern A h [ds] = sumTwistChern A h ds := by
  rw [resChern, resChern, invOne, A.ring.mul_comm, A.ring.one_mul]

lemma euler (hh : IsDegOne A h) (N d : ℕ) :
    A.ring.mul (resChern A h (eulerRes N d)) (twistChern A h d) = A.ring.one := by
  have hz := blanks A h (N+1) []
  rw [List.append_nil, sumTwistChern] at hz
  rw [eulerRes, resChern, hz, A.ring.one_mul, single, sumTwistChern, sumTwistChern,
    A.ring.mul_comm (twistChern A h d), A.ring.one_mul, A.ring.mul_comm,
    invMul A _ (twZero A h hh d)]

lemma degOne (hh : IsDegOne A h) : A.proj 1 h = h := by
  apply A.ext_proj
  intro i _
  rw [A.proj_proj]
  split
  · rfl
  next hi => exact (hh i hi).symm

lemma koszul (hD : 2 ≤ D) (hh : IsDegOne A h) (N : ℕ) :
    let x := resChern A h [[1,1],[2]]
    let y := resChern A h (directSumRes [[2]] (listDirectSumRes [eulerRes N 1, eulerRes N 1]))
    A.proj 1 x = A.ring.zero ∧ A.proj 2 x = A.ring.mul h h ∧
    A.proj 1 y = A.ring.zero ∧ A.proj 2 y = A.ring.neg (A.ring.mul h h) := by
  intro x y
  let a := twistChern A h 1
  let b := twistChern A h 2
  have ha : A.proj 0 a = A.ring.one := twZero A h hh 1
  have hb : A.proj 0 b = A.ring.one := twZero A h hh 2
  have hx : A.proj 0 x = A.ring.one := resZero A h hh _
  have hx' : x = A.ring.mul (A.ring.mul a a) (chernInv A b) := by
    unfold x
    rw [resChern, single]
    simp only [sumTwistChern, am, ao, mul_one, a, b]
  have hy : y = A.ring.mul b (chernInv A (A.ring.mul a a)) := by
    let zs := List.replicate (N+1) 0
    have hz := blanks A h (N+1) []
    rw [List.append_nil, sumTwistChern] at hz
    change resChern A h [2 :: (zs ++ zs), [1,1]] = _
    rw [resChern, single, sumTwistChern, blanks A h (N+1) zs, hz]
    simp only [sumTwistChern, am, ao, mul_one, a, b]
  have hxy : y = chernInv A x := by
    apply uniqueInv A x hx
    rw [hx', hy]
    have h1 := invMul A b hb
    have h2 := invMul A _ (prodZero A a a ha ha)
    simp only [am, ao] at h1 h2 ⊢
    calc
      _ = (b * chernInv A b) * (a * a * chernInv A (a * a)) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have rel : A.ring.mul x b = A.ring.mul a a := by
    rw [hx', A.ring.mul_assoc, A.ring.mul_comm (chernInv A b), invMul A b hb,
      A.ring.mul_comm, A.ring.one_mul]
  have h1 : A.proj 1 x = A.ring.zero := by
    have he := congrArg (A.proj 1) rel
    rw [A.proj_mul 1 _ _ (by omega), A.proj_mul 1 _ _ (by omega)] at he
    simp only [finSum, Nat.sub_zero, Nat.sub_self, hx, ha, hb,
      am, ao, mul_one, aa, az, zero_add, one_mul] at he
    have he' : A.proj 1 b = A.proj 1 a + A.proj 1 a := by
      simp only [a, b, twistChern, intSmul, natSmul, A.ring.zero_add, A.proj_add,
        A.proj_neg, A.proj_one_pos 1 (by decide)]
      simp only [aa, an]
      ring
    rw [← he'] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  have h2 : A.proj 2 x = A.ring.mul h h := by
    have he := congrArg (A.proj 2) rel
    rw [A.proj_mul 2 _ _ hD, A.proj_mul 2 _ _ hD] at he
    have ha1 : A.proj 1 a = -h := by
      simp only [a, twistChern, intSmul, natSmul, A.ring.zero_add, A.proj_add,
        A.proj_neg, A.proj_one_pos 1 (by decide), degOne A h hh]
      rfl
    have ht : A.proj 2 a = A.ring.zero ∧ A.proj 2 b = A.ring.zero := by
      simp only [a, b, twistChern, intSmul, natSmul, A.ring.zero_add, A.proj_add,
        A.proj_neg, A.proj_one_pos 2 (by decide), hh 2 (by decide)]
      simp [an, az]
    simpa [finSum, ht.1, ht.2, ha1, h1, hb, aa, am, az, ao] using he
  have hv : ∀ i, 1 ≤ i → i < 2 → A.proj i x = A.ring.zero := by
    intro i hi hi'
    rw [show i = 1 by omega, h1]
  have hl := low A x 2 (by decide) hD hv
  rw [hxy, hl.2, h2]
  exact ⟨h1, rfl, hl.1 1 (by decide) (by decide), rfl⟩

lemma hyper (N : ℕ) : IsDegOne (projSpaceChowRing N) (hyperplaneClass N) := by
  intro i hi
  funext m
  change (if m.val = i then (if m.val = 1 then (1 : ℤ) else 0) else 0) = 0
  split
  · rw [if_neg (by omega)]
  · rfl

end ChernProof

open ChernProof

theorem OMA.solution : type_of% @OMA.S_mo_345818.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N X d
    refine ⟨etf X d, ?_, ?_⟩
    · intro j hj
      exact isoOfBij (chart X d j hj) (chartInj X d j hj) (chartSurj X d j hj)
    · intro D A h hh
      exact euler A h hh N d
  · intro N D X A h I ds rest pi k n z hh hk hD hv hz
    have ht : IsTorsionFree X.ring (kerMod X.ring pi) := by
      intro r u hr hu
      exact Subtype.ext (tfFree X.isDomain ds.length r u.1 hr (congrArg Subtype.val hu))
    let c := resChern A h (ds :: rest)
    have hc : A.proj 0 c = A.ring.one := resZero A h hh _
    have hl := low A c k hk hD hv
    refine ⟨_, [] :: ds :: rest, tfSum ht (tfList X ds), rfl, ?_⟩
    have he : resChern A h ([] :: ds :: rest) = chernInv A c := A.ring.one_mul _
    rw [he]
    refine ⟨?_, hl.1, ?_⟩
    · rw [A.ring.mul_comm]
      exact invMul A c hc
    · rw [hl.2, intNeg]
      exact congrArg A.ring.neg hz
  · intro D A c hc
    exact ⟨⟨invMul A c hc, uniqueInv A c hc⟩, low A c⟩
  · intro N hN
    exact koszul (projSpaceChowRing N) (hyperplaneClass N) hN (hyper N) N
