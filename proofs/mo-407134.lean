import OMAStatements.S_mo_407134
import Mathlib

open OMA.S_mo_407134

namespace ResidueProof

variable (k : FieldData)

lemma az (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

lemma cancel {a b c : k.Carrier} (h : k.add a b = k.add a c) : b = c := by
  have t := congrArg (k.add (k.neg a)) h
  simpa only [← k.add_assoc, k.neg_add, k.zero_add] using t

lemma negEq {a b : k.Carrier} (h : k.add a b = k.zero) : b = k.neg a :=
  cancel k (h.trans ((k.add_comm a _).trans (k.neg_add a)).symm)

lemma step (m : Int) :
    fieldIntCast k (m + 1) = k.add (fieldIntCast k m) k.one := by
  cases m with
  | ofNat n => rfl
  | negSucc n =>
    have h : k.add (fieldNatCast k n) (fieldIntCast k (Int.negSucc n + 1)) = k.zero := by
      cases n with
      | zero => exact k.zero_add k.zero
      | succ n => exact (k.add_comm _ _).trans (k.neg_add (fieldNatCast k (n+1)))
    apply cancel k (a := fieldNatCast k n)
    rw [h, k.add_comm (fieldIntCast k _) k.one, ← k.add_assoc]
    exact ((k.add_comm _ _).trans (k.neg_add (fieldNatCast k (n+1)))).symm

lemma plus (m n : Int) :
    fieldIntCast k (m + n) = k.add (fieldIntCast k m) (fieldIntCast k n) := by
  induction n using Int.induction_on with
  | zero => rw [Int.add_zero]; exact (az k _).symm
  | succ n ih => rw [← Int.add_assoc, step, ih, step, k.add_assoc]
  | pred n ih =>
    apply cancel k (a := k.one)
    rw [k.add_comm k.one, ← step, k.add_comm k.one, k.add_assoc, ← step]
    rw [Int.add_assoc, sub_add_cancel]
    exact ih

lemma minus (m : Int) : fieldIntCast k (-m) = k.neg (fieldIntCast k m) := by
  apply negEq
  rw [← plus, add_neg_cancel]
  rfl

lemma tower (p : Nat) (hp : 2 ≤ p) (d : Int)
    (h : ∀ e : Nat, ((p ^ e : Nat) : Int) ∣ d) : d = 0 := by
  by_contra hd
  have t := Int.natAbs_dvd_natAbs.mpr (h d.natAbs)
  have b := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) t
  exact (Nat.not_le_of_lt (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left hp d.natAbs))) b

lemma mz (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have t := k.left_distrib a k.zero k.zero
  rw [k.zero_add] at t
  exact cancel k (t.symm.trans (az k _).symm)

lemma nz {x y : k.Carrier} (hx : x ≠ k.zero) (hy : y ≠ k.zero) :
    k.mul x y ≠ k.zero := by
  intro h
  apply hy
  rw [← k.one_mul y, ← k.mul_inv x hx, k.mul_comm x (k.inv x),
    k.mul_assoc, h, mz]

lemma factor {x y : k.Carrier} (hx : x ≠ k.zero) (hy : y ≠ k.zero) :
    k.mul (k.inv (k.mul x y)) x = k.inv y := by
  have t : k.mul (k.mul (k.inv (k.mul x y)) x) y = k.one := by
    rw [k.mul_assoc, k.mul_comm, k.mul_inv _ (nz k hx hy)]
  have u := congrArg (fun a => k.mul a (k.inv y)) t
  rw [k.mul_assoc, k.mul_inv y hy, k.one_mul, k.mul_comm, k.one_mul] at u
  exact u

variable {k} (X : SmoothProjCurveData k) (P : X.Point)

def R (x : X.K.Carrier) := X.res P (X.smul (X.K.inv x) (X.d x))

lemma product {x y : X.K.Carrier} (hx : x ≠ X.K.zero) (hy : y ≠ X.K.zero) :
    R X P (X.K.mul x y) = k.add (R X P x) (R X P y) := by
  unfold R
  rw [X.d_mul, X.smul_add, X.res_add, ← X.smul_mul, ← X.smul_mul,
    factor X.K hx hy, X.K.mul_comm x y, factor X.K hy hx, k.add_comm]

lemma unitRes : R X P X.K.one = k.zero := by
  have h := product X P X.K.one_ne_zero X.K.one_ne_zero
  rw [X.K.one_mul] at h
  exact cancel k (h.symm.trans (az k _).symm)

lemma invNZ {x : X.K.Carrier} (hx : x ≠ X.K.zero) : X.K.inv x ≠ X.K.zero := by
  intro h
  apply X.K.one_ne_zero
  rw [← X.K.mul_inv x hx, h, mz]

lemma inverse {x : X.K.Carrier} (hx : x ≠ X.K.zero) :
    R X P (X.K.inv x) = k.neg (R X P x) := by
  have hi := invNZ X hx
  apply negEq
  rw [← product X P hx hi, X.K.mul_inv x hx, unitRes]

lemma powNZ (n : Nat) :
    fieldNatPow X.K (X.uniformizer P) n ≠ X.K.zero := by
  induction n with
  | zero => exact X.K.one_ne_zero
  | succ n ih => exact nz X.K (X.uniformizer_ne_zero P) ih

lemma power (n : Nat) :
    R X P (fieldNatPow X.K (X.uniformizer P) n) =
      fieldIntCast k ((n : Int) * X.ptDeg P) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact unitRes X P
  | succ n ih =>
    rw [fieldNatPow, product X P (X.uniformizer_ne_zero P) (powNZ X P n),
      ih, Nat.cast_succ, add_mul, one_mul, plus, k.add_comm]
    exact congrArg (k.add _) (X.res_dlog_uniformizer P)

lemma zpower (m : Int) :
    R X P (fieldZPow X.K (X.uniformizer P) m) =
      fieldIntCast k (m * X.ptDeg P) := by
  cases m with
  | ofNat n => exact power X P n
  | negSucc n =>
    rw [fieldZPow, inverse X P (powNZ X P (n+1)), power,
      show Int.negSucc n = -((↑(n+1 : Nat)) : Int) by omega, neg_mul, minus]

lemma localRes (L : LineBundleWithConnection X) :
    X.res P L.connForm = fieldIntCast k (L.order P * X.ptDeg P) := by
  obtain ⟨u, η, hu, hη, h⟩ := L.local_regular P
  have hn : fieldZPow X.K (X.uniformizer P) (L.order P) ≠ X.K.zero := by
    cases L.order P with
    | ofNat n => exact powNZ X P n
    | negSucc n => exact invNZ X (powNZ X P (n+1))
  have hr : R X P u = k.zero := X.res_regular P _ (X.regular_dlog_unit P u hu)
  dsimp only at h
  rw [← h, X.res_add, X.res_regular P η hη, az]
  exact (product X P (X.localUnit_ne_zero P u hu) hn).trans (by
    rw [hr, k.zero_add, zpower])

lemma universal (k : FieldData) (X : SmoothProjCurveData k)
    (L : LineBundleWithConnection X) : fieldIntCast k (lineBundleDeg L) = k.zero := by
  have h := X.residue_theorem L.connForm L.support L.support_nodup (by
    intro P hp
    rw [localRes, L.order_zero_outside P hp, zero_mul]
    rfl)
  refine Eq.trans ?_ h
  unfold lineBundleDeg
  generalize L.support = s
  induction s with
  | nil => rfl
  | cons P s ih =>
    rw [List.map_cons, List.map_cons, intListSum, fieldListSum, plus, ih, localRes]

lemma chart (k : FieldData) (m : Int) :
    hasP1Connection k m ↔ fieldIntCast k m = k.zero := by
  constructor
  · rintro ⟨f, g, h⟩
    exact (h (Int.negSucc 0)).symm
  · intro hm
    refine ⟨[], [], ?_⟩
    intro e
    cases e with
    | ofNat n => rfl
    | negSucc n =>
      cases n with
      | zero => exact hm.symm
      | succ n => exact (az k _).symm.trans (k.neg_add k.zero)

end ResidueProof

open ResidueProof

theorem OMA.solution : type_of% @OMA.S_mo_407134.main := by
  refine ⟨universal, ?_, ?_, chart, ?_, tower⟩
  · intro k hk X L
    exact hk _ (universal k X L)
  · intro k p hp X L
    exact (hp.2 _).mp (universal k X L)
  · intro k p hp
    have h := hp.1
    exact ⟨by omega, (chart k _).mpr ((hp.2 _).mpr (dvd_refl _))⟩
