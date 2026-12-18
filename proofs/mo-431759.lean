import OMAStatements.S_mo_431759

open OMA.S_mo_431759

namespace Cartier

variable {k : CommRingK} {n : Nat}

theorem sumEq {f g : Fin n → k.Carrier} (h : ∀ i, f i = g i) :
    ringSum k f = ringSum k g := congrArg (ringSum k) (funext h)

theorem sumAdd (f g : Fin n → k.Carrier) :
    ringSum k (fun i => k.add (f i) (g i)) = k.add (ringSum k f) (ringSum k g) := by
  induction n with
  | zero => exact (k.add_zero _).symm
  | succ n ih =>
    rw [ringSum, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    have inter (a b c d : k.Carrier) :
        k.add (k.add a b) (k.add c d) = k.add (k.add a c) (k.add b d) := by
      rw [k.add_assoc, ← k.add_assoc b, k.add_comm b, k.add_assoc c, k.add_assoc]
    exact inter _ _ _ _

theorem sumZero (k : CommRingK) (n : Nat) :
    ringSum k (fun _ : Fin n => k.zero) = k.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ringSum, ih, k.add_zero]

theorem exchange {m : Nat} (f : Fin m → Fin n → k.Carrier) :
    ringSum k (fun i => ringSum k (fun j => f i j)) =
      ringSum k (fun j => ringSum k (fun i => f i j)) := by
  induction m with
  | zero => exact (sumZero k n).symm
  | succ m ih =>
    rw [ringSum, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), ← sumAdd]
    rfl

theorem swapMul (f g : Fin n → k.Carrier) :
    ringSum k (fun i => k.mul (f i) (g i)) =
      ringSum k (fun i => k.mul (g i) (f i)) :=
  sumEq fun _ => k.mul_comm _ _

theorem dual {H : FinHopfData k n} (h : IsCommHopf k H) :
    IsCommHopf k (dualHopf H) := by
  constructor <;> simp only [dualHopf]
  · intro a b c r
    rw [swapMul, h.comul_coassoc]
  · exact fun a b r => h.comul_cocomm r a b
  · intro a r
    rw [swapMul, h.counit_left]
    simp only [eq_comm]
  · intro r a b c
    rw [swapMul, h.mul_assoc]
  · exact fun r a b => h.mul_comm a b r
  · intro r a
    rw [swapMul, h.unit_left]
    simp only [eq_comm]
  · intro a b p q
    rw [swapMul, h.bialg_mul]
    apply sumEq
    intro i
    rw [exchange]
    exact sumEq fun j => sumEq fun l => sumEq fun s => k.mul_comm _ _
  · intro p q
    rw [swapMul, h.bialg_counit_mul]
  · intro a b
    rw [swapMul, h.bialg_unit]
  · rw [swapMul, h.bialg_counit_unit]
  · intro r t
    rw [k.mul_comm (H.unit r), ← h.antipode_left t r, exchange]
    conv => rhs; rw [exchange]
    apply sumEq
    intro b
    rw [exchange]
    apply sumEq
    intro s
    apply sumEq
    intro a
    rw [k.mul_comm (H.mul a b r), k.mul_comm (H.antipode s a), k.mul_assoc]

theorem cancel (R : CommRingK) (a b c : R.Carrier) :
    R.add a b = R.add a c ↔ b = c := by
  constructor
  · intro h
    have e := congrArg (R.add (R.neg a)) h
    simpa only [← R.add_assoc, R.add_left_neg, R.zero_add] using e
  · intro h
    rw [h]

theorem mulZero (R : CommRingK) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply (cancel R (R.mul a R.zero) _ _).mp
  rw [← R.mul_add, R.add_zero, R.add_zero]

theorem zeroMul (R : CommRingK) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mulZero]

theorem addMul (R : CommRingK) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

theorem mapSum (B : CommAlg k) (f : Fin n → k.Carrier) :
    B.structMap (ringSum k f) = ringSum B.ring (fun i => B.structMap (f i)) := by
  induction n with
  | zero => exact B.map_zero
  | succ n ih =>
    rw [ringSum, B.map_add, ih, ringSum]

theorem unitPair {H : FinHopfData k n} (B : CommAlg k) (f : Fin n → k.Carrier) :
    ringSum B.ring (fun r => B.ring.mul (B.structMap (f r)) (hopfAlgUnit H B r)) =
      B.structMap (ringSum k (fun r => k.mul (H.unit r) (f r))) := by
  rw [swapMul, mapSum]
  exact sumEq fun i => (B.map_mul _ _).symm

theorem expand (R : CommRingK) (a b x y : R.Carrier) :
    R.mul (R.add a x) (R.add b y) =
      R.add (R.mul a b) (R.add (R.add (R.mul x b) (R.mul a y)) (R.mul x y)) := by
  rw [R.mul_add, addMul, addMul, R.add_assoc, R.add_assoc (R.mul x b)]

theorem shift {H : FinHopfData k n} (B : CommAlg k) (h : IsCommHopf k H)
    (x : Fin n → B.ring.Carrier) :
    IsGroupLike H B (fun i => B.ring.add (hopfAlgUnit H B i) (x i)) ↔
      IsMultFormalPoint H B x := by
  unfold IsGroupLike IsMultFormalPoint
  apply and_congr
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    rw [expand]
    simp only [B.ring.mul_add, sumAdd, unitPair, h.bialg_unit, B.map_mul]
    exact cancel B.ring _ _ _
  · simp only [B.ring.mul_add, sumAdd, unitPair, h.bialg_counit_unit, B.map_one]
    rw [← cancel B.ring B.ring.one _ B.ring.zero, B.ring.add_zero]

theorem sumFour (R : CommRingK) (f : Fin 4 → R.Carrier) :
    ringSum R f = R.add (R.add (R.add (f 0) (f 1)) (f 2)) (f 3) := by
  simp only [ringSum, R.zero_add]
  rfl

theorem single (B : CommAlg F4Ring) (f : Fin 4 → B.ring.Carrier)
    (a : Fin 4) (p : Fin 4 → Prop) [DecidablePred p] (h : ∀ i, p i ↔ i = a) :
    ringSum B.ring (fun i => B.ring.mul (B.structMap (if p i then F4Ring.one else F4Ring.zero))
      (f i)) = f a := by
  rw [sumFour]
  match a with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp only [h]
    simp +decide [ B.map_one, B.map_zero, B.ring.one_mul,
      zeroMul, B.ring.zero_add, B.ring.add_zero]

def pw (R : CommRingK) (x : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | m + 1 => R.mul (pw R x m) x

theorem pwAdd (R : CommRingK) (x : R.Carrier) (m n : Nat) :
    pw R x (m + n) = R.mul (pw R x m) (pw R x n) := by
  induction n with
  | zero => exact (R.mul_one _).symm
  | succ n ih => rw [Nat.add_succ, pw, ih, pw, R.mul_assoc]

theorem pwMul (R : CommRingK) (x y : R.Carrier) (m : Nat) :
    pw R (R.mul x y) m = R.mul (pw R x m) (pw R y m) := by
  induction m with
  | zero => exact (R.mul_one _).symm
  | succ n ih =>
    simp only [pw, ih]
    rw [R.mul_assoc, ← R.mul_assoc (pw R y n), R.mul_comm (pw R y n) x,
      R.mul_assoc x, R.mul_assoc]

variable (B : CommAlg F4Ring)

theorem pointMul (x y : Fin 4 → B.ring.Carrier) (r : Fin 4) :
    hopfAlgMul funF4Hopf B x y r = B.ring.mul (x r) (y r) := by
  unfold hopfAlgMul
  refine Eq.trans (b := ringSum B.ring (fun i => B.ring.mul
    (B.structMap (if i = r then F4Ring.one else F4Ring.zero)) (B.ring.mul (x i) (y r)))) ?_ ?_
  · apply sumEq
    intro i
    by_cases h : i = r
    · subst i
      rw [if_pos rfl, B.map_one, B.ring.one_mul]
      exact single B (fun j => B.ring.mul (x r) (y j)) r (fun j => r = j ∧ j = r)
        (fun j => ⟨And.right, fun e => ⟨e.symm, e⟩⟩)
    · rw [if_neg h, B.map_zero, zeroMul, ← sumZero B.ring 4]
      apply sumEq
      intro j
      have e : ¬ (i = j ∧ j = r) := fun t => h (t.1.trans t.2)
      simp only [funF4Hopf, if_neg e, B.map_zero, zeroMul]
  · exact single B _ r (fun i => i = r) (fun _ => Iff.rfl)

theorem pointPow (x : Fin 4 → B.ring.Carrier) (m : Nat) (r : Fin 4) :
    hopfAlgPow funF4Hopf B x m r = pw B.ring (x r) m := by
  induction m with
  | zero => exact B.map_one
  | succ m ih => rw [hopfAlgPow, pointMul, ih, pw]

def coeff (φ : Fin 4 → B.ring.Carrier) (d : Nat) :=
  if h : d < 4 then φ ⟨d, h⟩ else B.ring.zero

theorem polySum (φ : Fin 4 → B.ring.Carrier) (i j : Fin 4) :
    ringSum B.ring (fun r => B.ring.mul (B.structMap (f4TruncPolyHopf.mul i j r)) (φ r)) =
      coeff B φ (i.val + j.val) := by
  unfold coeff
  by_cases h : i.val + j.val < 4
  · rw [dif_pos h]
    exact single B φ ⟨_, h⟩ (fun r => i.val + j.val = r.val)
      (fun r => ⟨fun e => Fin.ext e.symm, fun e => (congrArg Fin.val e).symm⟩)
  · rw [dif_neg h, ← sumZero B.ring 4]
    apply sumEq
    intro r
    have ne : i.val + j.val ≠ r.val := fun e => h (e.symm ▸ r.isLt)
    simp only [f4TruncPolyHopf, if_neg ne, B.map_zero, zeroMul]

theorem unitSum (φ : Fin 4 → B.ring.Carrier) :
    ringSum B.ring (fun r => B.ring.mul (B.structMap (f4TruncPolyHopf.unit r)) (φ r)) =
      φ 0 :=
  single B φ 0 (fun r => r.val = 0)
    (fun _ => ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩)

def powers (t : B.ring.Carrier) (i : Fin 4) := pw B.ring t i.val
def line (t : B.ring.Carrier) (i : Fin 4) := B.ring.mul (B.structMap i) t

theorem homPowers (t : B.ring.Carrier) (ht : pw B.ring t 4 = B.ring.zero) :
    IsHopfAlgHom f4TruncPolyHopf B (powers B t) := by
  constructor
  · intro i j
    rw [polySum]
    unfold powers coeff
    rw [← pwAdd]
    by_cases h : i.val + j.val < 4
    · rw [dif_pos h]
    · rw [dif_neg h]
      have e : i.val + j.val = 4 + (i.val + j.val - 4) := by omega
      rw [e, pwAdd, ht, zeroMul]
  · exact unitSum B _

theorem fromHom (φ : Fin 4 → B.ring.Carrier) (h : IsHopfAlgHom f4TruncPolyHopf B φ) :
    powers B (φ 1) = φ ∧ pw B.ring (φ 1) 4 = B.ring.zero := by
  have m (i : Fin 4) := (h.1 i 1).trans (polySum B φ i 1)
  have e0 : powers B (φ 1) 0 = φ 0 := h.2.symm.trans (unitSum B φ)
  have e1 : powers B (φ 1) 1 = φ 1 := B.ring.one_mul _
  have e2 : powers B (φ 1) 2 = φ 2 :=
    (congrArg (fun a => B.ring.mul a (φ 1)) e1).trans (m 1)
  have e3 : powers B (φ 1) 3 = φ 3 :=
    (congrArg (fun a => B.ring.mul a (φ 1)) e2).trans (m 2)
  refine ⟨?_, (congrArg (fun a => B.ring.mul a (φ 1)) e3).trans (m 3)⟩
  funext i
  match i with
  | ⟨0, _⟩ => exact e0
  | ⟨1, _⟩ => exact e1
  | ⟨2, _⟩ => exact e2
  | ⟨3, _⟩ => exact e3

theorem pointLine (t : B.ring.Carrier) (ht : pw B.ring t 4 = B.ring.zero) :
    IsFaltingsF4DualPoint B (line B t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (unitSum B (line B t)).trans ?_
    change B.ring.mul (B.structMap F4Ring.zero) t = _
    rw [B.map_zero, zeroMul]
  · intro i j
    refine (single B (line B t) (f4Add i j) (fun r => f4Add i j = r)
      (fun _ => eq_comm)).trans ?_
    change B.ring.mul (B.structMap (F4Ring.add i j)) t =
      B.ring.add (B.ring.mul (line B t i) (B.structMap F4Ring.one))
        (B.ring.mul (B.structMap F4Ring.one) (line B t j))
    rw [B.map_add i j, addMul, B.map_one, B.ring.one_mul, B.ring.mul_one]
    rfl
  · intro c a
    change B.ring.mul (B.structMap (F4Ring.mul c a)) t =
      B.ring.mul (B.structMap c) (B.ring.mul (B.structMap a) t)
    rw [B.map_mul c a, B.ring.mul_assoc]
  · funext r
    rw [pointPow, line, pwMul, ht, mulZero]

theorem represent :
    ∃ (toAlg : { x // IsFaltingsF4DualPoint B x } →
               { φ // IsHopfAlgHom f4TruncPolyHopf B φ })
      (ofAlg : { φ // IsHopfAlgHom f4TruncPolyHopf B φ } →
               { x // IsFaltingsF4DualPoint B x }),
      (∀ x, ofAlg (toAlg x) = x) ∧ (∀ φ, toAlg (ofAlg φ) = φ) := by
  refine ⟨fun x => ⟨powers B (x.val 1), homPowers B _ ((pointPow B x.val 4 1).symm.trans
      (congrFun x.property.2.2.2 1))⟩,
    fun φ => ⟨line B (φ.val 1), pointLine B _ (fromHom B _ φ.property).2⟩, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext c
    change B.ring.mul (B.structMap c) (B.ring.mul B.ring.one (x.val 1)) = x.val c
    rw [B.ring.one_mul]
    exact (x.property.2.2.1 c 1).symm.trans (congrArg x.val (F4Ring.mul_one c))
  · intro φ
    apply Subtype.ext
    change powers B (B.ring.mul (B.structMap F4Ring.one) (φ.val 1)) = φ.val
    rw [B.map_one, B.ring.one_mul]
    exact (fromHom B _ φ.property).1

local instance : DecidableEq F2Ring.Carrier := inferInstanceAs (DecidableEq (Fin 2))
local instance : DecidableEq F4Ring.Carrier := inferInstanceAs (DecidableEq (Fin 4))
local instance : DecidableEq (selfAlg F4Ring).ring.Carrier := inferInstanceAs (DecidableEq (Fin 4))

theorem functions₂ : IsCommHopf F2Ring funF2Hopf := by
  constructor <;> decide +kernel

theorem poly₂ : IsCommHopf F2Ring f2TruncPolyHopf := by
  constructor <;> decide +kernel

def iso₂ : HopfIso F2Ring (dualHopf funF2Hopf) f2TruncPolyHopf where
  mat i j := if j.val ≤ i.val then F2Ring.one else F2Ring.zero
  invMat i j := if j.val ≤ i.val then F2Ring.one else F2Ring.zero
  left_inv := by decide
  right_inv := by decide
  map_mul := by decide
  map_unit := by decide
  map_comul := by decide
  map_counit := by decide
  map_antipode := by decide

set_option maxHeartbeats 4000000 in
theorem functions₄ : IsCommHopf F4Ring funF4Hopf := by
  constructor <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem poly₄ : IsCommHopf F4Ring f4TruncPolyHopf := by
  constructor <;> decide +kernel

abbrev D := dualHopf funF4Hopf
abbrev K := selfAlg F4Ring

def scalar (a : F4Ring.Carrier) (r : Fin 4) :=
  if r.val = 0 then a else F4Ring.zero

def prod (x y : Fin 4 → F4Ring.Carrier) (r : Fin 4) : F4Ring.Carrier :=
  ringSum F4Ring (fun i => ringSum F4Ring (fun j =>
    F4Ring.mul (D.mul i j r) (F4Ring.mul (x i) (y j))))

theorem scalarProd (a : F4Ring.Carrier) (z : Fin 4 → F4Ring.Carrier) :
    prod (scalar a) z = fun i => F4Ring.mul a (z i) := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp +decide [prod, sumFour, scalar, D, dualHopf, funF4Hopf,
      F4Ring.one_mul, zeroMul, mulZero, F4Ring.zero_add, F4Ring.add_zero]

theorem square (z : Fin 4 → F4Ring.Carrier) :
    prod z z = scalar (F4Ring.mul (ringSum F4Ring z) (ringSum F4Ring z)) := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp +decide [prod, sumFour, scalar, D, dualHopf, funF4Hopf,
      F4Ring.one_mul, zeroMul, F4Ring.zero_add, F4Ring.add_zero]
    generalize z 0 = a, z 1 = b, z 2 = c, z 3 = d
    revert a b c d
    change ∀ a b c d : Fin 4, _
    decide +kernel

theorem scaleSum (c : F4Ring.Carrier) (f : Fin n → F4Ring.Carrier) :
    ringSum F4Ring (fun i => F4Ring.mul c (f i)) = F4Ring.mul c (ringSum F4Ring f) := by
  induction n with
  | zero => exact (mulZero _ _).symm
  | succ n ih => rw [ringSum, ih, ← F4Ring.mul_add]; rfl

theorem twoStep (z : Fin 4 → F4Ring.Carrier) (c : F4Ring.Carrier) :
    prod (prod (scalar c) z) z =
      scalar (F4Ring.mul c (F4Ring.mul (ringSum F4Ring z) (ringSum F4Ring z))) := by
  rw [scalarProd]
  have e : prod (fun i => F4Ring.mul c (z i)) z = fun r => F4Ring.mul c (prod z z r) := by
    funext r
    unfold prod
    rw [← scaleSum]
    apply sumEq
    intro i
    rw [← scaleSum]
    apply sumEq
    intro j
    rw [F4Ring.mul_assoc c, ← F4Ring.mul_assoc, F4Ring.mul_comm _ c, F4Ring.mul_assoc]
  rw [e, square]
  funext r
  by_cases h : r.val = 0 <;> simp [scalar, h, mulZero]

theorem squarePow (z : Fin 4 → F4Ring.Carrier) :
    hopfAlgPow D K z 2 = scalar (F4Ring.mul (ringSum F4Ring z) (ringSum F4Ring z)) := by
  change prod (prod (scalar F4Ring.one) z) z = _
  rw [twoStep, F4Ring.one_mul]

theorem periodic (z : Fin 4 → F4Ring.Carrier) :
    hopfAlgPow D K z 8 = hopfAlgPow D K z 2 := by
  have field : ∀ a : Fin 4, f4Mul (f4Mul (f4Mul a a) a) a = a := by decide
  have fourth (a : F4Ring.Carrier) :
      F4Ring.mul (F4Ring.mul (F4Ring.mul a a) a) a = a := field a
  change prod (prod (prod (prod (prod (prod (prod (prod (scalar F4Ring.one) z) z)
    z) z) z) z) z) z = prod (prod (scalar F4Ring.one) z) z
  rw [twoStep, F4Ring.one_mul, twoStep, twoStep, twoStep, fourth]

theorem aug (z : Fin 4 → F4Ring.Carrier)
    (h : ringSum F4Ring (fun r => F4Ring.mul (D.counit r) (z r)) = F4Ring.zero) :
    hopfAlgPow D K z 2 = (fun _ => F4Ring.zero) := by
  change ringSum F4Ring (fun r => F4Ring.mul F4Ring.one (z r)) = F4Ring.zero at h
  simp only [F4Ring.one_mul] at h
  refine (squarePow z).trans ?_
  rw [h, mulZero]
  funext r
  simp [scalar]

def X (i : Fin 4) := if i.val = 1 then F4Ring.one else F4Ring.zero

def coord (d : Nat) (r : Fin 4) : Fin 4 := hopfAlgPow f4TruncPolyHopf K X d r

theorem generator :
    hopfAlgPow f4TruncPolyHopf K X 2 ≠ (fun _ => F4Ring.zero) ∧
    hopfAlgPow f4TruncPolyHopf K X 8 = (fun _ => F4Ring.zero) := by
  have h2 : coord 2 2 ≠ 0 := by decide +kernel
  have h8 : ∀ r, coord 8 r = 0 := by decide +kernel
  exact ⟨fun h => h2 (congrFun h 2), funext h8⟩

theorem mapPower {m : Nat} {H : FinHopfData k n} {J : FinHopfData k m}
    (f : HopfRingHom k H J) (x : Fin n → k.Carrier) (d : Nat) :
    f.toFun (hopfAlgPow H (selfAlg k) x d) = hopfAlgPow J (selfAlg k) (f.toFun x) d := by
  induction d with
  | zero => exact f.map_one
  | succ d ih =>
    exact (f.map_mul (hopfAlgPow H (selfAlg k) x d) x).trans
      (congrArg (fun y => hopfAlgMul J (selfAlg k) y (f.toFun x)) ih)

theorem noEmbedding (f : HopfRingHom F4Ring f4TruncPolyHopf D)
    (inj : ∀ x y, f.toFun x = f.toFun y → x = y) : False := by
  apply generator.1
  apply Eq.trans _ generator.2
  apply inj
  exact (mapPower f X 2).trans ((periodic (f.toFun X)).symm.trans (mapPower f X 8).symm)

end Cartier

open Cartier

theorem OMA.solution : type_of% @OMA.S_mo_431759.main := by
  refine ⟨?_, ?_, ⟨functions₂, poly₂, ⟨iso₂⟩⟩, functions₄, poly₄,
    represent, periodic, aug, generator, noEmbedding⟩
  · intro k n H h
    refine ⟨dual h, rfl, fun B φ ψ => ⟨?_, rfl⟩⟩
    constructor
    · exact fun a => ⟨fun i j => (a.1 i j).symm, a.2⟩
    · exact fun a => ⟨fun i j => (a.1 i j).symm, a.2⟩
  · intro k n H B h
    refine ⟨fun x => (shift B h x).mpr, ?_⟩
    intro g hg
    apply (shift B h _).mp
    have e (a b : B.ring.Carrier) :
        B.ring.add a (B.ring.add b (B.ring.neg a)) = b := by
      rw [B.ring.add_comm b, ← B.ring.add_assoc, B.ring.add_comm a,
        B.ring.add_left_neg, B.ring.zero_add]
    simp only [e]
    exact hg
