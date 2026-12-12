import OMAStatements.S_mo_158205
import Mathlib

open OMA.S_mo_158205
namespace Alt
noncomputable section


variable (k : FieldStruct)

local instance : Zero k.Carrier := ⟨k.zero⟩
local instance : Add k.Carrier := ⟨k.add⟩
local instance : Neg k.Carrier := ⟨k.neg⟩
instance ringK : CommRing k.Carrier where
  zero := k.zero
  one := k.one
  add := k.add
  neg := k.neg
  mul := k.mul
  add_assoc := k.add_assoc
  add_comm := k.add_comm
  zero_add := k.zero_add
  add_zero a := (k.add_comm _ _).trans (k.zero_add a)
  neg_add_cancel := k.add_left_neg
  mul_assoc := k.mul_assoc
  mul_comm := k.mul_comm
  one_mul := k.one_mul
  mul_one a := (k.mul_comm _ _).trans (k.one_mul a)
  left_distrib := k.left_distrib
  right_distrib a b c := by
    change k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c)
    rw [k.mul_comm, k.left_distrib, k.mul_comm c, k.mul_comm c]
  mul_zero a := by
    have h := k.left_distrib a k.zero k.zero
    rw [k.zero_add] at h
    have t := congrArg (k.add (k.neg (k.mul a k.zero))) h
    rw [← k.add_assoc, k.add_left_neg, k.zero_add] at t
    exact t.symm
  zero_mul a := by
    have h := k.left_distrib a k.zero k.zero
    rw [k.zero_add] at h
    have t := congrArg (k.add (k.neg (k.mul a k.zero))) h
    rw [← k.add_assoc, k.add_left_neg, k.zero_add] at t
    exact (k.mul_comm _ _).trans t.symm
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {k}
local instance (V : KVec k) : Zero V.Carrier := ⟨V.zero⟩
local instance (V : KVec k) : Add V.Carrier := ⟨V.add⟩
local instance (V : KVec k) : Neg V.Carrier := ⟨V.neg⟩
instance grp (V : KVec k) : AddCommGroup V.Carrier where
  zero := V.zero
  add := V.add
  neg := V.neg
  add_assoc := V.add_assoc
  add_comm := V.add_comm
  zero_add := V.zero_add
  add_zero a := (V.add_comm _ _).trans (V.zero_add a)
  neg_add_cancel := V.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

instance modV (V : KVec k) : Module k.Carrier V.Carrier where
  smul := V.smul
  add_smul := V.add_smul
  smul_add := V.smul_add
  mul_smul := V.smul_smul
  one_smul := V.one_smul
  zero_smul x := by
    have h := V.add_smul k.zero k.zero x
    rw [k.zero_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  smul_zero a := by
    have h := V.smul_add a V.zero V.zero
    rw [V.zero_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm

abbrev vec (k : FieldStruct) (M : Type) [AddCommGroup M] [Module k.Carrier M] : KVec k where
  Carrier := M
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  smul_add := smul_add
  add_smul := add_smul
  smul_smul := mul_smul
  one_smul := one_smul _

variable {V W : KVec k}
variable {M N : Type} [AddCommGroup M] [Module k.Carrier M] [AddCommGroup N] [Module k.Carrier N]
def lm (f : M →ₗ[k.Carrier] N) : LinMap (vec k M) (vec k N) :=
  ⟨f, map_zero f, map_add f, map_neg f, map_smul f⟩
def toV (f : M →ₗ[k.Carrier] V.Carrier) : LinMap (vec k M) V :=
  ⟨f, map_zero f, map_add f, map_neg f, map_smul f⟩
def lin (f : LinMap (vec k M) V) : M →ₗ[k.Carrier] V.Carrier :=
  { toFun := f.toFun, map_add' := f.map_add, map_smul' := f.map_smul }

variable {n : ℕ}

lemma sums (k : FieldStruct) (M : Type) [AddCommGroup M] [Module k.Carrier M]
    (f : Fin n → M) : finSum (vec k M) f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_succ, ih]

lemma natK (k : FieldStruct) (n : ℕ) : fieldOfNat k n = (n : k.Carrier) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fieldOfNat, ih, Nat.cast_succ]; rfl

lemma sgn (k : FieldStruct) (n : ℕ) : signK k n = (-1 : k.Carrier)^n := by
  rw [← Nat.mod_add_div n 2, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [Nat.mod_add_div]
  unfold signK
  split
  · rw [show n % 2 = 0 by omega, pow_zero]; rfl
  · rw [show n % 2 = 1 by omega, pow_one]; rfl

lemma fold (f : Fin n → ℕ) (a : ℕ) :
    (List.finRange n).foldl (fun b i => b + f i) a = a + ∑ i, f i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map, Fin.sum_univ_succ, ← add_assoc]
    exact ih (fun i => f i.succ) _

lemma count (p : Fin n → Bool) : finCount p = ∑ i, if p i then 1 else 0 := by
  induction n with
  | zero => simp [finCount]
  | succ n ih => rw [finCount, Fin.sum_univ_succ, ih]

open Equiv
lemma parity (p : Perm (Fin n)) :
    p.sign = (-1 : ℤˣ) ^ invCount p := by
  rw [Perm.sign_eq_prod_prod_Ioi, invCount, fold, zero_add, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [count, ← Finset.prod_pow_eq_pow_sum, show Finset.Ioi i =
      Finset.univ.filter (fun j => i < j) by ext; simp, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  simp only [decide_eq_true_eq, ← Fin.lt_def]
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (p.injective.ne h.ne) with e|e <;> simp [h,e,e.not_gt]
  · simp [h]

def eps (k : FieldStruct) (p : Perm (Fin n)) : k.Carrier := ((p.sign : ℤ) : k.Carrier)
lemma eps_eq (p : Perm (Fin n)) : permSignK k p = eps k p := by
  simp [permSignK, sgn, eps, parity]
lemma eps_mul (p q : Perm (Fin n)) : eps k (p*q) = eps k p * eps k q := by
  simp [eps]
lemma eps_sq (p : Perm (Fin n)) : eps k p * eps k p = 1 := by
  rw [← eps_eq, permSignK, sgn, ← mul_pow, neg_one_mul, neg_neg, one_pow]

def up (p : Perm (Fin n)) : Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

lemma eps_up (p : Perm (Fin n)) : eps k (up p) = eps k p := by
  suffices invCount (up p) = invCount p by simp [eps, parity, this]
  unfold invCount
  rw [fold, fold, Fin.sum_univ_succ]
  simp [finCount, up]
  simp [count]

lemma rot (i : Fin (n+1)) (j : Fin n) : i.cycleRange (faceMap i j) = j.succ := by
  unfold faceMap
  split
  next h =>
    apply Fin.ext
    rw [Fin.coe_cycleRange_of_lt (by exact h)]
    rfl
  next h =>
    rw [Fin.cycleRange_of_gt (by rw [Fin.lt_def]; simp; omega)]
    rfl

def insertP (x : Fin (n+1) × Perm (Fin n)) : Perm (Fin (n+1)) :=
  x.1.cycleRange⁻¹ * up x.2

lemma ins0 (x : Fin (n+1) × Perm (Fin n)) : insertP x 0 = x.1 := by
  apply x.1.cycleRange.injective
  simp [insertP, up, Fin.cycleRange_self]

lemma insS (x : Fin (n+1) × Perm (Fin n)) (j : Fin n) :
    insertP x j.succ = faceMap x.1 (x.2 j) := by
  apply x.1.cycleRange.injective
  simp [insertP, up, rot]

lemma bij : Function.Bijective (@insertP n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i,p⟩ ⟨j,q⟩ h
    have e := congrArg (fun r : Perm (Fin (n+1)) => r 0) h
    change insertP _ 0 = insertP _ 0 at e
    rw [ins0, ins0] at e
    change i = j at e
    subst j
    have t : up p = up q := mul_left_cancel h
    have : p = q := by
      apply Equiv.ext
      intro l
      exact Fin.succ_injective _ (congrArg (fun r : Perm (Fin (n+1)) => r l.succ) t)
    rw [this]
  · simp [Fintype.card_perm, Nat.factorial_succ]

lemma eps_rot (i : Fin (n+1)) : eps k i.cycleRange = (-1 : k.Carrier)^i.val := by
  simp [eps, Fin.sign_cycleRange]

def flipF (x : Fin (n+2) × Fin (n+1)) : Fin (n+2) × Fin (n+1) :=
  if h : x.2.val < x.1.val then (x.2.castSucc, ⟨x.1.val-1, by omega⟩)
  else (x.2.succ, ⟨x.1.val, by omega⟩)

lemma flip_inv (x : Fin (n+2) × Fin (n+1)) : flipF (flipF x) = x := by
  unfold flipF
  split <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> split <;>
    apply Prod.ext <;> apply Fin.ext <;> simp <;> omega

lemma flip_ne (x : Fin (n+2) × Fin (n+1)) : flipF x ≠ x := by
  intro h
  have t := congrArg (fun y : Fin (n+2) × Fin (n+1) => y.1.val) h
  unfold flipF at t
  split at t <;> simp at t <;> omega

lemma face_val (i : Fin (n+1)) (j : Fin n) :
    (faceMap i j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold faceMap
  split <;> rfl

lemma flip_comp (x : Fin (n+2) × Fin (n+1)) :
    faceMap x.1 ∘ faceMap x.2 = faceMap (flipF x).1 ∘ faceMap (flipF x).2 := by
  funext j
  apply Fin.ext
  unfold flipF
  split <;> simp only [Function.comp_apply, face_val, Fin.val_succ, Fin.val_castSucc] <;>
    split_ifs <;> omega

variable (k) (X : SymSimplicialSet)
abbrev F (n : ℕ) := X.obj n →₀ k.Carrier
def b (x : X.obj n) : F k X n := Finsupp.single x 1

variable {k X}
lemma basis {M : Type} [AddCommGroup M] [Module k.Carrier M]
    {f g : F k X n →ₗ[k.Carrier] M} (h : ∀ x, f (b k X x) = g (b k X x)) : f = g := by
  apply Finsupp.lhom_ext
  intro x c
  have e : Finsupp.single x c = c • b k X x := by simp [b, Finsupp.smul_single]
  rw [e, map_smul, map_smul, h]

variable (k X)
def D (n : ℕ) : F k X (n+1) →ₗ[k.Carrier] F k X n :=
  Finsupp.linearCombination _ fun x =>
    ∑ i : Fin (n+2), (-1 : k.Carrier)^i.val • b k X (X.map (faceMap i) x)

lemma db (x : X.obj (n+1)) : D k X n (b k X x) =
    ∑ i : Fin (n+2), (-1 : k.Carrier)^i.val • b k X (X.map (faceMap i) x) := by
  simp [D, b, Finsupp.linearCombination_single]

lemma dd (n : ℕ) (z : F k X (n+2)) : D k X n (D k X (n+1) z) = 0 := by
  suffices (D k X n).comp (D k X (n+1)) = 0 from LinearMap.congr_fun this z
  apply basis
  intro x
  simp only [LinearMap.comp_apply, db, map_sum, map_smul, Finset.smul_sum,
    smul_smul, ← pow_add, ← X.map_comp, LinearMap.zero_apply]
  rw [← Fintype.sum_prod_type']
  apply Finset.sum_involution (fun y _ => flipF y)
  · intro y _
    have e : (-1 : k.Carrier)^((flipF y).1.val + (flipF y).2.val) =
        - (-1 : k.Carrier)^(y.1.val + y.2.val) := by
      unfold flipF
      split <;> simp only [Fin.val_castSucc, Fin.val_succ]
      · rw [show y.1.val + y.2.val = y.2.val + (y.1.val - 1) + 1 by omega, pow_succ]
        simp
      · rw [show y.2.val + 1 + y.1.val = y.1.val + y.2.val + 1 by omega, pow_succ]
        simp
    rw [e, ← flip_comp, neg_smul, add_neg_cancel]
  · exact fun y _ _ => flip_ne y
  · exact fun _ _ => Finset.mem_univ _
  · exact fun y _ => flip_inv y

def raw (x : X.obj n) : F k X n :=
  ∑ p : Perm (Fin (n+1)), eps k p • b k X (X.map p x)

lemma shift (x : X.obj (n+1)) (i : Fin (n+2)) :
    (∑ p : Perm (Fin (n+2)), eps k p • ((-1 : k.Carrier)^i.val •
      b k X (X.map (p ∘ faceMap i) x))) =
    ∑ p : Perm (Fin (n+2)), eps k p • b k X (X.map (p ∘ Fin.succ) x) := by
  symm
  refine Fintype.sum_equiv (Equiv.mulRight i.cycleRange) _ _ ?_
  intro p
  change _ = eps k (p * i.cycleRange) • (_ • b k X (X.map ((p * i.cycleRange) ∘ faceMap i) x))
  rw [show (p * i.cycleRange) ∘ faceMap i = p ∘ Fin.succ by funext l; simp [rot],
    eps_mul, ← eps_rot, smul_smul, mul_assoc, eps_sq, mul_one]

lemma expand (x : X.obj (n+1)) :
    (∑ p : Perm (Fin (n+2)), eps k p • b k X (X.map (p ∘ Fin.succ) x)) =
    ∑ i : Fin (n+2), (-1 : k.Carrier)^i.val • raw k X (X.map (faceMap i) x) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective insertP bij), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [raw, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change eps k (insertP (i,p)) • b k X (X.map (insertP (i,p) ∘ Fin.succ) x) = _
  rw [show insertP (i,p) ∘ Fin.succ = faceMap i ∘ p by funext j; exact insS _ _,
    X.map_comp, smul_smul, ← eps_rot]
  have e : eps k i.cycleRange⁻¹ = eps k i.cycleRange := by
    rw [← one_mul (eps k i.cycleRange⁻¹), ← eps_sq (k := k) i.cycleRange, mul_assoc,
      ← eps_mul, mul_inv_cancel, show eps k (1 : Perm (Fin (n+2))) = 1 by simp [eps], mul_one]
  simp only [insertP, eps_mul, eps_up, e]

lemma draw (x : X.obj (n+1)) :
    D k X n (raw k X x) =
    ((n+2 : ℕ) : k.Carrier) • (∑ i : Fin (n+2), (-1 : k.Carrier)^i.val •
      raw k X (X.map (faceMap i) x)) := by
  rw [raw, map_sum]
  simp only [map_smul, db, Finset.smul_sum, ← X.map_comp]
  rw [Finset.sum_comm]
  simp_rw [shift, expand]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k.Carrier,
    Finset.smul_sum]

def P (n : ℕ) : F k X n →ₗ[k.Carrier] F k X n :=
  Finsupp.linearCombination _ fun x => k.inv ((n+1).factorial : k.Carrier) • raw k X x

lemma pb (x : X.obj n) : P k X n (b k X x) =
    k.inv ((n+1).factorial : k.Carrier) • raw k X x := by
  simp [P, b, Finsupp.linearCombination_single]

lemma orient (x : X.obj n) (p : Perm (Fin (n+1))) :
    P k X n (b k X (X.map p x)) = eps k p • P k X n (b k X x) := by
  rw [pb, pb, smul_comm (eps k p)]
  congr 1
  unfold raw
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ ?_
  intro r
  change _ = eps k p • eps k (p*r) • b k X (X.map (p ∘ r) x)
  rw [X.map_comp, eps_mul, smul_smul, ← mul_assoc, eps_sq, one_mul]

variable {k}
lemma norm (hk : IsCharZero k) (n : ℕ) :
    (n.factorial : k.Carrier) * k.inv (n.factorial : k.Carrier) = 1 :=
  k.mul_inv_cancel _ (by rw [← natK]; exact hk _ (Nat.factorial_pos n))

lemma fixP (hk : IsCharZero k) {M : Type} [AddCommGroup M] [Module k.Carrier M]
    (L : F k X n →ₗ[k.Carrier] M)
    (h : ∀ (x : X.obj n) (p : Perm (Fin (n+1))),
      L (b k X (X.map p x)) = eps k p • L (b k X x)) (z : F k X n) :
    L (P k X n z) = L z := by
  suffices L.comp (P k X n) = L from LinearMap.congr_fun this z
  apply basis
  intro x
  simp only [LinearMap.comp_apply, pb, raw, map_smul, map_sum, h, smul_smul, eps_sq, one_smul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul k.Carrier, smul_smul, mul_comm, norm hk, one_smul]

lemma dp (hk : IsCharZero k) (n : ℕ) (z : F k X (n+1)) :
    D k X n (P k X (n+1) z) = P k X n (D k X n z) := by
  suffices (D k X n).comp (P k X (n+1)) = (P k X n).comp (D k X n) from
    LinearMap.congr_fun this z
  apply basis
  intro x
  have e : k.inv ((n+2).factorial : k.Carrier) * ((n+2 : ℕ) : k.Carrier) =
      k.inv ((n+1).factorial : k.Carrier) := by
    calc
      _ = k.inv ((n+2).factorial : k.Carrier) * ((n+2 : ℕ) : k.Carrier) *
          ((↑(n+1).factorial : k.Carrier) * k.inv ((n+1).factorial : k.Carrier)) := by
          rw [norm hk, mul_one]
      _ = _ := by
        rw [← mul_assoc, mul_assoc (k.inv _), ← Nat.cast_mul, ← Nat.factorial_succ,
          mul_comm (k.inv _), norm hk, one_mul]
  simp only [LinearMap.comp_apply, pb, db, map_smul, draw, map_sum, smul_smul, e]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, mul_comm]

lemma p0 (hk : IsCharZero k) (z : F k X 0) : P k X 0 z = z := by
  apply fixP X hk (LinearMap.id : F k X 0 →ₗ[k.Carrier] F k X 0) _ z
  intro x p
  have e : p = 1 := Equiv.ext fun i => Fin.ext (by omega)
  rw [e, show eps k (1 : Perm (Fin 1)) = 1 by simp [eps], one_smul]
  change b k X (X.map id x) = _
  rw [X.map_id]; rfl

abbrev R (n : ℕ) : SymSimplicialSet where
  obj m := Fin (m+1) → Fin (n+1)
  map g f := f ∘ g
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable (k)
def E (x : X.obj n) (m : ℕ) : F k (R n) m →ₗ[k.Carrier] F k X m :=
  Finsupp.linearCombination _ fun f => b k X (X.map f x)

variable {m : ℕ}
lemma eb (x : X.obj n) (f : (R n).obj m) :
    E k X x m (b k (R n) f) = b k X (X.map f x) := by
  simp [E,b,Finsupp.linearCombination_single]

lemma de (x : X.obj n) (z : F k (R n) (m+1)) :
    D k X m (E k X x (m+1) z) = E k X x m (D k (R n) m z) := by
  suffices (D k X m).comp (E k X x (m+1)) = (E k X x m).comp (D k (R n) m) from
    LinearMap.congr_fun this z
  apply basis
  intro f
  simp only [LinearMap.comp_apply, eb, db, map_sum, map_smul, ← X.map_comp]


def u (n : ℕ) := b k (R n) (n := n) id

lemma eu (x : X.obj n) : E k X x n (u k n) = b k X x := by
  rw [u, eb, X.map_id]

lemma ep (x : X.obj n) : E k X x n (P k (R n) n (u k n)) = P k X n (b k X x) := by
  simp only [u, pb, raw, map_sum, map_smul, eb]
  rfl

def cone (n m : ℕ) : F k (R n) m →ₗ[k.Carrier] F k (R n) (m+1) :=
  Finsupp.linearCombination _ fun f => b k (R n) (n := m+1) (Fin.cons 0 f)

lemma cb (f : (R n).obj m) : cone k n m (b k (R n) f) =
    b k (R n) (n := m+1) (Fin.cons 0 f) := by
  simp [cone,b,Finsupp.linearCombination_single]

lemma dc (z : F k (R n) (m+1)) :
    D k (R n) (m+1) (cone k n (m+1) z) = z - cone k n m (D k (R n) m z) := by
  suffices (D k (R n) (m+1)).comp (cone k n (m+1)) =
      LinearMap.id - (cone k n m).comp (D k (R n) m) from LinearMap.congr_fun this z
  apply basis
  intro f
  have a : (R n).map (faceMap (0 : Fin (m+3))) (Fin.cons 0 f) = f := by
    funext j
    change (Fin.cons 0 f : Fin (m+3) → Fin (n+1)) (faceMap (0 : Fin (m+3)) j) = f j
    rw [show faceMap (0 : Fin (m+3)) j = j.succ by apply Fin.ext; simp [face_val]]
    simp
  have c (i : Fin (m+2)) : (R n).map (faceMap i.succ) (Fin.cons 0 f) =
      Fin.cons 0 ((R n).map (faceMap i) f) := by
    have e (j : Fin (m+1)) : faceMap i.succ j.succ = (faceMap i j).succ := by
      apply Fin.ext
      simp only [face_val, Fin.val_succ, Nat.succ_lt_succ_iff]
      split <;> rfl
    funext j
    change (Fin.cons 0 f : Fin (m+3) → Fin (n+1)) (faceMap i.succ j) = _
    cases j using Fin.cases
    · rw [show faceMap i.succ 0 = 0 by apply Fin.ext; simp [face_val]]
      simp
    · rw [e]
      simp
  simp only [LinearMap.comp_apply, cb, db, LinearMap.sub_apply, LinearMap.id_apply,
    map_sum, map_smul]
  change (Fin.cons 0 f : Fin (m+3) → Fin (n+1)) ∘ faceMap (0 : Fin (m+3)) = f at a
  change ∀ i : Fin (m+2), (Fin.cons 0 f : Fin (m+3) → Fin (n+1)) ∘ faceMap i.succ =
    (Fin.cons 0 (f ∘ faceMap i) : Fin (m+2) → Fin (n+1)) at c
  rw [Fin.sum_univ_succ, a]
  simp [c, pow_succ, Finset.sum_neg_distrib, sub_eq_add_neg]

def liftH (w : F k (R n) (n+1)) : F k X n →ₗ[k.Carrier] F k X (n+1) :=
  Finsupp.linearCombination _ fun x => E k X x (n+1) w

lemma hb (w : F k (R n) (n+1)) (x : X.obj n) :
    liftH k X w (b k X x) = E k X x (n+1) w := by
  simp [liftH,b,Finsupp.linearCombination_single]

def w : (n : ℕ) → F k (R n) (n+1)
  | 0 => 0
  | n+1 => cone k (n+1) (n+1) (P k (R (n+1)) (n+1) (u k (n+1)) - u k (n+1) -
      liftH k (R (n+1)) (w n) (D k (R (n+1)) n (u k (n+1))))

def H (n : ℕ) := liftH k X (w k n)

lemma eh (x : X.obj n) (z : F k (R n) m) :
    E k X x (m+1) (H k (R n) m z) = H k X m (E k X x m z) := by
  suffices (E k X x (m+1)).comp (H k (R n) m) = (H k X m).comp (E k X x m) from
    LinearMap.congr_fun this z
  apply basis
  intro f
  simp only [LinearMap.comp_apply, H, hb, eb]
  suffices (E k X x (m+1)).comp (E k (R n) f (m+1)) =
      E k X (X.map f x) (m+1) from LinearMap.congr_fun this _
  apply basis
  intro g
  simp only [LinearMap.comp_apply, eb, ← X.map_comp]


lemma h0 (z : F k X 0) : H k X 0 z = 0 := by
  suffices H k X 0 = 0 from LinearMap.congr_fun this z
  apply basis
  intro x
  rw [H, hb, w, map_zero]; rfl

variable {k}
lemma dh (hk : IsCharZero k) (n : ℕ) (z : F k X (n+1)) :
    D k X (n+1) (H k X (n+1) z) + H k X n (D k X n z) = P k X (n+1) z - z := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    suffices (D k X (n+1)).comp (H k X (n+1)) + (H k X n).comp (D k X n) =
        P k X (n+1) - LinearMap.id from LinearMap.congr_fun this z
    apply basis
    intro x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    let Y := R (n+1)
    have cyc : D k Y n (P k Y (n+1) (u k (n+1)) - u k (n+1) -
        H k Y n (D k Y n (u k (n+1)))) = 0 := by
      rw [map_sub, map_sub, dp Y hk]
      cases n with
      | zero => rw [h0, map_zero, p0 Y hk, sub_self, sub_zero]
      | succ l =>
        have t := ih l (Nat.lt_succ_self l) Y (D k Y (l+1) (u k (l+2)))
        rw [dd, map_zero, add_zero] at t
        rw [t, sub_self]
    rw [show H k X (n+1) (b k X x) = E k X x (n+2) (w k (n+1)) from hb _ _ _ _,
      de, w, dc]
    unfold H at cyc
    rw [cyc, map_zero, sub_zero, map_sub, map_sub, ep, eu]
    change _ - E k X x _ (H k Y n _) + _ = _
    rw [eh, ← de, eu, sub_add_cancel]

variable (k)
abbrev C : OMA.S_mo_158205.ChainComplex k where
  obj n := vec k (F k X n)
  d n := lm (D k X n)
  d_comp_d := dd k X

def gen (n : ℕ) (x : X.obj n) : ((C k X).obj n).Carrier := b k X x

lemma extL {f g : LinMap V W} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

lemma sing : IsSingChainComplex X (C k X) (gen k X) := by
  constructor
  · intro n V φ
    let L := Finsupp.linearCombination k.Carrier φ
    refine ⟨toV (V := V) L, ?_, ?_⟩
    · intro x
      change L (b k X x) = _
      simp [L,b,Finsupp.linearCombination_single]
    · intro M h
      have t : (lin M : F k X n →ₗ[k.Carrier] V.Carrier) = L := by
        apply basis
        intro x
        rw [show lin M (b k X x) = φ x from h x]
        simp [L,b,Finsupp.linearCombination_single]
      exact extL k (fun z => LinearMap.congr_fun t z)
  · intro n x
    simp_rw [sgn]
    exact (db k X x).trans (sums k (F k X n) _).symm

variable {k}
abbrev B (k : FieldStruct) (X : SymSimplicialSet) (n : ℕ) := LinearMap.range (P k X n)

lemma pid (hk : IsCharZero k) (x : B k X n) : P k X n x.val = x.val := by
  obtain ⟨x,y,rfl⟩ := x
  exact fixP X hk (P k X n) (orient k X) y

abbrev A (hk : IsCharZero k) : OMA.S_mo_158205.ChainComplex k where
  obj n := vec k (B k X n)
  d n := lm (((D k X n).comp (B k X (n+1)).subtype).codRestrict (B k X n) (by
    intro x
    exact ⟨D k X n x.val, (dp X hk n x.val).symm.trans (congrArg (D k X n) (pid X hk x))⟩))
  d_comp_d n x := Subtype.ext (dd k X n x.val)

def Q (hk : IsCharZero k) : ChainMap (C k X) (A X hk) where
  f n := lm (P k X n).rangeRestrict
  comm n x := Subtype.ext (dp X hk n x)

def G (hk : IsCharZero k) : ChainMap (A X hk) (C k X) where
  f n := lm (B k X n).subtype
  comm _ _ := rfl

lemma quot (hk : IsCharZero k) :
    IsOrientedUnparamQuot X (C k X) (A X hk) (Q X hk) (gen k X) := by
  constructor
  · intro n x p
    rw [eps_eq]
    exact Subtype.ext (orient k X x p)
  · intro n V L h
    let l : F k X n →ₗ[k.Carrier] V.Carrier := lin L
    refine ⟨toV (V := V) (l.comp (B k X n).subtype), ?_, ?_⟩
    · intro z
      apply fixP X hk l _ z
      intro x p
      rw [← eps_eq]
      exact h x p
    · intro M t
      apply extL
      intro z
      have e : (Q X hk |>.f n).toFun z.val = z := Subtype.ext (pid X hk z)
      exact (congrArg M.toFun e.symm).trans (t z.val)

lemma trivialH {T : OMA.S_mo_158205.ChainComplex k} (f : ChainMap T T)
    (e : ∀ n x, (f.f n).toFun x = x) : Nonempty (ChainHomotopy f (idChainMap T)) := by
  refine ⟨⟨fun _ => ⟨fun _ => 0, rfl, fun _ _ => (add_zero _).symm,
    fun _ => (neg_zero).symm, fun c _ => (smul_zero c).symm⟩, ?_, ?_⟩⟩
  · intro x
    change (T.d 0).toFun (T.obj 1).zero = (f.f 0).toFun x + -x
    rw [e, add_neg_cancel, (T.d 0).map_zero]; rfl
  · intro n x
    change (T.d (n+1)).toFun (T.obj (n+2)).zero + 0 = (f.f (n+1)).toFun x + -x
    rw [e, add_neg_cancel, add_zero, (T.d _).map_zero]; rfl

lemma heq (hk : IsCharZero k) : IsChainHomotopyEquiv (Q X hk) (G X hk) := by
  constructor
  · refine ⟨⟨fun n => lm (H k X n), ?_, ?_⟩⟩
    · intro x
      change D k X 0 (H k X 0 x) = P k X 0 x + -(x : F k X 0)
      rw [h0, map_zero, p0 X hk, add_neg_cancel]
    · intro n x
      have t := dh X hk n x
      rw [sub_eq_add_neg] at t
      exact t
  · apply trivialH
    exact fun n x => Subtype.ext (pid X hk x)

lemma inverseH {T U : OMA.S_mo_158205.ChainComplex k} {f : ChainMap T U} {g : ChainMap U T}
    (h : Nonempty (ChainHomotopy (compChainMap g f) (idChainMap T))) (n : ℕ) :
    Function.LeftInverse (inducedHomologyMap g n) (inducedHomologyMap f n) := by
  obtain ⟨h⟩ := h
  intro z
  induction z using Quot.ind with
  | _ x =>
    change Quot.mk (Homologous T n) (cycleMap g n (cycleMap f n x)) = Quot.mk _ x
    apply Quot.sound
    cases n with
    | zero => exact ⟨(h.h 0).toFun x, h.homotopy_zero x⟩
    | succ n =>
      refine ⟨(h.h (n+1)).toFun x.val, ?_⟩
      have e := h.homotopy_succ n x.val
      rw [x.property, (h.h n).map_zero, (T.obj _).add_comm, (T.obj _).zero_add] at e
      exact e

lemma edge {T : OMA.S_mo_158205.ChainComplex k}
    {s : ∀ n : ℕ, X.obj n → (T.obj n).Carrier} (h : IsSingChainComplex X T s)
    (x : X.obj 1) :
    (T.d 0).toFun (s 1 x) =
      s 0 (X.map (faceMap (0 : Fin 2)) x) + -s 0 (X.map (faceMap (1 : Fin 2)) x) := by
  rw [h.2]
  change (1 : k.Carrier) • s 0 (X.map (faceMap (0 : Fin 2)) x) +
    ((-1 : k.Carrier) • s 0 (X.map (faceMap (1 : Fin 2)) x) + 0) = _
  rw [add_zero, one_smul, neg_one_smul]

lemma obs (hk : IsCharZero k) (x : X.obj 1)
    (hx : X.map (faceMap (0 : Fin 2)) x ≠ X.map (faceMap (1 : Fin 2)) x)
    (T : OMA.S_mo_158205.ChainComplex k)
    (s : ∀ n : ℕ, X.obj n → (T.obj n).Carrier) (h : IsSingChainComplex X T s) :
    (T.d 0).toFun ((T.obj 1).add (s 1 x) ((T.obj 1).neg (s 1 (X.map swapTwo x)))) ≠
      (T.obj 0).zero := by
  classical
  let a := X.map (faceMap (0 : Fin 2)) x
  let b' := X.map (faceMap (1 : Fin 2)) x
  obtain ⟨L,hL,_⟩ := h.1 0 (vec k k.Carrier) (fun y => if y = a then 1 else 0)
  have la : L.toFun (s 0 a) = (1 : k.Carrier) := (hL a).trans (if_pos rfl)
  have lb : L.toFun (s 0 b') = (0 : k.Carrier) := (hL b').trans (if_neg hx.symm)
  intro e
  rw [(T.d 0).map_add, (T.d 0).map_neg, edge X h, edge X h,
    ← X.map_comp, ← X.map_comp,
    show swapTwo ∘ faceMap (0 : Fin 2) = faceMap (1 : Fin 2) by funext i; fin_cases i; rfl,
    show swapTwo ∘ faceMap (1 : Fin 2) = faceMap (0 : Fin 2) by funext i; fin_cases i; rfl] at e
  have t := congrArg L.toFun e
  change L.toFun ((T.obj 0).add ((T.obj 0).add (s 0 a) ((T.obj 0).neg (s 0 b')))
    ((T.obj 0).neg ((T.obj 0).add (s 0 b') ((T.obj 0).neg (s 0 a))))) = _ at t
  rw [L.map_add, L.map_add, L.map_neg, L.map_neg, L.map_add, L.map_neg, la, lb, L.map_zero] at t
  change (1 : k.Carrier) + -0 + -(0 + -1) = 0 at t
  apply hk 2 (by decide)
  rw [natK]
  change ((2 : ℕ) : k.Carrier) = 0
  simpa [one_add_one_eq_two] using t

end
end Alt

open Alt
theorem OMA.solution : type_of% @OMA.S_mo_158205.main := by
  intro k hk
  constructor
  · intro X
    have h := Alt.heq X hk
    refine ⟨C k X, A X hk, gen k X, Q X hk, G X hk, sing k X, Alt.quot X hk, h, ?_⟩
    intro n
    exact ⟨(inverseH h.1 n).injective, (inverseH h.2 n).surjective⟩
  · intro X
    exact obs X hk
