import OMAStatements.S_mo_495690
import Mathlib

/-!
The kernel has underlying additive group `∏ i : Fin 6, ZMod (31 ^ (i + 2))`.
Its group law adds an alternating term from the residues modulo 31 into the
coordinate subgroups of order 31. The different coordinate exponents give a
triangular action on the residues, so preservation of the alternating term
imposes multiplicative relations on the diagonal entries.
-/

namespace OMA.P_mo_495690

open S_mo_495690
open scoped BigOperators

noncomputable section

private abbrev F := ZMod 31
private abbrev I := Fin 6
private def height (i : I) := i.val + 1
private abbrev R (i : I) := ZMod (31 ^ (height i + 1))
private abbrev Vec := (i : I) → R i
private abbrev Residue := I → F

private instance : Fact (Nat.Prime 31) := ⟨by decide⟩
private instance (i : I) : NeZero (31 ^ (height i + 1)) :=
  ⟨pow_ne_zero _ (by decide)⟩

private def red (i : I) : R i →+* F :=
  ZMod.castHom (dvd_pow_self 31 (Nat.succ_ne_zero (height i))) F

private def topAt (h : ℕ) : F →+ ZMod (31 ^ (h + 1)) :=
  ZMod.lift 31 ⟨zmultiplesHom _ ((31 ^ h : ℕ) : ZMod (31 ^ (h + 1))), by
    change (31 : ℤ) • ((31 ^ h : ℕ) : ZMod (31 ^ (h + 1))) = 0
    rw [zsmul_eq_mul]
    rw [show ((31 : ℤ) : ZMod (31 ^ (h + 1))) =
      ((31 : ℕ) : ZMod (31 ^ (h + 1))) from Int.cast_natCast 31]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_succ']⟩

private theorem topAt_nat (h n : ℕ) :
    topAt h (n : F) = ((31 ^ h : ℕ) : ZMod (31 ^ (h + 1))) * n := by
  rw [← Int.cast_natCast, topAt, ZMod.lift_coe]
  change (n : ℤ) • ((31 ^ h : ℕ) : ZMod (31 ^ (h + 1))) = _
  rw [zsmul_eq_mul, Int.cast_natCast, mul_comm]

private abbrev top (i : I) := topAt (height i)

private theorem top_inj (i : I) : Function.Injective (top i) := by
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  have ha' : top i (a.val : F) = 0 := by simpa using ha
  rw [topAt_nat, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_succ,
    Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 31) _)] at ha'
  simpa [← ZMod.natCast_eq_zero_iff] using ha'

private theorem red_top (i : I) (a : F) : red i (top i a) = 0 := by
  rw [← ZMod.natCast_zmod_val a, topAt_nat, map_mul, map_natCast, Nat.cast_pow]
  rw [show ((31 : ℕ) : F) = 0 by decide, zero_pow (by simp [height]), zero_mul]

private theorem top_red (i : I) (x : R i) :
    top i (red i x) = ((31 ^ height i : ℕ) : R i) * x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, topAt_nat]
  rw [ZMod.natCast_zmod_val]

private theorem mul_top (i : I) (x : R i) (a : F) :
    x * top i a = top i (red i x * a) := by
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val x, map_natCast (red i),
    ← Nat.cast_mul, topAt_nat, topAt_nat, Nat.cast_mul]
  ring

private def lo (v : Vec) : Residue := fun i => red i (v i)
private def hi (a : Residue) : Vec := fun i => top i (a i)

private theorem lo_add (v w : Vec) : lo (v + w) = lo v + lo w := by
  funext i; exact map_add (red i) _ _

private theorem lo_neg (v : Vec) : lo (-v) = -lo v := by
  funext i; exact map_neg (red i) _

private theorem lo_zero : lo 0 = 0 := by
  funext i; exact map_zero (red i)

private theorem lo_hi (a : Residue) : lo (hi a) = 0 := by
  funext i; exact red_top i _

private theorem hi_add (a b : Residue) : hi (a + b) = hi a + hi b := by
  funext i; exact map_add (top i) _ _

private theorem hi_neg (a : Residue) : hi (-a) = -hi a := by
  funext i; exact map_neg (top i) _

private theorem hi_zero : hi 0 = 0 := by
  funext i; exact map_zero (top i)

private def leftIdx : I → I := ![5, 3, 4, 1, 2, 0]
private def rightIdx : I → I := ![3, 4, 5, 2, 0, 1]

private def bracket (a b : Residue) : Residue :=
  fun i => a (leftIdx i) * b (rightIdx i) - a (rightIdx i) * b (leftIdx i)

private theorem bracket_add_left (a b c : Residue) :
    bracket (a + b) c = bracket a c + bracket b c := by
  funext i; simp only [bracket, Pi.add_apply]; ring

private theorem bracket_add_right (a b c : Residue) :
    bracket a (b + c) = bracket a b + bracket a c := by
  funext i; simp only [bracket, Pi.add_apply]; ring

private theorem bracket_neg_left (a b : Residue) : bracket (-a) b = -bracket a b := by
  funext i; simp [bracket]; ring

private theorem bracket_neg_right (a b : Residue) : bracket a (-b) = -bracket a b := by
  funext i; simp [bracket]; ring

private theorem bracket_zero_left (a : Residue) : bracket 0 a = 0 := by
  funext i; simp [bracket]

private theorem bracket_zero_right (a : Residue) : bracket a 0 = 0 := by
  funext i; simp [bracket]

private theorem bracket_self (a : Residue) : bracket a a = 0 := by
  funext i; simp [bracket, mul_comm]

private theorem bracket_flip (a b : Residue) : bracket b a = -bracket a b := by
  funext i; simp only [bracket, Pi.neg_apply]; ring

private structure Kernel where
  vec : Vec

private theorem Kernel.ext {x y : Kernel} (h : x.vec = y.vec) : x = y := by
  cases x
  cases y
  cases h
  rfl

private def twist (v w : Vec) : Vec := hi (bracket (lo v) (lo w))

private instance : Group Kernel where
  one := ⟨0⟩
  mul x y := ⟨x.vec + y.vec + twist x.vec y.vec⟩
  inv x := ⟨-x.vec⟩
  mul_assoc x y z := by
    apply Kernel.ext
    change (x.vec + y.vec + twist x.vec y.vec) + z.vec +
      twist (x.vec + y.vec + twist x.vec y.vec) z.vec =
      x.vec + (y.vec + z.vec + twist y.vec z.vec) +
      twist x.vec (y.vec + z.vec + twist y.vec z.vec)
    simp only [twist, lo_add, lo_hi, add_zero, bracket_add_left, bracket_add_right, hi_add]
    abel
  one_mul x := by
    apply Kernel.ext
    change 0 + x.vec + twist 0 x.vec = x.vec
    simp [twist, lo_zero, bracket_zero_left, hi_zero]
  mul_one x := by
    apply Kernel.ext
    change x.vec + 0 + twist x.vec 0 = x.vec
    simp [twist, lo_zero, bracket_zero_right, hi_zero]
  inv_mul_cancel x := by
    apply Kernel.ext
    change -x.vec + x.vec + twist (-x.vec) x.vec = 0
    simp [twist, lo_neg, bracket_neg_left, bracket_self, hi_zero]

private theorem vec_mul (x y : Kernel) :
    (x * y).vec = x.vec + y.vec + twist x.vec y.vec := rfl
private theorem vec_inv (x : Kernel) : x⁻¹.vec = -x.vec := rfl
private theorem vec_one : (1 : Kernel).vec = 0 := rfl

private theorem vec_pow (x : Kernel) (n : ℕ) : (x ^ n).vec = n • x.vec := by
  induction n with
  | zero => simp [vec_one]
  | succ n ih =>
    have hlo : lo (n • x.vec) = n • lo x.vec := by
      funext i; exact map_nsmul (red i) _ _
    have hb : bracket (n • lo x.vec) (lo x.vec) = 0 := by
      funext i
      simp only [bracket, Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply]
      ring
    rw [pow_succ, vec_mul, ih, twist, hlo, hb, hi_zero, add_zero, succ_nsmul, add_comm]

private theorem twist_comm (x y : Kernel) :
    ((x * y * x⁻¹ * y⁻¹) ^ 16).vec = twist x.vec y.vec := by
  rw [vec_pow]
  simp only [vec_mul, vec_inv, twist, lo_add, lo_hi, add_zero, lo_neg, bracket_add_left,
    bracket_self, hi_add, hi_zero, bracket_neg_right, bracket_neg_left, hi_neg,
    lo_zero, bracket_zero_left]
  rw [bracket_flip (lo x.vec) (lo y.vec), hi_neg]
  have h31 : (31 : ℕ) • hi (bracket (lo x.vec) (lo y.vec)) = 0 := by
    funext i
    change 31 • top i (bracket (lo x.vec) (lo y.vec) i) = 0
    rw [← map_nsmul, nsmul_eq_mul]
    rw [show ((31 : ℕ) : F) = 0 by decide, zero_mul, map_zero]
  have h : (32 : ℕ) • hi (bracket (lo x.vec) (lo y.vec)) =
      hi (bracket (lo x.vec) (lo y.vec)) := by
    rw [show (32 : ℕ) = 31 + 1 by decide, add_nsmul, h31, one_nsmul, zero_add]
  -- The commutator is twice the alternating term.
  convert h using 1; abel

private theorem recover_add (x y : Kernel) :
    (⟨x.vec + y.vec⟩ : Kernel) = x * y * ((x * y * x⁻¹ * y⁻¹) ^ 16)⁻¹ := by
  apply Kernel.ext
  rw [vec_mul, vec_inv, twist_comm, vec_mul]
  simp only [twist, lo_neg, lo_hi, neg_zero, bracket_zero_right, hi_zero, add_neg_cancel_right,
    add_zero]

/-- Addition is recovered from the group law by removing the sixteenth power
of the commutator. -/
private def asAdd (f : Kernel →* Kernel) : Vec →+ Vec where
  toFun x := (f ⟨x⟩).vec
  map_zero' := by change (f 1).vec = 0; rw [map_one, vec_one]
  map_add' x y := by
    have h := congrArg (fun z => (f z).vec) (recover_add ⟨x⟩ ⟨y⟩)
    simp only [map_mul, map_inv, map_pow] at h
    rw [← recover_add (f ⟨x⟩) (f ⟨y⟩)] at h
    exact h

private theorem asAdd_twist (f : Kernel →* Kernel) (x y : Vec) :
    asAdd f (twist x y) = twist (asAdd f x) (asAdd f y) := by
  have h := congrArg (fun z => (f z).vec)
    (show (⟨twist x y⟩ : Kernel) = ((⟨x⟩ : Kernel) * ⟨y⟩ * ⟨x⟩⁻¹ * ⟨y⟩⁻¹) ^ 16 by
      apply Kernel.ext
      exact (twist_comm ⟨x⟩ ⟨y⟩).symm)
  simpa only [asAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, map_inv, map_pow, twist_comm] using h

private def basis (j : I) : Vec := Pi.single j 1
private def topBasis (j : I) (a : F) : Vec := Pi.single j (top j a)

private theorem basis_ann (j : I) : (31 ^ (height j + 1)) • basis j = 0 := by
  funext i
  by_cases h : i = j
  · subst i
    simp [basis, nsmul_eq_mul]
  · simp [basis, Pi.single_eq_of_ne h]

private theorem red_eq_zero_of_ann (i : I) (m : ℕ) (hm : m < height i + 1) (x : R i)
    (hx : (31 ^ m) • x = 0) : red i x = 0 := by
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at hx
  have hh := dvd_trans (pow_dvd_pow 31 (Nat.succ_le_of_lt hm)) hx
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 31) _)] at hh
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hh

private def coeff (f : Vec →+ Vec) (i j : I) : F := red i (f (basis j) i)
private abbrev diag (f : Vec →+ Vec) (i : I) : F := coeff f i i

private theorem coeff_zero (f : Vec →+ Vec) {i j : I} (h : j < i) : coeff f i j = 0 := by
  apply red_eq_zero_of_ann i (height j + 1) (by exact Nat.add_lt_add_right h 2)
  have he := congrFun (show (31 ^ (height j + 1)) • f (basis j) = 0 by
    rw [← map_nsmul, basis_ann, map_zero]) i
  exact he

private theorem topBasis_nsmul (j : I) (a : F) :
    topBasis j a = (31 ^ height j * a.val) • basis j := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [topBasis, basis, Pi.single_eq_same, Pi.smul_apply, nsmul_eq_mul, mul_one]
    rw [← ZMod.natCast_zmod_val a, topAt_nat, Nat.cast_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt a.val_lt]
  · simp [topBasis, basis, Pi.single_eq_of_ne h]

private theorem apply_topBasis_diag (f : Vec →+ Vec) (j : I) (a : F) :
    f (topBasis j a) j = top j (diag f j * a) := by
  rw [topBasis_nsmul, map_nsmul]
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul]
  calc
    _ = (a.val : R j) * (((31 ^ height j : ℕ) : R j) * f (basis j) j) := by ring
    _ = _ := by
      rw [← top_red, mul_top, map_natCast, ZMod.natCast_zmod_val, mul_comm]
      rfl

private theorem apply_topBasis_zero (f : Vec →+ Vec) {i j : I} (h : i < j) (a : F) :
    f (topBasis j a) i = 0 := by
  rw [topBasis_nsmul, map_nsmul]
  simp only [Pi.smul_apply, nsmul_eq_mul]
  have hz : ((31 ^ height j : ℕ) : R i) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow 31 (Nat.succ_le_of_lt (Nat.add_lt_add_right h 1))
  rw [Nat.cast_mul, hz, zero_mul, zero_mul]

private theorem hi_single (j : I) (a : F) :
    hi (Pi.single j a) = topBasis j a := by
  funext i
  by_cases h : i = j
  · subst i; simp [hi, topBasis]
  · simp [hi, topBasis, Pi.single_eq_of_ne h]

private theorem lo_basis (j : I) : lo (basis j) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst i; simp [lo, basis]
  · simp [lo, basis, Pi.single_eq_of_ne h]

private theorem bracket_basis (i : I) :
    bracket (lo (basis (leftIdx i))) (lo (basis (rightIdx i))) = Pi.single i 1 := by
  rw [lo_basis, lo_basis]
  funext k
  fin_cases i <;> fin_cases k <;> simp [bracket, leftIdx, rightIdx]

private theorem diag_relation (f : Kernel →* Kernel) (i : I) :
    diag (asAdd f) i = diag (asAdd f) (leftIdx i) * diag (asAdd f) (rightIdx i) := by
  have h := asAdd_twist f (basis (leftIdx i)) (basis (rightIdx i))
  rw [twist, bracket_basis, hi_single] at h
  have he := congrFun h i
  rw [apply_topBasis_diag, mul_one] at he
  have hb : coeff (asAdd f) (rightIdx i) (leftIdx i) *
      coeff (asAdd f) (leftIdx i) (rightIdx i) = 0 := by
    have hne : leftIdx i ≠ rightIdx i := by fin_cases i <;> decide
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [coeff_zero _ hlt, zero_mul]
    · rw [coeff_zero _ hgt, mul_zero]
  have hr := top_inj i he
  change _ = diag (asAdd f) (leftIdx i) * diag (asAdd f) (rightIdx i) -
    coeff (asAdd f) (rightIdx i) (leftIdx i) *
      coeff (asAdd f) (leftIdx i) (rightIdx i) at hr
  simpa only [hb, sub_zero] using hr

private def topLine (a : F) : Kernel := ⟨topBasis 5 a⟩

private theorem topLine_inj : Function.Injective topLine := by
  intro a b h
  apply top_inj (5 : I)
  simpa [topLine, topBasis] using congrArg (fun x : Kernel => x.vec 5) h

private theorem topLine_zero : topLine 0 = 1 := by
  apply Kernel.ext
  change topBasis 5 0 = 0
  simp [topBasis]

private theorem apply_topLine (f : Kernel →* Kernel) (a : F) :
    f (topLine a) = topLine (diag (asAdd f) 5 * a) := by
  apply Kernel.ext
  funext i
  change asAdd f (topBasis 5 a) i = topBasis 5 _ i
  by_cases h : i = 5
  · subst i
    simpa [topBasis] using apply_topBasis_diag (asAdd f) 5 a
  · have hi : i < (5 : I) := lt_of_le_of_ne (Fin.le_last i) h
    rw [apply_topBasis_zero _ hi, topBasis, Pi.single_eq_of_ne h]

/-- The diagonal relations force an automorphism whose fifth power is the identity
to act trivially on the order-31 subgroup in the last coordinate. -/
private theorem fifth_fixed (f : MulAut Kernel) (hf : f ^ 5 = 1) :
    f (topLine 1) = topLine 1 := by
  let d := diag (asAdd f.toMonoidHom)
  have hiter (n : ℕ) : (f ^ n) (topLine 1) = topLine (d 5 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, pow_succ']
      exact apply_topLine f.toMonoidHom _
  have h5 : d 5 ^ 5 = 1 := topLine_inj (by simpa [hf] using (hiter 5).symm)
  have hb (i : I) := diag_relation f.toMonoidHom i
  have h0 : d 0 = d 5 * d 3 := hb 0
  have h1 : d 1 = d 3 * d 4 := hb 1
  have h2 : d 2 = d 4 * d 5 := hb 2
  have h3 : d 3 = d 1 * d 2 := hb 3
  have h4 : d 4 = d 2 * d 0 := hb 4
  have h5' : d 5 = d 0 * d 1 := hb 5
  let D := d 0 * d 1 * d 2
  have e0 : d 0 = D * d 1 := by rw [h0, h5', h3]; dsimp [D]; ring
  have e1 : d 1 = D * d 2 := by rw [h1, h3, h4]; dsimp [D]; ring
  have e2 : d 2 = D * d 0 := by rw [h2, h4, h5']; dsimp [D]; ring
  have n0 : d 0 ≠ 0 := by
    intro hn
    simp [h5', hn] at h5
  have cube : D ^ 3 = 1 := by
    apply mul_right_cancel₀ n0
    calc
      D ^ 3 * d 0 = D * (D * (D * d 0)) := by ring
      _ = 1 * d 0 := by rw [← e2, ← e1, ← e0, one_mul]
  have e02 : d 0 = D ^ 2 * d 2 := by
    calc
      d 0 = D * d 1 := e0
      _ = D * (D * d 2) := congrArg (D * ·) e1
      _ = D ^ 2 * d 2 := by ring
  have d5sq : d 5 = d 2 ^ 2 := by
    calc
      d 5 = (D ^ 2 * d 2) * (D * d 2) := by
        calc
          d 5 = d 0 * d 1 := h5'
          _ = _ := congrArg₂ (· * ·) e02 e1
      _ = D ^ 3 * d 2 ^ 2 := by ring
      _ = d 2 ^ 2 := by rw [cube, one_mul]
  have t3 : d 2 ^ 3 = D := by
    calc
      d 2 ^ 3 = d 2 ^ 2 * d 2 := by ring
      _ = D := by rw [← d5sq, h5']
  have h9 : d 5 ^ 9 = 1 := by
    calc
      d 5 ^ 9 = (d 2 ^ 3) ^ 6 := by rw [d5sq]; ring
      _ = 1 := by rw [t3, show (6 : ℕ) = 3 * 2 by decide, pow_mul, cube, one_pow]
  have hunit : d 5 = 1 := by
    calc
      d 5 = d 5 ^ 9 * d 5 := by rw [h9, one_mul]
      _ = (d 5 ^ 5) ^ 2 := by ring
      _ = 1 := by rw [h5, one_pow]
  have h := apply_topLine f.toMonoidHom 1
  change f (topLine 1) = topLine (d 5 * 1) at h
  simpa [hunit] using h

private def weight (i : I) : ℕ := if i.val < 3 then 1 else 2

/-- A cube root of unity modulo `31 ^ 7` reducing to 5 modulo 31 determines the
scalings on the two triples of coordinates. -/
private def lambda (i : I) : R i := ((24809729975 : ℕ) : R i) ^ weight i

private theorem lambda_cube (i : I) : lambda i ^ 3 = 1 := by
  have hm : (24809729975 : ℕ) ^ 3 ≡ 1 [MOD 31 ^ 7] := by decide
  have hi : height i + 1 ≤ 7 := Nat.succ_le_of_lt (Nat.succ_lt_succ i.isLt)
  have hc : ((24809729975 : ℕ) : R i) ^ 3 = 1 := by
    rw [← Nat.cast_pow]
    simpa only [Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd (pow_dvd_pow _ hi) hm)
  rw [lambda, ← pow_mul, mul_comm, pow_mul, hc, one_pow]

private theorem lambda_sub_unit (i : I) : IsUnit (lambda i - 1) := by
  rw [lambda, ← Nat.cast_pow]
  have h : (1 : ℕ) ≤ 24809729975 ^ weight i := Nat.one_le_pow _ _ (by decide)
  rw [← show ((24809729975 ^ weight i - 1 : ℕ) : R i) =
    ((24809729975 ^ weight i : ℕ) : R i) - 1 from by rw [Nat.cast_sub h, Nat.cast_one]]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 31) (by simp)).mpr
  unfold weight
  split <;> decide

private theorem lambda_relation (i : I) :
    red i (lambda i) = red (leftIdx i) (lambda (leftIdx i)) *
      red (rightIdx i) (lambda (rightIdx i)) := by
  have hr (j : I) : red j (lambda j) = (5 : F) ^ weight j := by
    rw [lambda, map_pow, map_natCast]
    rfl
  simp only [hr]
  fin_cases i <;> decide

private def scale (v : Vec) : Vec := fun i => lambda i * v i

private theorem scale_twist (v w : Vec) :
    scale (twist v w) = twist (scale v) (scale w) := by
  funext i
  simp only [scale, twist, hi, mul_top, lo, map_mul, bracket]
  rw [lambda_relation]
  congr 1
  ring

private def scaleHom : Kernel →* Kernel where
  toFun x := ⟨scale x.vec⟩
  map_one' := by
    apply Kernel.ext
    funext i; simp [scale, vec_one]
  map_mul' x y := by
    apply Kernel.ext
    change scale (x.vec + y.vec + twist x.vec y.vec) =
      scale x.vec + scale y.vec + twist (scale x.vec) (scale y.vec)
    rw [← scale_twist]
    funext i
    simp [scale, mul_add]

private theorem scale_cube (x : Kernel) : scaleHom (scaleHom (scaleHom x)) = x := by
  apply Kernel.ext
  funext i
  change lambda i * (lambda i * (lambda i * x.vec i)) = x.vec i
  calc
    _ = lambda i ^ 3 * x.vec i := by ring
    _ = _ := by rw [lambda_cube, one_mul]

private noncomputable def alpha : MulAut Kernel :=
  MulEquiv.ofBijective scaleHom ⟨by
    intro x y h
    simpa only [scale_cube] using congrArg (fun z => scaleHom (scaleHom z)) h,
    fun x => ⟨scaleHom (scaleHom x), scale_cube x⟩⟩

private theorem alpha_cube : alpha ^ 3 = 1 := by
  apply MulEquiv.ext
  intro x
  exact scale_cube x

private theorem alpha_fixed (x : Kernel) (h : alpha x = x) : x = 1 := by
  apply Kernel.ext
  funext i
  have hi := congrArg (fun y : Kernel => y.vec i) h
  change lambda i * x.vec i = x.vec i at hi
  change x.vec i = 0
  exact (lambda_sub_unit i).mul_left_cancel (by rw [mul_zero, sub_mul, one_mul, hi, sub_self])

private theorem topLine_ne_one : topLine 1 ≠ 1 := by
  rw [← topLine_zero]
  exact fun h => one_ne_zero (topLine_inj h)

private theorem alpha_ne_one : alpha ≠ 1 := by
  intro h
  exact topLine_ne_one (alpha_fixed _ (by rw [h]; rfl))

private theorem alpha_order : orderOf alpha = 3 :=
  orderOf_eq_prime alpha_cube alpha_ne_one

private abbrev Q := Subgroup.zpowers alpha
private abbrev phi : Q →* MulAut Kernel := (Subgroup.zpowers alpha).subtype
private abbrev G := Kernel ⋊[phi] Q
private abbrev K : Subgroup G := (SemidirectProduct.inl : Kernel →* G).range
private abbrev P : Subgroup G := (SemidirectProduct.inr : Q →* G).range

private theorem phi_fixed {g : Q} (hg : g ≠ 1) {x : Kernel} (hx : phi g x = x) : x = 1 := by
  have hm : (g : MulAut Kernel) ∈ Subgroup.zpowers alpha := g.property
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hm
  let n := z % 3
  have hn : n = 0 ∨ n = 1 ∨ n = 2 := by dsimp [n]; omega
  have he : alpha ^ n = (g : MulAut Kernel) := by
    have ha : (orderOf alpha : ℤ) = 3 := by rw [alpha_order]; rfl
    dsimp [n]
    rw [← ha, zpow_mod_orderOf, hz]
  change (g : MulAut Kernel) x = x at hx
  rcases hn with h0 | h1 | h2
  · have hg' : g = 1 := Subtype.ext (by simpa [h0] using he.symm)
    exact (hg hg').elim
  · exact alpha_fixed x (by simpa [h1, ← he] using hx)
  · apply alpha_fixed x
    have hh := congrArg (fun y => alpha y) hx
    change alpha ((g : MulAut Kernel) x) = alpha x at hh
    rw [← he, h2] at hh
    have hp : (alpha ^ 3) x = alpha x := by
      rwa [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, MulAut.mul_apply]
    rw [alpha_cube] at hp
    exact hp.symm

private def vecEquiv : Kernel ≃ Vec where
  toFun := Kernel.vec
  invFun := Kernel.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Finite Kernel := Finite.of_equiv Vec vecEquiv.symm

private instance : Finite G := Finite.of_equiv (Kernel × Q) SemidirectProduct.equivProd.symm
private instance : Fintype G := Fintype.ofFinite G

private def equivRange {D E : Type*} [Group D] [Group E] (f : D →* E)
    (hf : Function.Injective f) : D ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict ⟨fun _ _ h => hf (congrArg Subtype.val h), by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩⟩

private abbrev kEquiv : Kernel ≃* K := equivRange _ SemidirectProduct.inl_injective
private abbrev pEquiv : Q ≃* P := equivRange _ SemidirectProduct.inr_injective

private theorem K_eq_ker : K = (SemidirectProduct.rightHom : G →* Q).ker :=
  SemidirectProduct.range_inl_eq_ker_rightHom

private theorem mem_K (g : G) : g ∈ K ↔ g.right = 1 := by
  rw [K_eq_ker, MonoidHom.mem_ker]
  rfl

private theorem mem_P (g : G) : g ∈ P ↔ g.left = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    exact ⟨g.right, SemidirectProduct.ext h.symm rfl⟩

private theorem cardQ : Nat.card Q = 3 := (Nat.card_zpowers alpha).trans alpha_order
private theorem cardP : Nat.card P = 3 := (Nat.card_congr pEquiv.symm.toEquiv).trans cardQ

private theorem cardKernel : Nat.card Kernel = 31 ^ ∑ i : I, (height i + 1) := by
  rw [Nat.card_congr vecEquiv, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  funext i
  rw [Nat.card_eq_fintype_card, ZMod.card]

private theorem indexK : K.index = 3 := by
  have hc := K.card_mul_index
  rw [Nat.card_congr kEquiv.symm.toEquiv, SemidirectProduct.card, cardQ] at hc
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hc

private theorem sylowK : ∃ S : Sylow 31 G, (S : Subgroup G) = K := by
  have hc := (Nat.card_congr kEquiv.symm.toEquiv).trans cardKernel
  exact ⟨(IsPGroup.of_card hc).toSylow (by rw [indexK]; decide), rfl⟩

private theorem frobenius : IsFrobeniusGroupWith G K P := by
  refine ⟨?_, ?_, by rw [cardP]; decide, ?_, ?_, ?_⟩
  · rw [K_eq_ker]
    infer_instance
  · rw [Nat.card_congr kEquiv.symm.toEquiv, cardKernel]
    apply one_lt_pow₀ (by decide : 1 < 31)
    simp [Fin.sum_univ_succ, height]
  · rw [Subgroup.disjoint_def]
    intro g hk hp
    exact SemidirectProduct.ext ((mem_P g).mp hp) ((mem_K g).mp hk)
  · apply top_unique
    intro g _
    have h := (K ⊔ P).mul_mem
      (show SemidirectProduct.inl g.left ∈ K ⊔ P from (show K ≤ K ⊔ P from le_sup_left) ⟨_, rfl⟩)
      (show SemidirectProduct.inr g.right ∈ K ⊔ P from (show P ≤ K ⊔ P from le_sup_right) ⟨_, rfl⟩)
    simpa only [SemidirectProduct.inl_left_mul_inr_right] using h
  · intro g hg x hx hx'
    let y := g * x * g⁻¹
    have hxl := (mem_P x).mp hx
    have hyl := (mem_P y).mp hx'
    have hgl : g.left ≠ 1 := fun h => hg ((mem_P g).mpr h)
    have hxy : g * x = y * g := by simp [y, mul_assoc]
    have he := congrArg SemidirectProduct.left hxy
    simp only [SemidirectProduct.mul_left, hxl, hyl, map_one, mul_one, one_mul] at he
    have hyr : y.right = 1 := by
      by_contra hn
      exact hgl (phi_fixed hn he.symm)
    have hy : y = 1 := SemidirectProduct.ext hyl hyr
    rw [hy, one_mul] at hxy
    exact mul_left_cancel (hxy.trans (mul_one g).symm)

private theorem lo_topBasis (i : I) (a : F) : lo (topBasis i a) = 0 := by
  rw [← hi_single, lo_hi]

private theorem line_central (x : Kernel) (a : F) : x * topLine a = topLine a * x := by
  apply Kernel.ext
  change _ + _ + twist x.vec (topBasis 5 a) = _ + _ + twist (topBasis 5 a) x.vec
  simp only [twist, lo_topBasis, bracket_zero_right, bracket_zero_left, hi_zero, add_zero]
  exact add_comm _ _

private def lineHom : Multiplicative F →* Kernel where
  toFun x := topLine x.toAdd
  map_one' := topLine_zero
  map_mul' x y := by
    apply Kernel.ext
    change topBasis 5 (x.toAdd + y.toAdd) =
      topBasis 5 x.toAdd + topBasis 5 y.toAdd + twist (topBasis 5 x.toAdd) (topBasis 5 y.toAdd)
    simp only [twist, lo_topBasis, bracket_zero_left, hi_zero, add_zero]
    rw [topBasis, map_add]
    exact Pi.single_add (f := R) 5 _ _

private abbrev lineG : Multiplicative F →* G := SemidirectProduct.inl.comp lineHom
private abbrev A : Subgroup G := lineG.range
private abbrev B : Subgroup G := ⊥

private theorem line_conj (g : G) (a : F) :
    g * SemidirectProduct.inl (topLine a) * g⁻¹ =
      SemidirectProduct.inl (phi g.right (topLine a)) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply]
    change g.left * (phi g.right).toMonoidHom (topLine a) =
      (phi g.right).toMonoidHom (topLine a) * g.left
    rw [apply_topLine]
    exact line_central _ _
  · simp

private instance : A.Normal := by
  constructor
  rintro _ ⟨a, rfl⟩ g
  change g * SemidirectProduct.inl (topLine a.toAdd) * g⁻¹ ∈ A
  rw [line_conj]
  change SemidirectProduct.inl ((phi g.right).toMonoidHom (topLine a.toAdd)) ∈ A
  rw [apply_topLine]
  exact ⟨Multiplicative.ofAdd _, rfl⟩

private def lineEquiv : Multiplicative F ≃* A :=
  equivRange _ (SemidirectProduct.inl_injective.comp topLine_inj)

private theorem cardA : Nat.card A = 31 := by
  rw [Nat.card_congr lineEquiv.symm.toEquiv]
  exact (Nat.card_eq_fintype_card (α := F)).trans (ZMod.card 31)

private theorem chief : IsChiefFactorIn G K A B := by
  refine ⟨bot_le, ?_, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨lineHom a, rfl⟩
  · apply bot_lt_iff_ne_bot.mpr
    intro h
    have hc := cardA
    rw [h, Subgroup.card_bot] at hc
    omega
  · intro N _ _ hn
    have hd := Subgroup.card_dvd_of_le hn
    rw [cardA, Nat.dvd_prime (by decide : Nat.Prime 31)] at hd
    rcases hd with h | h
    · exact Or.inl (N.eq_bot_of_card_eq h)
    · exact Or.inr (Subgroup.eq_of_le_of_card_ge hn (by rw [cardA, h]))

private def quotientEquiv : Multiplicative F ≃* (A ⧸ B.subgroupOf A) :=
  lineEquiv.trans (QuotientGroup.quotientBot.symm.trans
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf A).symm))

private theorem quotientEquiv_apply (x : Multiplicative F) :
    quotientEquiv x = QuotientGroup.mk (lineEquiv x) := by
  change QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf A).symm
    (QuotientGroup.mk (lineEquiv x)) = _
  exact QuotientGroup.quotientMulEquivOfEq_mk _ _

private def additiveOfAut (f : MulAut (Multiplicative F)) : F →+ F where
  toFun x := (f (Multiplicative.ofAdd x)).toAdd
  map_zero' := congrArg Multiplicative.toAdd (map_one f)
  map_add' x y := congrArg Multiplicative.toAdd
    (map_mul f (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))

private def linearOfAut (f : MulAut (Multiplicative F)) : Module.End F F :=
  (additiveOfAut f).toZModLinearMap 31

private def unitsOfAut : MulAut (Multiplicative F) →* (Module.End F F)ˣ where
  toFun f := ⟨linearOfAut f, linearOfAut f⁻¹, by
    apply LinearMap.ext
    intro x
    exact congrArg Multiplicative.toAdd (f.apply_symm_apply (Multiplicative.ofAdd x)), by
    apply LinearMap.ext
    intro x
    exact congrArg Multiplicative.toAdd (f.symm_apply_apply (Multiplicative.ofAdd x))⟩
  map_one' := Units.ext (LinearMap.ext fun _ => rfl)
  map_mul' _ _ := Units.ext (LinearMap.ext fun _ => rfl)

private def actionOnLine : P →* MulAut (Multiplicative F) :=
  (MulAut.congr lineEquiv.symm).toMonoidHom.comp
    ((MulAut.conjNormal (H := A)).comp P.subtype)

private def rho : P →* (Module.End F F)ˣ := unitsOfAut.comp actionOnLine

private theorem chiefRep : IsChiefFactorRep P A B 31 F rho quotientEquiv := by
  intro x v a ha hx
  rw [quotientEquiv_apply] at ha ⊢
  have ha' : a = lineEquiv (Multiplicative.ofAdd v) := by
    apply lineEquiv.symm.injective
    apply quotientEquiv.injective
    simpa only [quotientEquiv_apply, MulEquiv.apply_symm_apply] using ha
  apply congrArg QuotientGroup.mk
  apply Subtype.ext
  change x.val * a.val * x.val⁻¹ =
    (lineEquiv (lineEquiv.symm (MulAut.conjNormal x.val
      (lineEquiv (Multiplicative.ofAdd v))))).val
  rw [MulEquiv.apply_symm_apply, MulAut.conjNormal_apply, ha']

private abbrev U := Subgroup.centralizer (Set.range rho)

private def endEquiv : (Module.End F F)ˣ ≃* Fˣ :=
  Units.mapEquiv (((RingEquiv.moduleEndSelf F).symm.trans
    (RingEquiv.toOpposite F).symm).toMulEquiv)

private theorem U_eq_top : U = ⊤ := by
  apply Subgroup.centralizer_eq_top_iff_subset.mpr
  intro z _
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply endEquiv.injective
  simp only [map_mul]
  exact mul_comm _ _

private def uEquiv : U ≃* Fˣ :=
  (MulEquiv.subgroupCongr U_eq_top).trans (Subgroup.topEquiv.trans endEquiv)

private theorem cardU : Nat.card U = 30 := by
  rw [Nat.card_congr uEquiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units]

private theorem hall_exists : ∃ C : Subgroup U,
    IsHallPiSubgroup (IsPiPrime 3 31 (Module.finrank F F)) C ∧
      IsCyclic C ∧ Nat.card C = 15 := by
  have : Finite U := Finite.of_equiv Fˣ uEquiv.symm.toEquiv
  have hc : IsCyclic U := uEquiv.isCyclic.mpr inferInstance
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  let C := Subgroup.zpowers (g ^ 2)
  have hc15 : Nat.card C = 15 := by
    rw [Nat.card_zpowers, orderOf_pow, hg, cardU]
    decide
  have hidx : C.index = 2 := by
    have h := C.card_mul_index
    rw [hc15, cardU] at h
    omega
  refine ⟨C, ⟨?_, ?_⟩, Subgroup.isCyclic_zpowers _, hc15⟩
  · intro r hr hd
    rw [hc15] at hd
    refine ⟨hr, ?_, ?_⟩
    · rw [Module.finrank_self]
      exact hd.trans (by decide)
    · have h2 := hr.two_le
      by_contra! h
      have h' : r = 2 := by omega
      subst r
      exact (by decide : ¬2 ∣ 15) hd
  · intro r hr hd hpi
    rw [hidx] at hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hr.ne_one h1
    · have h := hpi.2.2
      omega

private theorem no_extension {H : Type} [Group H] [Fintype H] (L D : Subgroup H)
    (i : G →* H) (hi : Function.Injective i) (hF : IsFrobeniusGroupWith H L D)
    (hL : Subgroup.map i K = L) (hD : Nat.card D = 15) : False := by
  let : L.Normal := hF.1
  let j := i.comp (SemidirectProduct.inl : Kernel →* G)
  have hj : j.range = L := (MonoidHom.range_comp _ _).trans hL
  let E : Kernel ≃* L := (equivRange j (hi.comp SemidirectProduct.inl_injective)).trans
    (MulEquiv.subgroupCongr hj)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := D) 5 (by rw [hD]; decide)
  have hcn : (c : H) ≠ 1 := by
    intro h
    have hc' : c = 1 := Subtype.ext h
    rw [hc', orderOf_one] at hc
    omega
  have hcp : (c : H) ^ 5 = 1 := by
    change (D.subtype c) ^ 5 = 1
    rw [← map_pow, ← hc, pow_orderOf_eq_one, map_one]
  let f : MulAut Kernel := MulAut.congr E.symm (MulAut.conjNormal (c : H))
  have hf : f ^ 5 = 1 := by
    dsimp only [f]
    rw [← map_pow, ← map_pow, hcp, map_one, map_one]
  let k := E (topLine 1)
  have hk : (k : H) ≠ 1 := by
    intro h
    exact topLine_ne_one (E.injective ((Subtype.ext h).trans (map_one E).symm))
  have hfix := fifth_fixed f hf
  change E.symm (MulAut.conjNormal (c : H) (E (topLine 1))) = topLine 1 at hfix
  have he : MulAut.conjNormal (c : H) k = k := E.symm.injective
    (hfix.trans (E.symm_apply_apply _).symm)
  have hcomm : (c : H) * k * (c : H)⁻¹ = (k : H) := congrArg Subtype.val he
  have hnot : (k : H) ∉ D := fun hmem => hk (Subgroup.disjoint_def.mp hF.2.2.2.1 k.property hmem)
  apply hcn (hF.2.2.2.2.2 _ hnot _ c.property ?_)
  have hm := mul_inv_eq_iff_eq_mul.mp hcomm
  have hh : (k : H) * c * (k : H)⁻¹ = c := mul_inv_eq_iff_eq_mul.mpr hm.symm
  rw [hh]
  exact c.property

end

end OMA.P_mo_495690

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495690.main) := by
  intro h
  open OMA.P_mo_495690 in
  obtain ⟨C, hC, hcC, hnC⟩ := hall_exists
  open OMA.P_mo_495690 in
  obtain ⟨H, _, _, L, D, i, hi, hF, hL, ⟨e⟩⟩ :=
    @h 3 31 (by decide) (by decide) (by infer_instance) (by decide) (by decide)
      G inferInstance inferInstance K P frobenius sylowK (pEquiv.isCyclic.mp inferInstance)
      cardP A B inferInstance chief F inferInstance inferInstance inferInstance rho
      quotientEquiv chiefRep C hC hcC
  exact OMA.P_mo_495690.no_extension L D i hi hF hL (Nat.card_congr e.toEquiv |>.trans hnC)
