import OMAStatements.S_mo_130132
import Mathlib

open OMA.S_mo_130132
namespace CS
variable {r : ℕ} (R : SplitRootSystem r) (t : SatakeParam r) (w : R.W)

lemma rs (l : List ℚ) : ratSum l = l.sum := by
  induction l <;> simp [ratSum, *]

lemma rp (l : List ℚ) : ratProd l = l.prod := by
  induction l <;> simp [ratProd, *]

lemma ws (l : List (Weight r)) : wSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [wSum, ih, List.sum_cons]; rfl

lemma az : R.act w 0 = 0 := by
  have h : R.act w (0 + 0) = R.act w 0 + R.act w 0 := R.act_add _ _ _
  simpa using h

lemma an (x : Weight r) : R.act w (-x) = -R.act w x := by
  apply eq_neg_of_add_eq_zero_left
  change wAdd _ _ = _
  rw [← R.act_add]
  change R.act w (-x + x) = _
  rw [neg_add_cancel, az]

lemma tz : t.val 0 = 1 := by
  have h : t.val (0 + 0) = t.val 0 * t.val 0 := t.val_add _ _
  rw [zero_add] at h
  exact mul_left_cancel₀ (t.val_ne_zero 0) ((mul_one _).trans h).symm

lemma tn (x : Weight r) : t.val (wNeg x) = (t.val x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← t.val_add]
  change t.val (-x + x) = _
  rw [neg_add_cancel, tz]

lemma splitP : List.Perm (posPart R.posRoots R.act w ++ negPart R.posRoots R.act w)
    R.posRoots := List.filter_append_perm _ _

lemma delta : wAdd (deltaWeight R w) (deltaWeight R w) =
    wSub (twoRho R) (R.act w (twoRho R)) := by
  let p := (posPart R.posRoots R.act w).map (R.act w)
  let n := (negPart R.posRoots R.act w).map (R.act w)
  have hn : deltaWeight R w = -n.sum := by
    unfold deltaWeight
    rw [ws]
    have e : (n.map Neg.neg).sum = -n.sum := by
      generalize n = m
      induction m <;> simp [*, add_comm]
    unfold n at e
    rw [List.map_map] at e
    exact e
  have hp : p.sum + deltaWeight R w = twoRho R := by
    unfold deltaWeight twoRho
    rw [ws, ws, ← List.sum_append]
    exact (R.act_perm_pos w).sum_eq
  have ha (l : List (Weight r)) : R.act w (wSum l) = (l.map (R.act w)).sum := by
    induction l with
    | nil => exact az R w
    | cons x l ih => rw [wSum, R.act_add, ih, List.map_cons, List.sum_cons]; rfl
  have h : R.act w (twoRho R) = p.sum + n.sum := by
    unfold twoRho
    rw [ha, ← ((splitP R w).map (R.act w)).sum_eq, List.map_append, List.sum_append]
  change deltaWeight R w + deltaWeight R w = twoRho R - _
  rw [h, ← hp, hn]
  abel

def D (l : List (Weight r)) := (l.map (fun x => 1 - t.val (wNeg x))).prod

lemma twist (l : List (Weight r)) :
    D t l = ratNPow (-1) l.length * t.val (wSum (l.map wNeg)) * D t (l.map wNeg) := by
  induction l with
  | nil => simp only [D, List.map_nil, List.prod_nil, List.length_nil, ratNPow, wSum, one_mul, mul_one]; exact (tz t).symm
  | cons x l ih =>
    have hx : wNeg (wNeg x) = x := neg_neg x
    have e : t.val (wNeg x) * t.val x = 1 := by
      rw [tn, inv_mul_cancel₀ (t.val_ne_zero x)]
    have f : 1 - t.val (wNeg x) = -t.val (wNeg x) * (1 - t.val x) := by
      linear_combination -e
    simp only [List.length_cons, ratNPow, List.map_cons, wSum, t.val_add]
    change (1 - t.val (wNeg x)) * D t l = _ * ((1 - t.val (wNeg (wNeg x))) * D t (l.map wNeg))
    rw [hx, f, ih]
    ring

lemma denom : weylDenomProdAct R t w =
    weylSign R w * t.val (deltaWeight R w) * weylDenomProd R t := by
  let n := (negPart R.posRoots R.act w).map (R.act w)
  have a {l k : List (Weight r)} (h : l.Perm k) : D t k = D t l :=
    (h.map _).prod_eq.symm
  have b (l k : List (Weight r)) : D t (l ++ k) = D t l * D t k := by simp [D]
  unfold weylDenomProd
  rw [rp]
  have e : D t (R.posRoots.map (R.act w)) = weylDenomProdAct R t w := by
    simp [D, weylDenomProdAct, rp, Function.comp_def]
  rw [← e]
  change _ = _ * D t R.posRoots
  rw [a ((splitP R w).map (R.act w)), List.map_append, b, twist t n,
    a (R.act_perm_pos w), b]
  simp only [n, List.length_map, List.map_map, Function.comp_def, deltaWeight, weylSign]
  ring

lemma signInv : (weylSign R w)⁻¹ = weylSign R w := by
  unfold weylSign
  generalize (negPart R.posRoots R.act w).length = n
  induction n <;> simp [ratNPow, *]

lemma orbit (x : Weight r) (h : weylDenomSum R t = weylDenomProd R t) :
    casselmanShalikaSum R t x = weylCharacter R t x := by
  unfold casselmanShalikaSum weylCharacter weylNumSum
  rw [h]
  generalize R.weylElems = l
  induction l with
  | nil => simp [ratSum]
  | cons u l ih =>
    have e : wSub (R.act u x) (deltaWeight R u) =
        wAdd (R.act u x) (wNeg (deltaWeight R u)) := sub_eq_add_neg _ _
    rw [List.map_cons, List.map_cons, ratSum, ratSum, add_div, ih, e, t.val_add, tn, denom]
    simp only [div_eq_mul_inv, mul_inv_rev, signInv]
    ring

lemma invariant (u : R.W) (x : Weight r) :
    casselmanShalikaSum R (actSatake R u t) x = casselmanShalikaSum R t x := by
  unfold casselmanShalikaSum
  rw [rs, rs, ← ((R.mul_perm u).map
    (fun v => t.val (R.act v x) / weylDenomProdAct R t v)).sum_eq]
  have e (y : Weight r) : R.act u (wNeg y) = wNeg (R.act u y) := an R u y
  simp only [List.map_map, Function.comp_def, actSatake, weylDenomProdAct, e, R.act_mul]

lemma ms (q : ℚ) : modSqrt R q (wZero r) = 1 := by
  rw [modSqrt, R.modExp_zero, neg_zero]
  rfl

lemma normalize (q : ℚ) (x : Weight r) (hg : gkFactor R q t ≠ 0)
    (hz : casselmanShalikaSum R t (wZero r) = 1) :
    casselmanShalikaNorm R q t x = modSqrt R q x * casselmanShalikaSum R t x := by
  unfold casselmanShalikaNorm casselmanShalikaRaw
  rw [ms, hz, one_mul, mul_one, mul_right_comm, mul_div_cancel_right₀ _ hg]

lemma charZero (h : weylDenomSum R t = weylDenomProd R t)
    (hd : weylDenomProd R t ≠ 0) : weylCharacter R t (wZero r) = 1 := by
  have e (u : R.W) (y : Weight r) : wSub (R.act u (wZero r)) y = wNeg y := by
    change R.act u 0 - y = -y
    rw [az, zero_sub]
  have a : weylNumSum R t (wZero r) = weylDenomSum R t := by
    simp only [weylNumSum, weylDenomSum, e]
  rw [weylCharacter, a, h, div_self hd]

lemma evalNorm (q : ℚ) (x : Weight r) (h : weylDenomSum R t = weylDenomProd R t)
    (hd : weylDenomProd R t ≠ 0) (hg : gkFactor R q t ≠ 0) :
    casselmanShalikaNorm R q t x = modSqrt R q x * weylCharacter R t x := by
  rw [normalize R t q x hg ((orbit R t _ h).trans (charZero R t h hd)), orbit R t _ h]

lemma zp (a : ℚ) (n : ℤ) : ratZPow a n = a ^ n := by
  have e (m : ℕ) : ratNPow a m = a ^ m := by
    induction m <;> simp [ratNPow, *, pow_succ']
  cases n <;> simp [ratZPow, e, zpow_negSucc]

def T2 (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) : SatakeParam 2 where
  val a := x ^ a 0 * y ^ a 1
  val_ne_zero a := by simp [hx, hy, zpow_ne_zero]
  val_add a b := by simp only [wAdd, zpow_add₀ hx, zpow_add₀ hy]; ring

def T3 (x y z : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) : SatakeParam 3 where
  val a := x ^ a 0 * y ^ a 1 * z ^ a 2
  val_ne_zero a := by simp [hx, hy, hz, zpow_ne_zero]
  val_add a b := by simp only [wAdd, zpow_add₀ hx, zpow_add₀ hy, zpow_add₀ hz]; ring

def i2 : Fin 2 → Fin 2 → Fin 2 :=
  ![![0, 1], ![1, 0]]

def m2 : Fin 2 → Fin 2 → Fin 2 :=
  ![![0, 1], ![1, 0]]

set_option maxHeartbeats 4000000 in
def G2 : SplitRootSystem 2 where
  W := Fin 2
  weylElems := [0, 1]
  mul := m2
  posRoots := [vec2 1 (-1)]
  act w x j := x (i2 w j)
  act_add _ _ _ := rfl
  act_mul u w x := by
    have e : ∀ a b j, i2 (m2 a b) j = i2 b (i2 a j) := by decide
    funext j
    exact congrArg x (e u w j)
  mul_perm := by decide
  act_perm_pos := by decide
  modExp a := a 0 - a 1
  modExp_zero := rfl

def i3 : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

def m3 : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 3, 2, 5, 4], ![2, 4, 0, 5, 1, 3], ![3, 5, 1, 4, 0, 2], ![4, 2, 5, 0, 3, 1], ![5, 3, 4, 1, 2, 0]]

set_option maxHeartbeats 4000000 in
def G3 : SplitRootSystem 3 where
  W := Fin 6
  weylElems := [0, 1, 2, 3, 4, 5]
  mul := m3
  posRoots := [vec3 1 (-1) 0, vec3 0 1 (-1), vec3 1 0 (-1)]
  act w x j := x (i3 w j)
  act_add _ _ _ := rfl
  act_mul u w x := by
    have e : ∀ a b j, i3 (m3 a b) j = i3 b (i3 a j) := by decide
    funext j
    exact congrArg x (e u w j)
  mul_perm := by decide
  act_perm_pos := by decide
  modExp a := 2 * (a 0 - a 2)
  modExp_zero := rfl

variable (x y z : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
include hx hy in
lemma d2 : weylDenomProd G2 (T2 x y hx hy) = 1 - x⁻¹ * y := by
  change (1 - x ^ (-1 : ℤ) * y ^ (1 : ℤ)) * 1 = _
  simp

lemma s2 : weylDenomSum G2 (T2 x y hx hy) = weylDenomProd G2 (T2 x y hx hy) := by
  rw [d2]
  change 1 * (x ^ (0 : ℤ) * y ^ (0 : ℤ)) +
    (ratNPow (-1) 1 * (x ^ (-1 : ℤ) * y ^ (1 : ℤ)) + 0) = _
  simp [ratNPow, sub_eq_add_neg]

lemma n2 (a b : ℤ) : weylNumSum G2 (T2 x y hx hy) (vec2 a b) =
    x ^ a * y ^ b - x ^ (b - 1) * y ^ (a + 1) := by
  change 1 * (x ^ (a - 0) * y ^ (b - 0)) +
    (ratNPow (-1) 1 * (x ^ (b - 1) * y ^ (a - (-1))) + 0) = _
  simp [ratNPow, sub_eq_add_neg]

def F (a b c : ℤ) := x ^ a * y ^ b * z ^ c

lemma d3 : weylDenomProd G3 (T3 x y z hx hy hz) =
    (1 - x⁻¹ * y) * (1 - y⁻¹ * z) * (1 - x⁻¹ * z) := by
  change (1 - F x y z (-1) 1 0) * ((1 - F x y z 0 (-1) 1) *
    ((1 - F x y z (-1) 0 1) * 1)) = _
  simp [F, mul_assoc]

set_option maxHeartbeats 2000000 in
lemma s3 : weylDenomSum G3 (T3 x y z hx hy hz) = weylDenomProd G3 (T3 x y z hx hy hz) := by
  rw [d3]
  let f := F x y z
  change 1 * f 0 0 0 + (ratNPow (-1) 1 * f 0 (-1) 1 + (ratNPow (-1) 1 * f (-1) 1 0 +
    (ratNPow (-1) 2 * f (-1) (-1) 2 + (ratNPow (-1) 2 * f (-2) 1 1 + (ratNPow (-1) 3 * f (-2) 0 2 + 0))))) = _
  norm_num [ratNPow, f, F, zpow_neg]
  field_simp
  ring

set_option maxHeartbeats 2000000 in
lemma n3 (a b c : ℤ) : weylNumSum G3 (T3 x y z hx hy hz) (vec3 a b c) =
    F x y z a b c - F x y z a (c - 1) (b + 1) - F x y z (b - 1) (a + 1) c +
    F x y z (b - 1) (c - 1) (a + 2) + F x y z (c - 2) (a + 1) (b + 1) -
    F x y z (c - 2) b (a + 2) := by
  let f := F x y z
  change 1 * f (a - 0) (b - 0) (c - 0) + (ratNPow (-1) 1 * f (a - 0) (c - 1) (b - (-1)) +
    (ratNPow (-1) 1 * f (b - 1) (a - (-1)) (c - 0) + (ratNPow (-1) 2 * f (b - 1) (c - 1) (a - (-2)) +
    (ratNPow (-1) 2 * f (c - 2) (a - (-1)) (b - (-1)) + (ratNPow (-1) 3 * f (c - 2) (b - 0) (a - (-2)) + 0))))) = _
  simp only [ratNPow, f, sub_zero, sub_neg_eq_add]
  ring

include hx hy in
lemma schur (a b : ℤ) (hab : b ≤ a) :
    gl2Schur x y a b * (1 - x⁻¹ * y) =
      x ^ a * y ^ b - x ^ (b - 1) * y ^ (a + 1) := by
  let f (k : ℕ) := x ^ (a - (k : ℤ)) * y ^ (b + (k : ℤ))
  have step (k : ℕ) : f (k+1) = f k * (x⁻¹ * y) := by
    unfold f
    rw [Nat.cast_add, Nat.cast_one, ← sub_sub, ← add_assoc, zpow_sub₀ hx,
      zpow_add₀ hy (b + k), zpow_one, zpow_one, div_eq_mul_inv]
    ring
  have tel (n : ℕ) : ((List.range n).map f).sum * (1 - x⁻¹ * y) = f 0 - f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        add_mul, ih, step]
      ring
  unfold gl2Schur
  simp only [rs, zp, Int.ofNat_eq_natCast]
  change ((List.range _).map f).sum * _ = _
  rw [tel]
  unfold f
  rw [show a - (↑((a - b).toNat + 1) : ℤ) = b - 1 by omega,
      show b + (↑((a - b).toNat + 1) : ℤ) = a + 1 by omega]
  simp

include hx in
lemma reg (h : x ≠ y) : 1 - x⁻¹ * y ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  apply h
  calc
    x = x * 1 := (mul_one _).symm
    _ = x * (x⁻¹ * y) := congrArg (x * ·) e
    _ = y := mul_inv_cancel_left₀ hx y

set_option maxHeartbeats 2000000 in
lemma chars (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    weylCharacter G3 (T3 x y z hx hy hz) (vec3 1 0 0) = x + y + z ∧
    weylCharacter G3 (T3 x y z hx hy hz) (vec3 1 1 0) = x*y + y*z + x*z := by
  have hd : weylDenomProd G3 (T3 x y z hx hy hz) ≠ 0 := by
    rw [d3]
    exact mul_ne_zero (mul_ne_zero (reg x y hx hxy) (reg y z hy hyz)) (reg x z hx hxz)
  constructor <;> rw [weylCharacter, s3, div_eq_iff hd, n3, d3] <;>
    norm_num [F, zpow_neg] <;> field_simp <;> ring

end CS
open CS

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_130132.main := by
  refine ⟨fun _ R t w => ⟨delta R w, denom R t w⟩, ?_, ?_, ?_⟩
  · intro r R t q x h hd
    have hz := (orbit R t (wZero r) h).trans (charZero R t h hd)
    refine ⟨orbit R t x h, ?_, charZero R t h hd, ?_, evalNorm R t q x h hd, ?_⟩
    · rw [casselmanShalikaRaw, orbit R t x h]
    · rw [casselmanShalikaRaw, ms, hz, one_mul, mul_one]
    · intro u hg hu
      have hu0 := (invariant R t u (wZero r)).trans hz
      rw [normalize _ _ _ _ hu hu0, normalize _ _ _ _ hg hz, invariant]
  · refine ⟨G2, rfl, rfl, fun _ => rfl, ?_⟩
    intro x y q hx hy hxy
    refine ⟨T2 x y hx hy, ?_, s2 x y hx hy, ?_⟩
    · intro a
      rw [zp, zp]
      rfl
    · intro hg a b hab
      have hd : weylDenomProd G2 (T2 x y hx hy) ≠ 0 := by
        rw [d2]
        exact reg x y hx hxy
      rw [evalNorm _ _ _ _ (s2 x y hx hy) hd hg]
      congr 1
      rw [weylCharacter, s2, div_eq_iff hd, n2, d2, schur x y hx hy a b hab]
  · refine ⟨G3, rfl, rfl, fun _ => rfl, ?_⟩
    intro x y z q hx hy hz hxy hyz hxz
    refine ⟨T3 x y z hx hy hz, ?_, s3 x y z hx hy hz, ?_⟩
    · intro a
      rw [zp, zp, zp]
      rfl
    · intro hg
      have hd : weylDenomProd G3 (T3 x y z hx hy hz) ≠ 0 := by
        rw [d3]
        exact mul_ne_zero (mul_ne_zero (reg x y hx hxy) (reg y z hy hyz)) (reg x z hx hxz)
      have e := evalNorm G3 (T3 x y z hx hy hz) q
      have c := chars x y z hx hy hz hxy hyz hxz
      constructor
      · rw [e _ (s3 x y z hx hy hz) hd hg, c.1]
        <;> rfl
      · rw [e _ (s3 x y z hx hy hz) hd hg, c.2]
        <;> rfl
