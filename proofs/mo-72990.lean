import OMAStatements.S_mo_72990
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_72990_Helper

open OMA.S_mo_72990

def vecAdd {p q : Nat} (u v : LatVec p q) : LatVec p q :=
  (fun i => u.1 i + v.1 i, fun j => u.2 j + v.2 j)

def repWord {α : Type} (a b : α) : Nat → List α
  | 0 => []
  | n + 1 => a :: b :: repWord a b n

lemma latVec_ext {p q : Nat} {u v : LatVec p q}
    (h1 : ∀ i, u.1 i = v.1 i) (h2 : ∀ j, u.2 j = v.2 j) : u = v := by
  cases u; cases v; congr 1 <;> funext k <;> [exact h1 k; exact h2 k]

lemma sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h _), h]

lemma sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; ring

lemma sumFin_eq_zero {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) : sumFin n f = 0 :=
  (sumFin_congr (g := fun _ => 0) h).trans (sumFin_zero n)

lemma sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; ring

lemma sumFin_sub (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; ring

lemma sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih]; ring

lemma sumFin_single {n : Nat} (k : Fin n) (f : Fin n → Int)
    (hf : ∀ i, i ≠ k → f i = 0) : sumFin n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val = n
    · have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk'
      have h0 : sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        apply sumFin_eq_zero
        intro i
        apply hf
        intro heq
        have := congrArg Fin.val heq
        simp at this
        omega
      rw [h0, zero_add]
    · have hklt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        apply hf
        intro heq
        have := congrArg Fin.val heq
        simp at this
        omega
      have hrec : sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          f ⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩ := by
        apply ih k'
        intro i hi
        apply hf
        intro heq
        apply hi
        apply Fin.ext
        have h' := congrArg Fin.val heq
        exact h'
      rw [hrec, hlast, add_zero]

lemma sumFin_nonneg (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _)
    have h2 := hf ⟨n, Nat.lt_succ_self n⟩
    omega

lemma sumFin_eq_zero_of_nonneg (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i)
    (hsum : sumFin n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin] at hsum
    have h1 : 0 ≤ sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      sumFin_nonneg n _ (fun i => hf _)
    have h2 : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩ := hf _
    have h1z : sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by omega
    have h2z : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by omega
    have hrec := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _) h1z
    intro i
    by_cases hi : i.val = n
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      rw [this, h2z]
    · have hilt : i.val < n := by omega
      exact hrec ⟨i.val, hilt⟩

lemma le_sumFin_of_nonneg (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    ∀ k : Fin n, f k ≤ sumFin n f := by
  induction n with
  | zero => intro k; exact Fin.elim0 k
  | succ n ih =>
    intro k
    simp only [sumFin]
    have h1 : 0 ≤ sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      sumFin_nonneg n _ (fun i => hf _)
    have h2 : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩ := hf _
    by_cases hk : k.val = n
    · have : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      rw [this]
      omega
    · have hklt : k.val < n := by omega
      have hrec := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _) ⟨k.val, hklt⟩
      dsimp at hrec
      omega

lemma bilin_comm {p q : Nat} (u v : LatVec p q) : bilin u v = bilin v u := by
  simp only [bilin]
  congr 1 <;> apply sumFin_congr <;> intro i <;> ring

lemma bilin_add_left {p q : Nat} (u1 u2 v : LatVec p q) :
    bilin (vecAdd u1 u2) v = bilin u1 v + bilin u2 v := by
  simp only [bilin, vecAdd]
  have h1 : sumFin p (fun i => (u1.1 i + u2.1 i) * v.1 i) =
      sumFin p (fun i => u1.1 i * v.1 i + u2.1 i * v.1 i) :=
    sumFin_congr (fun i => by ring)
  have h2 : sumFin q (fun j => (u1.2 j + u2.2 j) * v.2 j) =
      sumFin q (fun j => u1.2 j * v.2 j + u2.2 j * v.2 j) :=
    sumFin_congr (fun j => by ring)
  rw [h1, h2, sumFin_add, sumFin_add]
  ring

lemma bilin_add_right {p q : Nat} (u v1 v2 : LatVec p q) :
    bilin u (vecAdd v1 v2) = bilin u v1 + bilin u v2 := by
  rw [bilin_comm, bilin_add_left, bilin_comm v1 u, bilin_comm v2 u]

lemma bilin_sub_left {p q : Nat} (u1 u2 v : LatVec p q) :
    bilin (vecSub u1 u2) v = bilin u1 v - bilin u2 v := by
  simp only [bilin, vecSub]
  have h1 : sumFin p (fun i => (u1.1 i - u2.1 i) * v.1 i) =
      sumFin p (fun i => u1.1 i * v.1 i - u2.1 i * v.1 i) :=
    sumFin_congr (fun i => by ring)
  have h2 : sumFin q (fun j => (u1.2 j - u2.2 j) * v.2 j) =
      sumFin q (fun j => u1.2 j * v.2 j - u2.2 j * v.2 j) :=
    sumFin_congr (fun j => by ring)
  rw [h1, h2, sumFin_sub, sumFin_sub]
  ring

lemma bilin_smul_left {p q : Nat} (c : Int) (u v : LatVec p q) :
    bilin (vecSmul c u) v = c * bilin u v := by
  simp only [bilin, vecSmul]
  have h1 : sumFin p (fun i => c * u.1 i * v.1 i) = sumFin p (fun i => c * (u.1 i * v.1 i)) :=
    sumFin_congr (fun i => by ring)
  have h2 : sumFin q (fun j => c * u.2 j * v.2 j) = sumFin q (fun j => c * (u.2 j * v.2 j)) :=
    sumFin_congr (fun j => by ring)
  rw [h1, h2, sumFin_mul_left, sumFin_mul_left]
  ring

lemma bilin_posBasis_left {p q : Nat} (k : Fin p) (v : LatVec p q) :
    bilin (posBasis k) v = v.1 k := by
  simp only [bilin, posBasis]
  have h1 : sumFin p (fun i => (if i.val = k.val then (1 : Int) else 0) * v.1 i) = v.1 k := by
    rw [sumFin_single k _ (fun i hi => by
      have hne : i.val ≠ k.val := fun h => hi (Fin.ext h)
      simp [hne])]
    simp
  have h2 : sumFin q (fun j => (0 : Int) * v.2 j) = 0 :=
    sumFin_eq_zero (fun _ => by ring)
  rw [h1, h2, sub_zero]

lemma bilin_posBasis_right {p q : Nat} (v : LatVec p q) (k : Fin p) :
    bilin v (posBasis k) = v.1 k := by
  rw [bilin_comm, bilin_posBasis_left]

lemma bilin_negBasis_left {p q : Nat} (k : Fin q) (v : LatVec p q) :
    bilin (negBasis k) v = -v.2 k := by
  simp only [bilin, negBasis]
  have h1 : sumFin p (fun i => (0 : Int) * v.1 i) = 0 :=
    sumFin_eq_zero (fun _ => by ring)
  have h2 : sumFin q (fun j => (if j.val = k.val then (1 : Int) else 0) * v.2 j) = v.2 k := by
    rw [sumFin_single k _ (fun j hj => by
      have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
      simp [hne])]
    simp
  rw [h1, h2, zero_sub]

lemma bilin_negBasis_right {p q : Nat} (v : LatVec p q) (k : Fin q) :
    bilin v (negBasis k) = -v.2 k := by
  rw [bilin_comm, bilin_negBasis_left]

lemma quad_posBasis {p q : Nat} (k : Fin p) : quad (posBasis (q := q) k) = 1 := by
  unfold quad
  rw [bilin_posBasis_left]
  simp [posBasis]

lemma quad_negBasis {p q : Nat} (k : Fin q) : quad (negBasis (p := p) k) = -1 := by
  unfold quad
  rw [bilin_negBasis_left]
  simp [negBasis]

lemma posBasis_bilin_posBasis {p q : Nat} {i j : Fin p} (h : i ≠ j) :
    bilin (posBasis (q := q) i) (posBasis j) = 0 := by
  rw [bilin_posBasis_left]
  simp only [posBasis]
  have hne' : i.val ≠ j.val := fun heq => h (Fin.ext heq)
  simp [hne']

lemma negBasis_bilin_negBasis {p q : Nat} {i j : Fin q} (h : i ≠ j) :
    bilin (negBasis (p := p) i) (negBasis j) = 0 := by
  rw [bilin_negBasis_left]
  simp only [negBasis]
  have hne' : i.val ≠ j.val := fun heq => h (Fin.ext heq)
  simp [hne']

lemma posBasis_bilin_negBasis {p q : Nat} (i : Fin p) (j : Fin q) :
    bilin (posBasis i) (negBasis j) = 0 := by
  rw [bilin_posBasis_left]
  simp [negBasis]

lemma quad_sq_eq_one {p q : Nat} {r : LatVec p q} (hr : isUnitRoot r) :
    quad r * quad r = 1 := by
  rcases hr with h | h <;> rw [h] <;> try norm_num

lemma bilin_refl_left {p q : Nat} (r u v : LatVec p q) :
    bilin (OMA.S_mo_72990.refl r u) v = bilin u v - 2 * quad r * bilin u r * bilin r v := by
  simp only [OMA.S_mo_72990.refl]
  rw [bilin_sub_left, bilin_smul_left]
  try ring

lemma bilin_refl_r {p q : Nat} {r : LatVec p q} (hr : isUnitRoot r) (v : LatVec p q) :
    bilin (OMA.S_mo_72990.refl r v) r = -bilin v r := by
  rw [bilin_refl_left]
  have hq : quad r * quad r = 1 := quad_sq_eq_one hr
  change bilin v r - 2 * quad r * bilin v r * quad r = -bilin v r
  linear_combination (-2 * bilin v r) * hq

lemma part1 {p q : Nat} (r u v : LatVec p q) (hr : isUnitRoot r) :
    OMA.S_mo_72990.refl r (OMA.S_mo_72990.refl r v) = v ∧
    bilin (OMA.S_mo_72990.refl r u) (OMA.S_mo_72990.refl r v) = bilin u v ∧
    quad (OMA.S_mo_72990.refl r v) = quad v ∧
    OMA.S_mo_72990.refl r r = vecNeg r ∧
    (OMA.S_mo_72990.refl r v = v ↔ bilin v r = 0) := by
  have hq : quad r * quad r = 1 := quad_sq_eq_one hr
  have h_inv : OMA.S_mo_72990.refl r (OMA.S_mo_72990.refl r v) = v := by
    apply latVec_ext
    · intro i
      show (OMA.S_mo_72990.refl r v).1 i -
        2 * quad r * bilin (OMA.S_mo_72990.refl r v) r * r.1 i = v.1 i
      rw [bilin_refl_r hr]
      show v.1 i - 2 * quad r * bilin v r * r.1 i - 2 * quad r * -bilin v r * r.1 i = v.1 i
      ring
    · intro j
      show (OMA.S_mo_72990.refl r v).2 j -
        2 * quad r * bilin (OMA.S_mo_72990.refl r v) r * r.2 j = v.2 j
      rw [bilin_refl_r hr]
      show v.2 j - 2 * quad r * bilin v r * r.2 j - 2 * quad r * -bilin v r * r.2 j = v.2 j
      ring
  have h_bilin_all : ∀ u, bilin (OMA.S_mo_72990.refl r u) (OMA.S_mo_72990.refl r v) = bilin u v := by
    intro u
    have e1 := bilin_refl_left r u (OMA.S_mo_72990.refl r v)
    have e2 : bilin u (OMA.S_mo_72990.refl r v) = bilin v u - 2 * quad r * bilin v r * bilin r u := by
      rw [bilin_comm, bilin_refl_left]
    have e3 : bilin r (OMA.S_mo_72990.refl r v) = -bilin v r := by
      rw [bilin_comm, bilin_refl_r hr]
    rw [e1, e2, e3, bilin_comm v u, bilin_comm r u]
    ring
  have h_neg : OMA.S_mo_72990.refl r r = vecNeg r := by
    apply latVec_ext
    · intro i
      show r.1 i - 2 * quad r * quad r * r.1 i = -r.1 i
      linear_combination (-2 * r.1 i) * hq
    · intro j
      show r.2 j - 2 * quad r * quad r * r.2 j = -r.2 j
      linear_combination (-2 * r.2 j) * hq
  have h_fix : OMA.S_mo_72990.refl r v = v ↔ bilin v r = 0 := by
    constructor
    · intro h
      have h1 : bilin (OMA.S_mo_72990.refl r v) r = bilin v r := by rw [h]
      rw [bilin_refl_r hr] at h1
      omega
    · intro h
      apply latVec_ext <;> intro k <;> simp [OMA.S_mo_72990.refl, vecSub, vecSmul, h]
  exact ⟨h_inv, h_bilin_all u, h_bilin_all v, h_neg, h_fix⟩

lemma quad_add {p q : Nat} (u v : LatVec p q) :
    quad (vecAdd u v) = quad u + 2 * bilin u v + quad v := by
  simp only [quad]
  rw [bilin_add_left, bilin_add_right, bilin_add_right, bilin_comm v u]
  ring

lemma parabolic_family {p q : Nat} (s : Int) (hs : s = 1 ∨ s = -1)
    (x y z b : LatVec p q)
    (hx : quad x = s) (hy : quad y = -s) (hz : quad z = -s)
    (hxy : bilin x y = 0) (hxz : bilin x z = 0) (hyz : bilin y z = 0)
    (hbx : bilin b x = 0) (hby : bilin b y = 0) (hbz : bilin b z = 0) :
    ∃ (w : Nat → List (LatVec p q)),
      (∀ n, isReflWord (w n) ∧
        applyReflWord (w n) b = b ∧
        applyReflWord (w n) x =
          vecAdd (vecSmul (2 * (n : Int) * (n : Int) + 1) x)
            (vecAdd (vecSmul (2 * (n : Int)) y)
              (vecSmul (2 * (n : Int) * (n : Int)) z))) := by
  have hxx : bilin x x = s := hx
  have hyy : bilin y y = -s := hy
  have hzz : bilin z z = -s := hz
  let r1 : LatVec p q := vecAdd x (vecAdd y z)
  let r2 : LatVec p q := y
  have hr1_quad : quad r1 = -s := by
    dsimp [r1]
    rw [quad_add, quad_add, bilin_add_right, hx, hy, hz, hxy, hxz, hyz]
    ring
  have hr2_quad : quad r2 = -s := hy
  have hr1_unit : isUnitRoot r1 := by
    rcases hs with rfl | rfl
    · right; exact hr1_quad
    · left; rw [hr1_quad]; ring
  have hr2_unit : isUnitRoot r2 := by
    rcases hs with rfl | rfl
    · right; exact hr2_quad
    · left; rw [hr2_quad]; ring
  have hbr1 : bilin b r1 = 0 := by
    dsimp [r1]
    rw [bilin_add_right, bilin_add_right, hbx, hby, hbz]
    ring
  have hbr2 : bilin b r2 = 0 := hby
  refine ⟨repWord r1 r2, fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨trivial, rfl, ?_⟩
    apply latVec_ext <;> intro k <;> simp [repWord, applyReflWord, vecAdd, vecSmul]
  | succ n ih =>
    rcases ih with ⟨hw, hb, hv⟩
    refine ⟨⟨hr1_unit, hr2_unit, hw⟩, ?_, ?_⟩
    · simp only [repWord, applyReflWord]
      rw [hb]
      have h2 : OMA.S_mo_72990.refl r2 b = b := (part1 r2 b b hr2_unit).2.2.2.2.mpr hbr2
      have h1 : OMA.S_mo_72990.refl r1 b = b := (part1 r1 b b hr1_unit).2.2.2.2.mpr hbr1
      rw [h2, h1]
    · simp only [repWord, applyReflWord]
      rw [hv]
      set v := vecAdd (vecSmul (2 * (n : Int) * (n : Int) + 1) x)
        (vecAdd (vecSmul (2 * (n : Int)) y) (vecSmul (2 * (n : Int) * (n : Int)) z)) with hvdef
      have hvr2 : bilin v r2 = -(2 * (n : Int) * s) := by
        rw [hvdef]
        rw [bilin_add_left, bilin_add_left, bilin_smul_left, bilin_smul_left, bilin_smul_left]
        change (2 * (n : Int) * (n : Int) + 1) * bilin x y +
          (2 * (n : Int) * quad y + 2 * (n : Int) * (n : Int) * bilin z y) = -(2 * (n : Int) * s)
        rw [bilin_comm z y, hxy, hy, hyz]
        ring
      set u := OMA.S_mo_72990.refl r2 v with hudef
      have hur1 : bilin u r1 = (2 * (n : Int) + 1) * s := by
        rw [hudef, bilin_refl_left, hvdef]
        rw [bilin_add_left, bilin_add_left,
          bilin_smul_left, bilin_smul_left, bilin_smul_left]
        rw [← hvdef, hvr2, hr2_quad]
        simp only [r1, r2, bilin_add_right]
        rw [bilin_comm y x, bilin_comm z x, bilin_comm z y,
          hxx, hyy, hzz, hxy, hxz, hyz]
        rcases hs with rfl | rfl <;> ring
      apply latVec_ext
      · intro i
        show (v.1 i - 2 * quad r2 * bilin v r2 * r2.1 i) -
          2 * quad r1 * bilin u r1 * r1.1 i = _
        rw [hr1_quad, hr2_quad, hvr2, hur1, hvdef]
        simp only [r1, r2, vecAdd, vecSmul, Nat.cast_add, Nat.cast_one]
        rcases hs with rfl | rfl <;> ring
      · intro j
        show (v.2 j - 2 * quad r2 * bilin v r2 * r2.2 j) -
          2 * quad r1 * bilin u r1 * r1.2 j = _
        rw [hr1_quad, hr2_quad, hvr2, hur1, hvdef]
        simp only [r1, r2, vecAdd, vecSmul, Nat.cast_add, Nat.cast_one]
        rcases hs with rfl | rfl <;> ring

lemma quad_applyReflWord {p q : Nat} (w : List (LatVec p q)) (hw : isReflWord w)
    (v : LatVec p q) : quad (applyReflWord w v) = quad v := by
  induction w with
  | nil => rfl
  | cons r rs ih =>
    rcases hw with ⟨hr, hrs⟩
    simp only [applyReflWord]
    rw [(part1 r (applyReflWord rs v) (applyReflWord rs v) hr).2.2.1, ih hrs]

lemma int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := Int.neg_nonneg.mpr h
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by ring
    omega

lemma int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1

lemma int_sq_le_one {x : Int} (h : x * x ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  by_contra hnot
  have hgt : x ≥ 2 ∨ x ≤ -2 := by omega
  rcases hgt with hge | hle
  · have : 4 ≤ x * x := by
      have h1 : 2 * 2 ≤ x * x := Int.mul_le_mul hge hge (by omega) (by omega)
      omega
    omega
  · have hnx : 2 ≤ -x := by omega
    have : 4 ≤ x * x := by
      have h1 : 2 * 2 ≤ (-x) * (-x) := Int.mul_le_mul hnx hnx (by omega) (by omega)
      have h2 : (-x) * (-x) = x * x := by ring
      omega
    omega

lemma nat_sq_inj {m n : Nat} (h : 2 * (m : Int) * (m : Int) + 1 = 2 * (n : Int) * (n : Int) + 1) :
    m = n := by
  have hsq : (m : Int) * m = (n : Int) * n := by linarith
  have hdiff : ((m : Int) - n) * ((m : Int) + n) = 0 := by
    linear_combination hsq
  rcases Int.mul_eq_zero.mp hdiff with h1 | h2 <;> omega

end OMA.S_mo_72990_Helper

open OMA.S_mo_72990 OMA.S_mo_72990_Helper in
theorem OMA.solution : type_of% @OMA.S_mo_72990.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q r u v hr
    exact part1 r u v hr
  · intro p q hp hq
    let e0 : LatVec p q := posBasis ⟨0, by omega⟩
    let e1 : LatVec p q := posBasis ⟨1, by omega⟩
    let f0 : LatVec p q := negBasis ⟨0, by omega⟩
    let f1 : LatVec p q := negBasis ⟨1, by omega⟩
    have he0 : quad e0 = 1 := quad_posBasis _
    have he1 : quad e1 = 1 := quad_posBasis _
    have hpar := parabolic_family 1 (Or.inl rfl) e1 f0 f1 e0
      he1 (quad_negBasis _) (quad_negBasis _)
      (posBasis_bilin_negBasis _ _) (posBasis_bilin_negBasis _ _)
      (negBasis_bilin_negBasis (by intro h; have := congrArg Fin.val h; simp at this))
      (posBasis_bilin_posBasis (by intro h; have := congrArg Fin.val h; simp at this))
      (posBasis_bilin_negBasis _ _) (posBasis_bilin_negBasis _ _)
    rcases hpar with ⟨w, hw⟩
    have hcoord : ∀ n : Nat, (applyReflWord (w n) e1).1 ⟨1, by omega⟩ = 2 * (n : Int) * (n : Int) + 1 := by
      intro n
      rw [(hw n).2.2]
      simp [vecAdd, vecSmul, e1, f0, f1, posBasis, negBasis]
    refine ⟨he0, he1, w, fun n => ?_, fun m n hmn => ?_⟩
    · rcases hw n with ⟨hw1, hw2, _⟩
      refine ⟨hw1, hw2, ?_, hcoord n⟩
      rw [quad_applyReflWord (w n) hw1 e1, he1]
    · have hc : (applyReflWord (w m) e1).1 ⟨1, by omega⟩ = (applyReflWord (w n) e1).1 ⟨1, by omega⟩ := by
        rw [hmn]
      rw [hcoord m, hcoord n] at hc
      exact nat_sq_inj hc
  · intro p q hp hq
    let f0 : LatVec p q := negBasis ⟨0, by omega⟩
    let f1 : LatVec p q := negBasis ⟨1, by omega⟩
    let e0 : LatVec p q := posBasis ⟨0, by omega⟩
    let e1 : LatVec p q := posBasis ⟨1, by omega⟩
    have hf0 : quad f0 = -1 := quad_negBasis _
    have hf1 : quad f1 = -1 := quad_negBasis _
    have hpar := parabolic_family (-1) (Or.inr rfl) f1 e0 e1 f0
      hf1 (by rw [quad_posBasis]; ring) (by rw [quad_posBasis]; ring)
      (by rw [bilin_comm]; exact posBasis_bilin_negBasis _ _)
      (by rw [bilin_comm]; exact posBasis_bilin_negBasis _ _)
      (posBasis_bilin_posBasis (by intro h; have := congrArg Fin.val h; simp at this))
      (negBasis_bilin_negBasis (by intro h; have := congrArg Fin.val h; simp at this))
      (by rw [bilin_comm]; exact posBasis_bilin_negBasis _ _)
      (by rw [bilin_comm]; exact posBasis_bilin_negBasis _ _)
    rcases hpar with ⟨w, hw⟩
    have hcoord : ∀ n : Nat, (applyReflWord (w n) f1).2 ⟨1, by omega⟩ = 2 * (n : Int) * (n : Int) + 1 := by
      intro n
      rw [(hw n).2.2]
      simp [vecAdd, vecSmul, f1, e0, e1, posBasis, negBasis]
    refine ⟨hf0, hf1, w, fun n => ?_, fun m n hmn => ?_⟩
    · rcases hw n with ⟨hw1, hw2, _⟩
      refine ⟨hw1, hw2, ?_, hcoord n⟩
      rw [quad_applyReflWord (w n) hw1 f1, hf1]
    · have hc : (applyReflWord (w m) f1).2 ⟨1, by omega⟩ = (applyReflWord (w n) f1).2 ⟨1, by omega⟩ := by
        rw [hmn]
      rw [hcoord m, hcoord n] at hc
      exact nat_sq_inj hc
  · refine ⟨?_, ?_, ?_⟩
    · intro q v hv
      have hv0 : v.1 ⟨0, by omega⟩ = 0 := by
        have := bilin_posBasis_right v ⟨0, by omega⟩
        omega
      have hv1 : ∀ i : Fin 1, v.1 i = 0 := fun i => by
        have : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [this, hv0]
      have hsum1 : sumFin 1 (fun i => v.1 i * v.1 i) = 0 := by
        simp [sumFin, hv1]
      have hquad : quad v = -sumFin q (fun j => v.2 j * v.2 j) := by
        simp only [quad, bilin, hsum1, zero_sub]
      have hnn : 0 ≤ sumFin q (fun j => v.2 j * v.2 j) :=
        sumFin_nonneg q _ (fun j => int_sq_nonneg _)
      refine ⟨by omega, ?_, ?_⟩
      · constructor
        · intro hq0
          have hsum0 : sumFin q (fun j => v.2 j * v.2 j) = 0 := by omega
          have hj0 := sumFin_eq_zero_of_nonneg q _ (fun j => int_sq_nonneg _) hsum0
          apply latVec_ext
          · intro i; exact hv1 i
          · intro j; exact int_sq_eq_zero (hj0 j)
        · intro hzero
          rw [hzero]
          simp [quad, bilin, vecZero, sumFin_zero]
      · intro hunit j
        have hqneg1 : quad v = -1 := by
          rcases hunit with h1 | h1 <;> omega
        have hsum1' : sumFin q (fun k => v.2 k * v.2 k) = 1 := by omega
        have hle : v.2 j * v.2 j ≤ sumFin q (fun k => v.2 k * v.2 k) :=
          le_sumFin_of_nonneg q _ (fun k => int_sq_nonneg _) j
        exact int_sq_le_one (by omega)
    · intro p v hv
      have hv0 : v.2 ⟨0, by omega⟩ = 0 := by
        have := bilin_negBasis_right v ⟨0, by omega⟩
        omega
      have hv1 : ∀ j : Fin 1, v.2 j = 0 := fun j => by
        have : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [this, hv0]
      have hsum2 : sumFin 1 (fun j => v.2 j * v.2 j) = 0 := by
        simp [sumFin, hv1]
      have hquad : quad v = sumFin p (fun i => v.1 i * v.1 i) := by
        simp only [quad, bilin, hsum2, sub_zero]
      have hnn : 0 ≤ sumFin p (fun i => v.1 i * v.1 i) :=
        sumFin_nonneg p _ (fun i => int_sq_nonneg _)
      refine ⟨by omega, ?_, ?_⟩
      · constructor
        · intro hq0
          have hsum0 : sumFin p (fun i => v.1 i * v.1 i) = 0 := by omega
          have hi0 := sumFin_eq_zero_of_nonneg p _ (fun i => int_sq_nonneg _) hsum0
          apply latVec_ext
          · intro i; exact int_sq_eq_zero (hi0 i)
          · intro j; exact hv1 j
        · intro hzero
          rw [hzero]
          simp [quad, bilin, vecZero, sumFin_zero]
      · intro hunit i
        have hq1 : quad v = 1 := by
          rcases hunit with h1 | h1 <;> omega
        have hsum1' : sumFin p (fun k => v.1 k * v.1 k) = 1 := by omega
        have hle : v.1 i * v.1 i ≤ sumFin p (fun k => v.1 k * v.1 k) :=
          le_sumFin_of_nonneg p _ (fun k => int_sq_nonneg _) i
        exact int_sq_le_one (by omega)
    · intro p hp
      let e0 : LatVec p 1 := posBasis ⟨0, by omega⟩
      let e1 : LatVec p 1 := posBasis ⟨1, by omega⟩
      let e2 : LatVec p 1 := posBasis ⟨2, by omega⟩
      let f0 : LatVec p 1 := negBasis ⟨0, by omega⟩
      have he0 : quad e0 = 1 := quad_posBasis _
      have hf0 : quad f0 = -1 := quad_negBasis _
      have hpar := parabolic_family (-1) (Or.inr rfl) f0 e1 e2 e0
        hf0 (by rw [quad_posBasis]; ring) (by rw [quad_posBasis]; ring)
        (by rw [bilin_comm]; exact posBasis_bilin_negBasis _ _)
        (by rw [bilin_comm]; exact posBasis_bilin_negBasis _ _)
        (posBasis_bilin_posBasis (by intro h; have := congrArg Fin.val h; simp at this))
        (posBasis_bilin_negBasis _ _)
        (posBasis_bilin_posBasis (by intro h; have := congrArg Fin.val h; simp at this))
        (posBasis_bilin_posBasis (by intro h; have := congrArg Fin.val h; simp at this))
      rcases hpar with ⟨w, hw⟩
      have hcoord : ∀ n : Nat, (applyReflWord (w n) f0).2 ⟨0, by omega⟩ = 2 * (n : Int) * (n : Int) + 1 := by
        intro n
        rw [(hw n).2.2]
        simp [vecAdd, vecSmul, f0, e1, e2, posBasis, negBasis]
      refine ⟨he0, w, fun n => ⟨(hw n).1, (hw n).2.1, hcoord n⟩, fun m n hmn => ?_⟩
      have hc : (applyReflWord (w m) f0).2 ⟨0, by omega⟩ = (applyReflWord (w n) f0).2 ⟨0, by omega⟩ := by
        rw [hmn]
      rw [hcoord m, hcoord n] at hc
      exact nat_sq_inj hc
