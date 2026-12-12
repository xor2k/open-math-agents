import OMAStatements.S_mo_122225
import Mathlib

open OMA.S_mo_122225
open scoped BigOperators

namespace PagodaProof

private def pack (R : Type) [CommRing R] : CommRingData R where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add

@[simp] private theorem pack_zero {R : Type} [CommRing R] : (pack R).zero = 0 := rfl
@[simp] private theorem pack_one {R : Type} [CommRing R] : (pack R).one = 1 := rfl
@[simp] private theorem pack_add {R : Type} [CommRing R] (a b : R) :
    (pack R).add a b = a + b := rfl

private abbrev asRing {R : Type} (r : CommRingData R) : CommRing R :=
  @CommRing.ofMinimalAxioms R ⟨r.add⟩ ⟨r.mul⟩ ⟨r.neg⟩ ⟨r.zero⟩ ⟨r.one⟩
    r.add_assoc r.zero_add r.add_left_neg r.mul_assoc r.mul_comm r.one_mul r.left_distrib

@[simp] private theorem pack_pow {R : Type} [CommRing R] (x : R) (n : Nat) :
    (pack R).pow x n = x ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [CommRingData.pow, ih, pow_succ']
    rfl

@[simp] private theorem pack_sub {R : Type} [CommRing R] (a b : R) :
    (pack R).sub a b = a - b := (sub_eq_add_neg a b).symm

private theorem sum_eq {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    natSum (pack R) n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [natSum, pack]
  | succ n ih => rw [natSum, Finset.sum_range_succ, ← ih]; rfl

private theorem coeff_mul_range {R : Type} [CommRing R] (n : Nat)
    (f g : PowerSeries R) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun p => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) n

private noncomputable def seriesCoeffs {R : Type} [CommRing R] (f : PowerSeries R) : Nat → R :=
  fun i => PowerSeries.coeff i f

@[simp] private theorem series_one {R : Type} [CommRing R] :
    seriesCoeffs (1 : PowerSeries R) = polyOne (pack R) := by
  funext n
  cases n <;> simp [seriesCoeffs, PowerSeries.coeff_one, polyOne, pack]

@[simp] private theorem series_zero {R : Type} [CommRing R] :
    seriesCoeffs (0 : PowerSeries R) = polyZero (pack R) := by
  funext n
  simp [seriesCoeffs, polyZero, pack]

@[simp] private theorem series_add {R : Type} [CommRing R] (f g : PowerSeries R) :
    seriesCoeffs (f + g) = polyAdd (pack R) (seriesCoeffs f) (seriesCoeffs g) := by
  funext n
  simp [seriesCoeffs, polyAdd, pack]

@[simp] private theorem series_mul {R : Type} [CommRing R] (f g : PowerSeries R) :
    seriesCoeffs (f * g) = polyMul (pack R) (seriesCoeffs f) (seriesCoeffs g) := by
  funext n
  rw [seriesCoeffs, coeff_mul_range, polyMul, sum_eq]
  rfl

@[simp] private theorem series_const {R : Type} [CommRing R] (a : R) :
    seriesCoeffs (PowerSeries.C a) = constPoly (pack R) a := by
  funext n
  cases n <;> simp [seriesCoeffs, PowerSeries.coeff_C, constPoly, pack]

private theorem const_pow {R : Type} [CommRing R] (a : R) (k : Nat) :
    polyPow (pack R) (constPoly (pack R) a) k = constPoly (pack R) (a ^ k) := by
  rw [← series_const, ← series_const, map_pow]
  induction k with
  | zero => simp [polyPow]
  | succ k ih => rw [polyPow, ih, pow_succ', series_mul]

private theorem const_zero {R : Type} [CommRing R] :
    constPoly (pack R) 0 = polyZero (pack R) := by
  rw [← series_const, map_zero, series_zero]

private theorem cohomology :
    type_of% OMA.S_mo_122225.main.1 := by
  intro d
  unfold h1Line h0Line
  split_ifs <;> (constructor <;> omega)

private theorem degree :
    type_of% OMA.S_mo_122225.main.2.1 := by
  intro g
  unfold cy3NormalDeg
  omega

private theorem splitCohomology :
    type_of% OMA.S_mo_122225.main.2.2.1 := by
  intro a b hab
  unfold h0Split h1Split h0Line h1Line
  split_ifs <;> omega

private theorem coord {R : Type} [CommRing R] {y i s z : R}
    (hi : y * i = 1) (hs : s * y = z) : s = z * i := by
  linear_combination i * hs - s * hi

private theorem charts :
    type_of% OMA.S_mo_122225.main.2.2.2.2.1 := by
  intro R r k hk
  let := asRing r
  have hr : r = pack R := rfl
  simp only [hr, piPlus0, piPlusInf, piMinus0, piMinusInf, OnPagodaHypersurface,
    transPlus0ToInf, transPlusInfTo0, transMinus0ToInf, transMinusInfTo0,
    flopMap0, flopMap0Inv]
  simp only [pack_pow, pack_sub]
  simp only [pack]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    ring
  · intro p
    ring
  · intro p
    ring
  · intro p
    ring
  · rintro ⟨s,u,w⟩ t ht
    change s * t = 1 at ht
    have hp : t * (s * s * u + s * w ^ k) = s * u + w ^ k := by
      linear_combination (s * u + w ^ k) * ht
    have hm : t * (s * s * u - s * w ^ k) = s * u - w ^ k := by
      linear_combination (s * u - w ^ k) * ht
    simp only [ChartPoint.mk.injEq, Prod.mk.injEq, true_and, and_true]
    have hu : t * (s * u) = u := by linear_combination u * ht
    have hpp : t * t * (s * s * u + s * w ^ k) - t * w ^ k = u := by
      linear_combination t * hp + hu
    have hmm : t * t * (s * s * u - s * w ^ k) + t * w ^ k = u := by
      linear_combination t * hm + hu
    simp [hp, hm, hpp, hmm]
  · rintro ⟨t,v,w⟩ s ht
    change s * t = 1 at ht
    simp only [ChartPoint.mk.injEq, true_and, and_true]
    constructor
    · linear_combination (s * t * v + v - s * w ^ k) * ht
    · linear_combination (s * t * v + v + s * w ^ k) * ht
  · intro p
    have hz : (0 : R) ^ k = 0 := zero_pow (by omega)
    simp only [Prod.mk.injEq]
    refine ⟨⟨fun h => ⟨h.1,h.2.2.2⟩, ?_⟩,
      ⟨fun h => ⟨h.2.1,h.2.2.2⟩, ?_⟩,
      ⟨fun h => ⟨h.1,h.2.2.2⟩, ?_⟩,
      ⟨fun h => ⟨h.2.1,h.2.2.2⟩, ?_⟩⟩ <;>
      rintro ⟨h₂,h₃⟩ <;> simp [h₂,h₃,hz]
  · intro u v z w i h hi
    have hz : z * i * u = z := by linear_combination z * hi
    have hz' : (z + w ^ k) * i * u = z + w ^ k := by
      linear_combination (z + w ^ k) * hi
    constructor
    · refine ⟨⟨z * i,u,w⟩, ?_, ?_⟩
      · simp only [Prod.mk.injEq, true_and, and_true]
        refine ⟨?_, hz⟩
        linear_combination -i * h + (z ^ 2 * i + v) * hi
      · rintro ⟨s,a,b⟩ hp
        simp only [Prod.mk.injEq] at hp
        obtain ⟨rfl, _, hs, rfl⟩ := hp
        exact congrArg (fun x => ChartPoint.mk x a b) (coord hi hs)
    · refine ⟨⟨(z + w ^ k) * i,u,w⟩, ?_, ?_⟩
      · simp only [Prod.mk.injEq, true_and, and_true]
        constructor
        · linear_combination -i * h + ((z + w ^ k) ^ 2 * i + v) * hi
        · linear_combination hz'
      · rintro ⟨s,a,b⟩ hp
        simp only [Prod.mk.injEq] at hp
        obtain ⟨rfl, _, hs, rfl⟩ := hp
        exact congrArg (fun x => ChartPoint.mk x a b) (coord hi (by linear_combination hs))
  · intro u v z w i h hi
    refine ⟨⟨(z + w ^ k) * i,v,w⟩, ?_, ?_⟩
    · simp only [Prod.mk.injEq, true_and, and_true]
      constructor
      · linear_combination -i * h + ((z + w ^ k) ^ 2 * i + u) * hi
      · linear_combination (z + w ^ k) * hi
    · rintro ⟨t,b,c⟩ hp
      simp only [Prod.mk.injEq] at hp
      obtain ⟨_, rfl, ht, rfl⟩ := hp
      exact congrArg (fun x => ChartPoint.mk x b c) (coord hi (by linear_combination ht))
  · rintro ⟨s,u,w⟩ i hi
    simp only [Prod.mk.injEq, ChartPoint.mk.injEq, true_and, and_true]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination (2 * s * w ^ k + (w ^ k)^2 * i) * hi
    · linear_combination (w ^ k) * hi
    · ring
    · ring

@[simp] private theorem pos_const {R : Type} [CommRing R] (a : R) (m : Int) :
    coeffPos (pack R) (constPoly (pack R) a) m = if m = 0 then a else 0 := by
  by_cases hm : m = 0
  · subst m
    rfl
  · by_cases h : 0 ≤ m
    · have ht : m.toNat ≠ 0 := by omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ht
      simp [coeffPos, hm, h, hn, constPoly, pack]
    · simp [coeffPos, hm, h, pack]

@[simp] private theorem neg_const {R : Type} [CommRing R] (a : R) (m : Int) :
    coeffNeg (pack R) (constPoly (pack R) a) m = if m = 0 then a else 0 := by
  have h : coeffNeg (pack R) (constPoly (pack R) a) m =
      coeffPos (pack R) (constPoly (pack R) a) (-m) := by
    simp [coeffNeg, coeffPos]
  rw [h, pos_const]
  simp

@[simp] private theorem pos_X {R : Type} [CommRing R] (m : Int) :
    coeffPos (pack R) (seriesCoeffs (PowerSeries.X : PowerSeries R)) m =
      if m = 1 then 1 else 0 := by
  by_cases h : 0 ≤ m
  · have hm : m.toNat = 1 ↔ m = 1 := by omega
    simp [coeffPos, h, hm, seriesCoeffs, PowerSeries.coeff_X]
  · have hm : m ≠ 1 := by omega
    simp [coeffPos, h, hm, pack]

@[simp] private theorem neg_X {R : Type} [CommRing R] (m : Int) :
    coeffNeg (pack R) (seriesCoeffs (PowerSeries.X : PowerSeries R)) m =
      if m = -1 then 1 else 0 := by
  have h : coeffNeg (pack R) (seriesCoeffs (PowerSeries.X : PowerSeries R)) m =
      coeffPos (pack R) (seriesCoeffs (PowerSeries.X : PowerSeries R)) (-m) := by
    simp [coeffNeg, coeffPos]
  rw [h, pos_X]
  congr 1
  apply propext
  omega

@[simp] private theorem pos_nat {R : Type} [CommRing R] (f : Nat → R) (n : Nat) :
    coeffPos (pack R) f (n : Int) = f n := by simp [coeffPos]

@[simp] private theorem neg_nat {R : Type} [CommRing R] (f : Nat → R) (n : Nat) :
    coeffNeg (pack R) f (-(n : Int)) = f n := by simp [coeffNeg]

private theorem gaugeAtiyah (R : Type) [CommRing R] :
    PagodaNormalEquivAtiyah (pack R) 1 := by
  let c : R → Nat → R := fun a => seriesCoeffs (PowerSeries.C a)
  let x := seriesCoeffs (PowerSeries.X : PowerSeries R)
  refine ⟨⟨c 0,c (-1),c 1,x⟩, ⟨c 1,c 0,x,c 1⟩, ?_, ?_, ?_⟩
  · refine ⟨⟨x,c 1,c (-1),c 0⟩, ?_, ?_⟩ <;>
      simp only [c, x, mat2PolyMul, mat2PolyOne, ← series_add, ← series_mul,
        ← series_one, ← series_zero, map_zero, map_one, map_neg] <;> simp
  · refine ⟨⟨c 1,c 0,seriesCoeffs (-PowerSeries.X),c 1⟩, ?_, ?_⟩ <;>
      simp only [c, x, mat2PolyMul, mat2PolyOne, ← series_add, ← series_mul,
        ← series_one, ← series_zero, map_zero, map_one] <;> simp
  · intro m
    simp only [c, x, series_const, pos_const, neg_const, pos_X, neg_X]
    have h₀ : m - 1 = 0 ↔ m = 1 := by omega
    have h₁ : m - 1 = -1 ↔ m = 0 := by omega
    have h₂ : m - 2 = 0 ↔ m = 2 := by omega
    have h₃ : m - 1 = 1 ↔ m = 2 := by omega
    by_cases hm : m = 2 <;> simp [h₀, h₁, h₂, h₃, hm, pack]

private theorem gauge (R : Type) (r : CommRingData R) :
    PagodaNormalEquivAtiyah r 1 ∧
      (r.one ≠ r.zero → ∀ k : Nat, k ≥ 2 → ¬ PagodaNormalEquivAtiyah r k) := by
  let := asRing r
  change PagodaNormalEquivAtiyah (pack R) 1 ∧
    (1 ≠ (0 : R) → ∀ k : Nat, k ≥ 2 → ¬ PagodaNormalEquivAtiyah (pack R) k)
  refine ⟨gaugeAtiyah R, ?_⟩
  intro hn k hk hg
  obtain ⟨P,Q,⟨B,hB,_⟩,_,h⟩ := hg
  have hk' : k ≠ 1 := by omega
  have h11 : P.a11 0 = 0 := by
    simpa [hk', coeffPos, coeffNeg, pack] using (h 2).1
  have h12 : P.a12 0 = 0 := by
    simpa [hk', coeffPos, coeffNeg, pack] using (h 2).2.1
  have hb := congrArg (fun M : Mat2 (Nat → R) => M.a11 0) hB
  have hz : (0 : R) = 1 := by
    simpa [mat2PolyMul, mat2PolyOne, polyAdd, polyMul, polyOne, natSum, h11, h12, pack] using hb
  exact hn hz.symm

private theorem classify {R : Type} [CommRing R] {k : Nat}
    (sec : PagodaSection (pack R) k) :
    sec.u = polyZero (pack R) ∧ sec.v = polyZero (pack R) ∧
    sec.w = constPoly (pack R) (sec.w 0) ∧
    sec.wTilde = constPoly (pack R) (sec.w 0) ∧ sec.w 0 ^ k = 0 := by
  have hw : sec.w = constPoly (pack R) (sec.w 0) := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      have hn : ¬ (((n + 1 : Nat) : Int) ≤ 0) := by omega
      simpa only [pos_nat, coeffNeg, if_neg hn, constPoly, pack_zero] using
        sec.w_match ((n + 1 : Nat) : Int)
  have hwt : sec.wTilde = constPoly (pack R) (sec.w 0) := by
    funext n
    have h := (sec.w_match (-(n : Int))).symm
    rw [neg_nat, hw] at h
    cases n with
    | zero => simpa [constPoly] using h
    | succ n =>
      have hn : -((n + 1 : Nat) : Int) ≠ 0 := by omega
      simpa only [pos_const, if_neg hn, constPoly, pack_zero] using h
  have hv := sec.v_match
  rw [hw, const_pow] at hv
  have hk : sec.w 0 ^ k = 0 := by
    have h := (hv 1).symm
    rw [pos_const, if_pos (by decide : (1 : Int) - 1 = 0)] at h
    simpa [coeffNeg, coeffPos] using h
  have hu : sec.u = polyZero (pack R) := by
    funext n
    have h := hv ((n : Int) + 2)
    have h₁ : ¬ ((n : Int) + 2 ≤ 0) := by omega
    have he : (n : Int) + 2 - 2 = n := by omega
    rw [he, pos_nat, hk, const_zero] at h
    simpa [coeffNeg, coeffPos, h₁, polyZero] using h.symm
  have hv' : sec.v = polyZero (pack R) := by
    funext n
    have h := hv (-(n : Int))
    have h₁ : ¬ (0 ≤ -(n : Int) - 2) := by omega
    rw [neg_nat, hu, hk, const_zero] at h
    simpa [coeffPos, polyZero] using h
  exact ⟨hu, hv', hw, hwt, hk⟩

private theorem makeSection {R : Type} [CommRing R] {k : Nat} (a : R) (ha : a ^ k = 0) :
    ∃ sec : PagodaSection (pack R) k, sec.w 0 = a := by
  refine ⟨⟨polyZero (pack R), polyZero (pack R), constPoly (pack R) a,
    constPoly (pack R) a, ?_, ?_⟩, rfl⟩
  · intro m
    simp
  · intro m
    rw [const_pow, ha, const_zero]
    simp [coeffNeg, coeffPos, polyZero]

private theorem sections :
    type_of% OMA.S_mo_122225.main.2.2.2.2.2.2.1 := by
  intro R r k hk
  let := asRing r
  have hr : r = pack R := rfl
  simp only [hr, pack_pow]
  refine ⟨classify, makeSection, ?_⟩
  intro h sec
  obtain ⟨hu,hv,hw,hwt,hk'⟩ := classify sec
  have hz : sec.w 0 = 0 := h _ k hk (by simpa only [pack_pow, pack_zero] using hk')
  exact ⟨hu,hv,hw.trans (by rw [hz, const_zero]),hwt.trans (by rw [hz, const_zero])⟩

private noncomputable def cut {R : Type} [CommRing R] (m : Nat)
    (f : PowerSeries R) : Fin m → R :=
  fun i => PowerSeries.coeff i.val f

private noncomputable def extend {R : Type} [CommRing R] {m : Nat}
    (f : Fin m → R) : PowerSeries R :=
  PowerSeries.mk fun i => if h : i < m then f ⟨i,h⟩ else 0

@[simp] private theorem cut_extend {R : Type} [CommRing R] {m : Nat} (f : Fin m → R) :
    cut m (extend f) = f := by
  funext i
  simp [cut, extend, i.isLt]

@[simp] private theorem cut_zero {R : Type} [CommRing R] (m : Nat) :
    cut m (0 : PowerSeries R) = truncZero (pack R) m := by
  funext i
  simp [cut, truncZero, pack]

@[simp] private theorem cut_one {R : Type} [CommRing R] (m : Nat) :
    cut m (1 : PowerSeries R) = truncOne (pack R) m := by
  funext i
  simp [cut, PowerSeries.coeff_one, truncOne, pack]

@[simp] private theorem cut_add {R : Type} [CommRing R] (m : Nat) (f g : PowerSeries R) :
    cut m (f + g) = truncAdd (pack R) m (cut m f) (cut m g) := by
  funext i
  simp [cut, truncAdd, pack]

@[simp] private theorem cut_neg {R : Type} [CommRing R] (m : Nat) (f : PowerSeries R) :
    cut m (-f) = truncNeg (pack R) m (cut m f) := by
  funext i
  simp [cut, truncNeg, pack]

@[simp] private theorem cut_mul {R : Type} [CommRing R] (m : Nat) (f g : PowerSeries R) :
    cut m (f * g) = truncMul (pack R) m (cut m f) (cut m g) := by
  funext i
  change PowerSeries.coeff i.val (f * g) = _
  rw [coeff_mul_range]
  unfold truncMul
  rw [sum_eq]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j < m := by
    have hj' := Finset.mem_range.mp hj
    have hi := i.isLt
    omega
  rw [dif_pos h]
  rfl

private theorem truncExists (R : Type) [CommRing R] (m : Nat) :
    ∃ tr : CommRingData (Fin m → R), IsTruncPolyRing (pack R) m tr := by
  refine ⟨⟨truncZero (pack R) m, truncOne (pack R) m, truncAdd (pack R) m,
    truncNeg (pack R) m, truncMul (pack R) m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  · intro a b c
    rw [← cut_extend a, ← cut_extend b, ← cut_extend c]
    simp only [← cut_add, add_assoc]
  · intro a b
    rw [← cut_extend a, ← cut_extend b]
    simp only [← cut_add, add_comm]
  · intro a
    rw [← cut_extend a]
    simp only [← cut_zero, ← cut_add, zero_add]
  · intro a
    rw [← cut_extend a]
    simp only [← cut_zero, ← cut_neg, ← cut_add, neg_add_cancel]
  · intro a b c
    rw [← cut_extend a, ← cut_extend b, ← cut_extend c]
    simp only [← cut_mul, mul_assoc]
  · intro a b
    rw [← cut_extend a, ← cut_extend b]
    simp only [← cut_mul, mul_comm]
  · intro a
    rw [← cut_extend a]
    simp only [← cut_one, ← cut_mul, one_mul]
  · intro a b c
    rw [← cut_extend a, ← cut_extend b, ← cut_extend c]
    simp only [← cut_add, ← cut_mul, mul_add]

private theorem cut_pow {R : Type} [CommRing R] {m : Nat}
    {tr : CommRingData (Fin m → R)} (ht : IsTruncPolyRing (pack R) m tr)
    (f : PowerSeries R) (k : Nat) : tr.pow (cut m f) k = cut m (f ^ k) := by
  induction k with
  | zero => simpa [CommRingData.pow] using ht.2.1
  | succ k ih => rw [CommRingData.pow, ih, ht.2.2.2.2, ← cut_mul, pow_succ']

private theorem cut_X {R : Type} [CommRing R] (m : Nat) :
    cut m (PowerSeries.X : PowerSeries R) = truncEps (pack R) m := by
  funext i
  simp [cut, truncEps, PowerSeries.coeff_X, pack]

private theorem firstCoefficient {R : Type} [CommRing R] (f : PowerSeries R)
    (h₀ : PowerSeries.coeff 0 f = 0) (h₁ : PowerSeries.coeff 1 f = 1) (k : Nat) :
    PowerSeries.coeff k (f ^ k) = 1 := by
  let g := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) f
  have hg : PowerSeries.coeff 0 g = 1 := by simpa [g] using h₁
  have hf : f = PowerSeries.X * g := by
    apply PowerSeries.ext
    intro n
    rw [← pow_one (PowerSeries.X : PowerSeries R), PowerSeries.coeff_X_pow_mul']
    cases n with
    | zero => simpa using h₀
    | succ n => simp [g]
  rw [hf, mul_pow, PowerSeries.coeff_X_pow_mul', if_pos (le_refl k), Nat.sub_self]
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, hg, one_pow]

private theorem obstruction (R : Type) [CommRing R] :
    type_of% (OMA.S_mo_122225.main.2.2.2.2.2.2.2 R (pack R)) := by
  refine ⟨truncExists R, ?_⟩
  change (1 : R) ≠ 0 → _
  intro hn
  constructor
  · intro tr ht sec
    let := asRing tr
    change PagodaSection (pack (Fin 2 → R)) 1 at sec
    have h := (classify sec).2.2.2.2
    rw [← pack_pow] at h
    change tr.mul (sec.w 0) tr.one = tr.zero at h
    rwa [tr.mul_comm, tr.one_mul] at h
  · intro k hk
    constructor
    · intro tr ht
      have hpow : tr.pow (truncEps (pack R) 2) k = tr.zero := by
        rw [← cut_X, cut_pow ht, ht.1]
        funext i
        have hi : i.val ≠ k := by
          have := i.isLt
          omega
        simp [cut, PowerSeries.coeff_X_pow, hi, truncZero, pack]
      have hne : truncEps (pack R) 2 ≠ tr.zero := by
        intro h
        have h' := congrFun (h.trans ht.1) (1 : Fin 2)
        exact hn (by simpa [truncEps, truncZero, pack] using h')
      let := asRing tr
      have h := makeSection (k := k) (truncEps (pack R) 2)
        (by
          rw [← pack_pow]
          exact hpow)
      obtain ⟨sec, hs⟩ := h
      exact ⟨sec, hs, fun hz => hne (hs.symm.trans hz)⟩
    · intro tr ht hs
      obtain ⟨sec,h₀,h₁⟩ := hs
      let := asRing tr
      have hnil : tr.pow (sec.w 0) k = tr.zero := by
        have hc := (classify (R := Fin (k + 1) → R) sec).2.2.2.2
        rw [← pack_pow] at hc
        exact hc
      let f := extend (sec.w 0)
      have hf₀ : PowerSeries.coeff 0 f = 0 := by
        simpa [f, extend] using
          (show (sec.w 0) ⟨0, Nat.zero_lt_succ k⟩ = (0 : R) from h₀)
      have hf₁ : PowerSeries.coeff 1 f = 1 := by
        have hi : 1 < k + 1 := by omega
        rw [show PowerSeries.coeff 1 f = (sec.w 0) ⟨1, hi⟩ by
          simp only [f, extend, PowerSeries.coeff_mk, dif_pos hi]]
        exact h₁
      have hp := cut_pow ht f k
      rw [show cut (k + 1) f = sec.w 0 from cut_extend _, hnil, ht.1] at hp
      have h := congrFun hp ⟨k, Nat.lt_succ_self k⟩
      exact hn (by simpa [cut, truncZero, pack, firstCoefficient f hf₀ hf₁ k] using h.symm)

end PagodaProof

open PagodaProof in
theorem OMA.solution : type_of% @OMA.S_mo_122225.main := by
  refine ⟨cohomology, degree, splitCohomology, by decide, charts, gauge, sections, ?_⟩
  intro R r
  let := asRing r
  exact obstruction R
