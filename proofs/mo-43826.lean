import OMAStatements.S_mo_43826
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Ring

open Polynomial

namespace OMA.P_mo_43826

private def powerSums {K : Type*} [CommRing K] (s : Multiset K) : PowerSeries K :=
  PowerSeries.mk fun n => (s.map (fun x => x ^ n)).sum

private lemma reverse_X_sub_C {K : Type*} [Field K] (x : K) :
    (X - C x).reverse = 1 - C x * X := by
  rw [Polynomial.reverse, natDegree_X_sub_C, reflect_sub, reflect_C, pow_one]
  have hx : (X : Polynomial K) = C 1 * X ^ 1 := by simp
  conv_lhs => rw [hx, reflect_C_mul_X_pow, revAt_le (le_refl 1)]
  simp

private lemma geometric_mul {K : Type*} [CommRing K] (x : K) :
    (1 - PowerSeries.C x * PowerSeries.X) * PowerSeries.mk (fun n => x ^ n) = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n => simp [pow_succ']

/-- The product rule expresses the power sums of the roots using the reciprocal polynomial. -/
private lemma powerSums_mul_reverse {K : Type*} [Field K] (s : Multiset K) :
    let q : Polynomial K := ((s.map (fun x => X - C x)).prod).reverse
    (q : PowerSeries K) * (PowerSeries.C (s.card : K) - powerSums s) =
      PowerSeries.X * (Polynomial.derivative q : PowerSeries K) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [powerSums, Polynomial.reverse, Polynomial.reflect_one]
    ext n
    simp
  | cons x s ih =>
    let p : Polynomial K := (s.map (fun x => X - C x)).prod
    let q := p.reverse
    let l : Polynomial K := 1 - C x * X
    let g : PowerSeries K := PowerSeries.mk (fun n => x ^ n)
    have hsum : powerSums (x ::ₘ s) = g + powerSums s := by
      apply PowerSeries.ext
      intro n
      simp [powerSums, g]
    have hl : (l : PowerSeries K) * (1 - g) =
        PowerSeries.X * (l.derivative : PowerSeries K) := by
      rw [mul_sub, mul_one]
      have h := geometric_mul x
      simp only [l, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one,
        Polynomial.coe_C, Polynomial.coe_X, g, h, derivative_sub, derivative_one,
        derivative_C_mul, derivative_X, mul_one, zero_sub, Polynomial.coe_neg]
      ring
    change (q : PowerSeries K) * (PowerSeries.C (s.card : K) - powerSums s) =
      PowerSeries.X * (Polynomial.derivative q : PowerSeries K) at ih
    simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, reverse_X_sub_C,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, map_add, map_one, hsum]
    change ((l * q : Polynomial K) : PowerSeries K) *
        (PowerSeries.C (s.card : K) + 1 - (g + powerSums s)) =
      PowerSeries.X * ((l * q).derivative : PowerSeries K)
    rw [derivative_mul]
    push_cast
    calc
      _ = (l : PowerSeries K) * (1 - g) * q +
          (q : PowerSeries K) * (PowerSeries.C (s.card : K) - powerSums s) * l := by ring
      _ = _ := by rw [hl, ih]; ring

private noncomputable def reciprocalSeries {K : Type*} [Field K] (d : ℕ) (q : Polynomial K) :
    PowerSeries K :=
  PowerSeries.C (d : K) -
    PowerSeries.X * (q.derivative : PowerSeries K) * (q : PowerSeries K)⁻¹

/-- Both inversion of a unit and multiplication by `X` after differentiation respect truncation. -/
private lemma trunc_reciprocalSeries {K : Type*} [Field K] (d n : ℕ)
    (q : Polynomial K) (hq : q.coeff 0 ≠ 0) :
    let r := PowerSeries.trunc (n + 1) (q : PowerSeries K)
    PowerSeries.trunc (n + 1) (reciprocalSeries d r) =
      PowerSeries.trunc (n + 1) (reciprocalSeries d q) := by
  let r := PowerSeries.trunc (n + 1) (q : PowerSeries K)
  change PowerSeries.trunc (n + 1) (reciprocalSeries d r) =
    PowerSeries.trunc (n + 1) (reciprocalSeries d q)
  have hmul {u v w : PowerSeries K}
      (h : PowerSeries.trunc (n + 1) u = PowerSeries.trunc (n + 1) v) :
      PowerSeries.trunc (n + 1) (u * w) = PowerSeries.trunc (n + 1) (v * w) := by
    rw [← PowerSeries.trunc_trunc_mul u w, ← PowerSeries.trunc_trunc_mul v w, h]
  have hr : r.coeff 0 ≠ 0 := by
    simpa [r, PowerSeries.coeff_trunc] using hq
  have inv_r := PowerSeries.mul_inv_cancel (r : PowerSeries K) (by simpa using hr)
  have inv_q := PowerSeries.mul_inv_cancel (q : PowerSeries K) (by simpa using hq)
  have hinv := hmul (w := (r : PowerSeries K)⁻¹ * (q : PowerSeries K)⁻¹)
    (PowerSeries.trunc_trunc (n := n + 1) (q : PowerSeries K))
  have hswap : (q : PowerSeries K) * ((r : PowerSeries K)⁻¹ * (q : PowerSeries K)⁻¹) =
      (q : PowerSeries K) * (q : PowerSeries K)⁻¹ * (r : PowerSeries K)⁻¹ := by ring
  rw [← mul_assoc, inv_r, one_mul, hswap, inv_q, one_mul] at hinv
  have hderiv : PowerSeries.trunc (n + 1) (PowerSeries.X * (r.derivative : PowerSeries K)) =
      PowerSeries.trunc (n + 1) (PowerSeries.X * (q.derivative : PowerSeries K)) := by
    ext i
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
    split_ifs with hi
    · cases i with
      | zero => simp
      | succ i =>
        simp only [PowerSeries.coeff_succ_X_mul, coeff_coe, coeff_derivative]
        rw [show r.coeff (i + 1) = q.coeff (i + 1) by simp [r, PowerSeries.coeff_trunc, hi]]
    · rfl
  simp only [reciprocalSeries, map_sub]
  rw [hmul hderiv, mul_comm (PowerSeries.X * (q.derivative : PowerSeries K)),
    hmul hinv.symm, mul_comm]

private lemma trace_powers (f : Polynomial (ZMod 2)) (hf : Irreducible f) (hm : f.Monic) :
    PowerSeries.mk (fun n => Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.root f ^ n)) =
      reciprocalSeries f.natDegree f.reverse := by
  classical
  let : Fact (Irreducible f) := ⟨hf⟩
  let : FiniteDimensional (ZMod 2) (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  let E := AlgebraicClosure (ZMod 2)
  let ι := algebraMap (ZMod 2) E
  let p := f.map ι
  let s := p.roots
  have hsplit : p.Splits := IsAlgClosed.splits _
  have hdeg : p.natDegree = f.natDegree := natDegree_map_eq_of_injective ι.injective f
  have hcard : s.card = f.natDegree := hsplit.natDegree_eq_card_roots.symm.trans hdeg
  have hnodup : s.Nodup :=
    nodup_roots ((PerfectField.separable_of_irreducible hf).map (f := ι))
  let T : PowerSeries (ZMod 2) := PowerSeries.mk
    (fun n => Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.root f ^ n))
  have hT : PowerSeries.map ι T = powerSums s := by
    apply PowerSeries.ext
    intro n
    simp only [T, powerSums, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rw [trace_eq_sum_embeddings E]
    let e := AdjoinRoot.equiv E (ZMod 2) f hf.ne_zero
    calc
      _ = ∑ x : {x // x ∈ s}, (x.val : E) ^ n := by
        refine Fintype.sum_equiv e _ _ fun σ => ?_
        rw [map_pow]
        rfl
      _ = _ := by
        rw [Finset.sum_mem_multiset s _ (fun x => x ^ n) (fun _ => rfl),
          Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup.dedup]
  have hrev : f.reverse.map ι = p.reverse := by
    rw [Polynomial.reverse, Polynomial.reverse, hdeg, reflect_map]
  have hprod : p = (s.map (fun x => X - C x)).prod :=
    hsplit.eq_prod_roots_of_monic (hm.map ι)
  have hlog :
      (f.reverse : PowerSeries (ZMod 2)) * (PowerSeries.C (f.natDegree : ZMod 2) - T) =
        PowerSeries.X * (f.reverse.derivative : PowerSeries (ZMod 2)) := by
    apply PowerSeries.map_injective ι ι.injective
    simp only [map_mul, map_sub, map_natCast, PowerSeries.map_X, hT,
      ← Polynomial.polynomial_map_coe, ← derivative_map, hrev, ← hcard]
    have h := powerSums_mul_reverse s
    dsimp only at h
    rwa [← hprod] at h
  have hinv : (f.reverse : PowerSeries (ZMod 2)) * (f.reverse : PowerSeries (ZMod 2))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [coeff_zero_reverse, hm.leadingCoeff])
  change T = reciprocalSeries f.natDegree f.reverse
  unfold reciprocalSeries
  rw [← hlog]
  rw [mul_comm (f.reverse : PowerSeries (ZMod 2)), mul_assoc, hinv, mul_one]
  ring

end OMA.P_mo_43826

open OMA.P_mo_43826 in
theorem OMA.solution : type_of% @OMA.S_mo_43826.main := by
  intro a f hf
  have hcoeff : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hm : f.Monic := hcoeff _ (leadingCoeff_ne_zero.mpr hf.ne_zero)
  have htrunc := trunc_reciprocalSeries f.natDegree a.natDegree f.reverse
    (by simp [coeff_zero_reverse, hm.leadingCoeff])
  rw [← AdjoinRoot.aeval_eq a, aeval_def, eval₂_eq_sum_range, map_sum]
  unfold S_mo_43826.traceFromReciprocal
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  congr 1
  have h := congrArg (PowerSeries.coeff i) (trace_powers f hf hm)
  rw [PowerSeries.coeff_mk] at h
  rw [h]
  have hi' := Finset.mem_range.mp hi
  have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff i) htrunc
  simpa only [PowerSeries.coeff_trunc, if_pos hi', reciprocalSeries] using hc.symm
