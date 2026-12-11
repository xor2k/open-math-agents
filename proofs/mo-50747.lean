import OMAStatements.S_mo_50747

namespace OMA.S_mo_50747_sol

open Polynomial OMA.S_mo_50747
open scoped LaurentPolynomial PowerSeries

noncomputable section

variable {R : Type*} [CommRing R]

private theorem chart_X (w : Rˣ) (n : ℕ) :
    chart w n X = C (w : R) * X ^ n := by simp [chart]

private theorem alg_C (f : R[X] →ₐ[R] R[X]) (r : R) : f (C r) = C r :=
  f.commutes r

private theorem toL_C (r : R) :
    toLaurent (C r) = LaurentPolynomial.C r := by simp

private theorem toL_X : toLaurent (X : R[X]) = LaurentPolynomial.T 1 := by simp

private theorem inf_C (r : R) :
    atInfinity (C r) = LaurentPolynomial.C r := by
  change LaurentPolynomial.invert (toLaurent (C r)) = _
  rw [toL_C, LaurentPolynomial.invert_C]

private theorem inf_X : atInfinity (X : R[X]) = LaurentPolynomial.T (-1) := by
  change LaurentPolynomial.invert (toLaurent (X : R[X])) = _
  rw [toL_X, LaurentPolynomial.invert_T]

private def laurentMonomials (a : Rˣ) (n : ℤ) : Multiplicative ℤ →* R[T;T⁻¹] where
  toFun k := LaurentPolynomial.C (↑(a ^ Multiplicative.toAdd k) : R) *
    LaurentPolynomial.T (Multiplicative.toAdd k * n)
  map_one' := by simp [LaurentPolynomial.T_zero]
  map_mul' x y := by
    change LaurentPolynomial.C (↑(a ^ (x.toAdd + y.toAdd)) : R) *
      LaurentPolynomial.T ((x.toAdd + y.toAdd) * n) = _
    simp only [zpow_add, Units.val_mul, map_mul, add_mul, LaurentPolynomial.T_add]
    ring

private def laurentSubst (a : Rˣ) (n : ℤ) : R[T;T⁻¹] →+* R[T;T⁻¹] :=
  AddMonoidAlgebra.liftNCRingHom LaurentPolynomial.C (laurentMonomials a n)
    (fun _ _ => Commute.all _ _)

private theorem subst_C (a : Rˣ) (n : ℤ) (r : R) :
    laurentSubst a n (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  rw [← LaurentPolynomial.single_eq_C, laurentSubst, AddMonoidAlgebra.liftNCRingHom_single]
  change LaurentPolynomial.C r * laurentMonomials a n 1 = _
  rw [map_one, mul_one]
  rfl

private theorem subst_T (a : Rˣ) (n k : ℤ) :
    laurentSubst a n (LaurentPolynomial.T k) =
      LaurentPolynomial.C (↑(a ^ k) : R) * LaurentPolynomial.T (k * n) := by
  change laurentSubst a n (AddMonoidAlgebra.single k 1) = _
  rw [laurentSubst, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

private theorem glues_of_eval (f g : R[X] →ₐ[R] R[X]) (a : Rˣ) (n : ℤ)
    (hf : toLaurent (f X) = LaurentPolynomial.C (a : R) * LaurentPolynomial.T n)
    (hg : atInfinity (g X) = LaurentPolynomial.C (↑a⁻¹ : R) * LaurentPolynomial.T (-n)) :
    Glues f g := by
  refine ⟨laurentSubst a n, Polynomial.ringHom_ext ?_ ?_, Polynomial.ringHom_ext ?_ ?_⟩
  · intro r
    change laurentSubst a n (toLaurent (C r)) = toLaurent (f (C r))
    rw [alg_C, toL_C, subst_C]
  · change laurentSubst a n (toLaurent X) = toLaurent (f X)
    rw [toL_X, subst_T, hf, zpow_one, one_mul]
  · intro r
    change laurentSubst a n (atInfinity (C r)) = atInfinity (g (C r))
    rw [alg_C, inf_C, subst_C]
  · change laurentSubst a n (atInfinity X) = atInfinity (g X)
    rw [inf_X, subst_T, hg, zpow_neg_one, neg_one_mul]

private theorem chart_glues (w : Rˣ) : Glues (chart w 2) (chart w⁻¹ 2) := by
  apply glues_of_eval _ _ w 2
  · rw [chart_X, map_mul, map_pow, toL_C, toL_X, LaurentPolynomial.T_pow]
    norm_num
  · rw [chart_X, map_mul, map_pow, inf_C, inf_X, LaurentPolynomial.T_pow]
    norm_num

private theorem quadratic_sq (w : Rˣ) :
    (QuadraticAlgebra.omega : QuadraticChart w) * QuadraticAlgebra.omega =
      algebraMap R[X] (QuadraticChart w) (C (↑w⁻¹ : R) * X) := by
  rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

private theorem chart_cancel (w : Rˣ) :
    chart w 2 (C (↑w⁻¹ : R) * X) = X ^ 2 := by
  rw [map_mul, alg_C, chart_X, ← mul_assoc, ← C_mul]
  simp

private def toChart (w : Rˣ) : QuadraticChart w →+* R[X] where
  toFun z := chart w 2 z.re + chart w 2 z.im * X
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul,
      add_zero, map_add, map_mul]
    rw [← map_mul (chart w 2) (C (↑w⁻¹ : R)) X, chart_cancel]
    ring

private def fromChart (w : Rˣ) : R[X] →+* QuadraticChart w :=
  eval₂RingHom ((algebraMap R[X] (QuadraticChart w)).comp C) QuadraticAlgebra.omega

private theorem toChart_base (w : Rˣ) (p : R[X]) :
    toChart w (algebraMap R[X] (QuadraticChart w) p) = chart w 2 p := by
  simp [toChart]

private theorem toChart_omega (w : Rˣ) :
    toChart w QuadraticAlgebra.omega = X := by simp [toChart]

private theorem fromChart_X (w : Rˣ) :
    fromChart w X = QuadraticAlgebra.omega := by simp [fromChart]

private theorem fromChart_C (w : Rˣ) (r : R) :
    fromChart w (C r) = algebraMap R[X] (QuadraticChart w) (C r) := by
  simp [fromChart]

private theorem fromChart_base (w : Rˣ) :
    (fromChart w).comp (chart w 2).toRingHom = algebraMap R[X] (QuadraticChart w) := by
  apply Polynomial.ringHom_ext
  · intro r
    change fromChart w (chart w 2 (C r)) = _
    rw [alg_C, fromChart_C]
  · change fromChart w (chart w 2 X) = _
    rw [chart_X, map_mul, map_pow, fromChart_C, fromChart_X, sq, quadratic_sq,
      ← map_mul, ← mul_assoc, ← C_mul]
    simp

private theorem presents (w : Rˣ) : PresentsChart w := by
  refine ⟨RingEquiv.ofRingHom (toChart w) (fromChart w) ?_ ?_, ?_, toChart_omega w⟩
  · apply Polynomial.ringHom_ext
    · intro r
      change toChart w (fromChart w (C r)) = C r
      rw [fromChart_C, toChart_base, alg_C]
    · change toChart w (fromChart w X) = X
      rw [fromChart_X, toChart_omega]
  · apply RingHom.ext
    intro z
    change fromChart w (toChart w z) = z
    have h (p : R[X]) : fromChart w (chart w 2 p) =
        algebraMap R[X] (QuadraticChart w) p := RingHom.congr_fun (fromChart_base w) p
    have hz : algebraMap R[X] (QuadraticChart w) z.re +
        algebraMap R[X] (QuadraticChart w) z.im * QuadraticAlgebra.omega = z := by
      ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    change fromChart w (chart w 2 z.re + chart w 2 z.im * X) = z
    rw [map_add, map_mul, fromChart_X, h, h, hz]
  · exact RingHom.ext (toChart_base w)

private theorem basis_zero (w : Rˣ) : chartBasis w 0 = 1 := by
  ext <;> simp [chartBasis, QuadraticAlgebra.basis, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private theorem basis_one (w : Rˣ) : chartBasis w 1 = QuadraticAlgebra.omega := by
  ext <;> simp [chartBasis, QuadraticAlgebra.basis]

private theorem chart_trace (w : Rˣ) (z : QuadraticChart w) :
    Algebra.trace R[X] (QuadraticChart w) z = 2 * z.re := by
  rw [Algebra.trace_eq_matrix_trace (chartBasis w), Matrix.trace_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, basis_zero, basis_one, mul_one]
  change z.re + (z * QuadraticAlgebra.omega).im = _
  simp [QuadraticAlgebra.im_mul, two_mul]

private theorem chart_discr (w : Rˣ) :
    chartDiscriminant w = C (4 * (↑w⁻¹ : R)) * X := by
  rw [chartDiscriminant, Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basis_zero, basis_one,
    mul_one, one_mul, chart_trace, quadratic_sq]
  rw [map_mul C, C_ofNat]
  simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.omega_re, QuadraticAlgebra.algebraMap_re]
  ring

private theorem branch (w : Rˣ) (p : Ideal R[X]) (hp : p.IsPrime) :
    chart w 2 X ∈ p ↔ X ∈ p := by
  rw [chart_X, ← hp.pow_mem_iff_mem (r := (X : R[X])) 2 (by decide : 0 < 2)]
  constructor
  · intro h
    have h' := p.mul_mem_left (C (↑w⁻¹ : R)) h
    simpa [← mul_assoc, ← C_mul] using h'
  · exact p.mul_mem_left _

private theorem discr_span (w : Rˣ) (h : IsUnit (2 : R)) :
    Ideal.span {chartDiscriminant w} = Ideal.span {(X : R[X])} := by
  rw [chart_discr]
  have h4 : IsUnit (4 * (↑w⁻¹ : R)) := by
    convert (h.mul h).mul (w⁻¹).isUnit using 1
    norm_num
  exact Ideal.span_singleton_mul_left_unit (h4.map C) X

private def scale (s : Rˣ) : R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofAlgHom (aeval (C (s : R) * X)) (aeval (C (↑s⁻¹ : R) * X))
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply]
      simp [← mul_assoc, ← C_mul])
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply]
      simp [← mul_assoc, ← C_mul])

private theorem scale_X (s : Rˣ) : scale s X = C (s : R) * X := by
  change aeval (C (s : R) * X) X = _
  rw [aeval_X]

private theorem scale_glues (e f : R[X] →ₐ[R] R[X]) (s : Rˣ)
    (he : e X = C (s : R) * X) (hf : f X = C (↑s⁻¹ : R) * X) : Glues e f := by
  apply glues_of_eval _ _ s 1
  · rw [he, map_mul, toL_C, toL_X]
  · rw [hf, map_mul, inf_C, inf_X]

private theorem chart_comp (f : R[X] →ₐ[R] R[X]) (w z s : Rˣ)
    (hf : f X = C (s : R) * X) (hs : z * s ^ 2 = w) :
    f.comp (chart z 2) = chart w 2 := by
  apply Polynomial.algHom_ext
  change f (chart z 2 X) = chart w 2 X
  rw [chart_X, chart_X, map_mul, map_pow, alg_C, hf, mul_pow, ← C_pow,
    ← mul_assoc, ← C_mul]
  exact congrArg (fun t : Rˣ => C (t : R) * X ^ 2) hs

private theorem eq_scale [IsDomain R] (f : R[X] →ₐ[R] R[X]) (w z : Rˣ)
    (h : f.comp (chart z 2) = chart w 2) :
    ∃ s : Rˣ, f X = C (s : R) * X ∧ z * s ^ 2 = w := by
  have hx : f (chart z 2 X) = chart w 2 X := AlgHom.congr_fun h X
  rw [chart_X, chart_X, map_mul, map_pow, alg_C] at hx
  have hd := congrArg natDegree hx
  rw [natDegree_C_mul z.ne_zero, natDegree_pow, natDegree_C_mul w.ne_zero,
    natDegree_pow, natDegree_X] at hd
  have hlin : (f X).natDegree ≤ 1 := by omega
  obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hlin
  have h0 := congrArg (fun p : R[X] => p.coeff 0) hx
  have hb : (z : R) * b ^ 2 = 0 := by
    simpa [hab, pow_two, mul_coeff_zero, coeff_C_mul] using h0
  have hb0 : b = 0 := mul_self_eq_zero.mp
    (by simpa only [sq] using (mul_eq_zero.mp hb).resolve_left z.ne_zero)
  rw [hb0, map_zero, add_zero] at hab
  rw [hab, mul_pow, ← C_pow, ← mul_assoc, ← C_mul] at hx
  have hc : (z : R) * a ^ 2 = (w : R) := by
    simpa only [coeff_C_mul_X_pow, if_true, eq_self] using
      congrArg (fun p : R[X] => p.coeff 2) hx
  have hz : IsUnit ((z : R) * (a * a)) := by rw [← sq, hc]; exact w.isUnit
  obtain ⟨s, hs⟩ := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hz)
  exact ⟨s, by rwa [hs], Units.ext (by simpa [hs] using hc)⟩

private theorem cover_iff [IsDomain R] (w z : Rˣ) :
    CoverIso w z ↔ ∃ s : Rˣ, z * s ^ 2 = w := by
  constructor
  · rintro ⟨e, _, _, h, _⟩
    obtain ⟨s, _, hs⟩ := eq_scale e.toAlgHom w z h
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨scale s, scale s⁻¹, scale_glues _ _ s (scale_X s) (scale_X s⁻¹),
      chart_comp _ _ _ _ (scale_X s) hs, chart_comp _ _ _ _ (scale_X s⁻¹) ?_⟩
    rw [← hs]
    simp [mul_comm]

private theorem deck_of_scale (w : Rˣ) (e f : R[X] ≃ₐ[R] R[X]) (s : Rˣ)
    (he : e X = C (s : R) * X) (hf : f X = C (↑s⁻¹ : R) * X) (hs : s ^ 2 = 1) :
    Deck w e f := by
  have hsi : (s⁻¹) ^ 2 = 1 := by simpa using congrArg Inv.inv hs
  exact ⟨scale_glues _ _ s he hf, chart_comp _ _ _ _ he (by simp [hs]),
    chart_comp _ _ _ _ hf (by simp [hsi])⟩

private theorem deck_iff [IsDomain R] (w : Rˣ) (e f : R[X] ≃ₐ[R] R[X]) :
    Deck w e f ↔ (e X = X ∧ f X = X) ∨ (e X = -X ∧ f X = -X) := by
  constructor
  · rintro ⟨⟨g, hg, hg'⟩, h, h'⟩
    obtain ⟨s, hs, hsq⟩ := eq_scale e.toAlgHom w w h
    obtain ⟨t, ht, _⟩ := eq_scale f.toAlgHom w⁻¹ w⁻¹ h'
    change e X = C (s : R) * X at hs
    change f X = C (t : R) * X at ht
    have h1 : g (LaurentPolynomial.T 1) = LaurentPolynomial.C (s : R) *
        LaurentPolynomial.T 1 := by
      have hh := RingHom.congr_fun hg X
      change g (toLaurent X) = toLaurent (e X) at hh
      simpa only [hs, map_mul, toL_C, toL_X] using hh
    have h2 : g (LaurentPolynomial.T (-1)) = LaurentPolynomial.C (t : R) *
        LaurentPolynomial.T (-1) := by
      have hh := RingHom.congr_fun hg' X
      change g (atInfinity X) = atInfinity (f X) at hh
      simpa only [ht, map_mul, inf_C, inf_X] using hh
    have hT : (LaurentPolynomial.T 1 : R[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]
      norm_num [LaurentPolynomial.T_zero]
    have hst : LaurentPolynomial.C ((s : R) * t) = 1 := calc
      _ = g (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by
        rw [map_mul g, h1, h2, mul_mul_mul_comm, hT, mul_one, map_mul]
      _ = 1 := by rw [hT, map_one]
    have hst' : s * t = 1 := by
      apply Units.ext
      have hh := congrArg (fun p : R[T;T⁻¹] => p.coeff 0) hst
      simpa only [LaurentPolynomial.C_apply, if_true, eq_self, Units.val_mul, Units.val_one,
        ← map_one LaurentPolynomial.C] using hh
    have hsq' : s ^ 2 = 1 := mul_left_cancel (by simpa using hsq : w * s ^ 2 = w * 1)
    have ht' : t = s := by
      apply mul_left_cancel (a := s)
      rw [hst', ← sq, hsq']
    have hv : (s : R) ^ 2 = 1 := by simpa using congrArg Units.val hsq'
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans (one_pow 2).symm)) with hv | hv
    · left
      simp [hs, ht, ht', hv]
    · right
      simp [hs, ht, ht', hv]
  · rintro (⟨he, hf⟩ | ⟨he, hf⟩)
    · apply deck_of_scale w e f 1 <;> simp [he, hf]
    · apply deck_of_scale w e f (-1) <;> simp [he, hf]

private def rootCoeff {k : Type*} [Field k] (p : PowerSeries k) (b : k) : ℕ → k
  | 0 => b
  | n + 1 =>
    (PowerSeries.coeff (n + 1) p -
      ∑ i : Fin n, rootCoeff p b (i.val + 1) *
        rootCoeff p b (n + 1 - (i.val + 1))) / (2 * b)
decreasing_by
  · exact Nat.succ_lt_succ i.isLt
  · omega

private theorem root_unit {k : Type*} [Field k] (hk : (2 : k) ≠ 0)
    (w : (PowerSeries k)ˣ) (b : kˣ)
    (hb : PowerSeries.constantCoeff (w : PowerSeries k) = (b : k) ^ 2) :
    ∃ s : (PowerSeries k)ˣ, s ^ 2 = w := by
  let p := (w : PowerSeries k)
  let a := rootCoeff p (b : k)
  let q := PowerSeries.mk a
  have ha0 : a 0 = (b : k) := by simp [a, rootCoeff]
  have hq0 : PowerSeries.constantCoeff q = (b : k) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, ha0]
  obtain ⟨s, hs⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (hq0 ▸ b.isUnit)
  refine ⟨s, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, hs, sq]
  change q * q = p
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i q * PowerSeries.coeff j q)]
  simp only [q, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simpa [PowerSeries.coeff_zero_eq_constantCoeff, ha0, sq, p] using hb.symm
  | succ n =>
    rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ n]
    simp only [Nat.sub_zero, Nat.sub_self, ha0]
    have hrec : a (n + 1) =
        (PowerSeries.coeff (n + 1) p -
          ∑ i : Fin n, a (i.val + 1) * a (n + 1 - (i.val + 1))) / (2 * (b : k)) :=
      rootCoeff.eq_2 p (b : k) n
    have hsum : (∑ i : Fin n, a (i.val + 1) * a (n + 1 - (i.val + 1))) =
        ∑ i ∈ Finset.range n, a (i + 1) * a (n + 1 - (i + 1)) := by
      rw [Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl (fun i hi => dif_pos (Finset.mem_range.mp hi))
    rw [hsum] at hrec
    have hh := (eq_div_iff (mul_ne_zero hk b.ne_zero)).mp hrec
    linear_combination hh

private theorem completion_commutes (k : Type) [Field k] (v : kˣ) (n : ℕ) :
    (mapRingHom (completionMap k)).comp
        (chart (Units.map (C (R := k)).toMonoidHom v) n).toRingHom =
      (chart (constUnit v) n).toRingHom.comp (mapRingHom (completionMap k)) := by
  apply Polynomial.ringHom_ext
  · intro p
    change mapRingHom (completionMap k)
      (chart (Units.map (C (R := k)).toMonoidHom v) n (C p)) =
        chart (constUnit v) n (mapRingHom (completionMap k) (C p))
    simp [alg_C]
  · change mapRingHom (completionMap k)
      (chart (Units.map (C (R := k)).toMonoidHom v) n X) =
        chart (constUnit v) n (mapRingHom (completionMap k) X)
    simp [chart_X, completionMap, constUnit]

private def constantUnits (k : Type) [Field k] : (PowerSeries k)ˣ →* kˣ :=
  Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom

private theorem constant_const {k : Type} [Field k] (v : kˣ) :
    constantUnits k (constUnit v) = v := by
  apply Units.ext
  simp [constantUnits, constUnit]

private theorem descent_iff {k : Type} [Field k] (hk : (2 : k) ≠ 0)
    (u : (PowerSeries k)ˣ) (v : kˣ) :
    CoverIso u (constUnit v) ↔ ∃ b : kˣ, v * b ^ 2 = constantUnits k u := by
  rw [cover_iff]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨constantUnits k s, by
      simpa only [map_mul, map_pow, constant_const] using congrArg (constantUnits k) hs⟩
  · rintro ⟨b, hb⟩
    have hw : constantUnits k ((constUnit v)⁻¹ * u) = b ^ 2 := by
      rw [map_mul, map_inv, constant_const, ← hb, ← mul_assoc, inv_mul_cancel, one_mul]
    obtain ⟨s, hs⟩ := root_unit hk ((constUnit v)⁻¹ * u) b
      (by simpa [constantUnits] using congrArg Units.val hw)
    exact ⟨s, by rw [hs, ← mul_assoc, mul_inv_cancel, one_mul]⟩

end

end OMA.S_mo_50747_sol

open Polynomial OMA.S_mo_50747 OMA.S_mo_50747_sol in
theorem OMA.solution : type_of% @OMA.S_mo_50747.main := by
  intro k _ hk u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ w
    exact ⟨chart_glues w, presents w, branch w, discr_span w⟩
  · exact completion_commutes k
  · intro R _ _ w z
    exact cover_iff w z
  · intro R _ _ _ w e f
    exact deck_iff w e f
  · intro R _ _ _ w
    have h : scale (-1 : Rˣ) X = -X := by simp [scale_X]
    exact ⟨scale (-1), scale (-1), (deck_iff w _ _).mpr (Or.inr ⟨h, h⟩), h, h⟩
  · exact descent_iff hk u
  · exact (descent_iff hk u _).mpr ⟨1, by simp [constantUnits]⟩
