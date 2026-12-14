import OMAStatements.S_mo_448123

open Finset MeasureTheory ProbabilityTheory OMA.S_mo_448123
open scoped BigOperators NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_448123.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m A x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e f i
      refine ⟨?_, by simp [localMixed]; ring⟩
      have h0 : HasDerivAt (fun t : ℝ => x i + t * localField A x f i) (localField A x f i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (localField A x f i)).const_add (x i)
      have h1 : HasDerivAt (fun t : ℝ => A i e * Real.sqrt (x i + t * localField A x f i))
          (A i e * (localField A x f i / (2 * Real.sqrt (x i)))) 0 := by
        simpa using (h0.sqrt (by simp [(hx i).ne'])).const_mul (A i e)
      refine h1.congr_deriv ?_
      have hsq : Real.sqrt (x i) ≠ 0 := (Real.sqrt_pos.mpr (hx i)).ne'
      simp [localField, localMixed]
      field_simp [hsq]
    · intro dt z i
      simp only [localMilstein, localMixed, driverStep, driverCov, sq]
      simp_rw [mul_sub, mul_ite, mul_zero, sum_sub_distrib, Finset.sum_ite_eq, mem_univ, if_true]
      have h1 : (∑ e, ∑ f, (A i e * A i f / 2) * (z e * z f)) = ((∑ e, A i e * z e) * (∑ e, A i e * z e)) / 2 := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
        ring
      have h2 : (∑ e, (A i e * A i e / 2) * dt) = (dt * ∑ e, A i e * A i e) / 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      rw [h1, h2]
      ring
    · intro i
      simp [localMixed, driverCov, ← Finset.sum_div]
      ring
    · intro i j
      have hcov : driverCov A i j = driverCov A j i := by
        simp [driverCov, mul_comm]
      rw [hcov]
      constructor <;> intro h <;> linarith
  · intro x r s hx
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    linarith [sq (Real.sqrt x + r / 2)]
  · intro Ω _ μ n m A x Z dt hZ1 hZ2 hZ0 hZcov
    refine ⟨?_, ?_⟩
    · intro i
      simp only [driverStep, Finset.mul_sum]
      rw [integral_finset_sum _ (fun e _ => ((hZ1 e).const_mul _).const_mul _)]
      simp [integral_const_mul, hZ0]
    · intro i j
      have hfun : (fun ω => (Real.sqrt (x i) * driverStep A (fun e => Z e ω) i) *
          (Real.sqrt (x j) * driverStep A (fun e => Z e ω) j)) =
          (fun ω => ∑ e, ∑ f, (Real.sqrt (x i) * A i e * (Real.sqrt (x j) * A j f)) * (Z e ω * Z f ω)) := by
        ext ω
        simp only [driverStep, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
        ring
      rw [hfun, integral_finset_sum _ (fun e _ => integrable_finset_sum _ fun f _ => (hZ2 e f).const_mul _)]
      simp_rw [integral_finset_sum _ (fun f _ => (hZ2 _ f).const_mul _), integral_const_mul, hZcov]
      simp [driverCov, Finset.mul_sum]
  · intro n m tail head w x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e f i hpos
      let V := faceVariance tail head w x e
      let dV := w e * (faceField tail head w x f (tail e) + faceField tail head w x f (head e))
      have hfun : (fun t : ℝ => faceField tail head w (fun j => x j + t * faceField tail head w x f j) e i) =
          (fun t : ℝ => incidence tail head i e * Real.sqrt (V + t * dV)) := by
        ext t
        simp only [faceField, faceVariance, V, dV]
        ring_nf
      rw [hfun]
      have h0 : HasDerivAt (fun t : ℝ => V + t * dV) dV 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dV).const_add V
      have h1 : HasDerivAt (fun t : ℝ => incidence tail head i e * Real.sqrt (V + t * dV))
          (incidence tail head i e * (dV / (2 * Real.sqrt V))) 0 := by
        simpa using (h0.sqrt (by simpa [V] using hpos.ne')).const_mul (incidence tail head i e)
      refine h1.congr_deriv ?_
      simp [faceMixed, V, dV]
      ring
    · intro i
      have h0 : ∀ e, faceMixed tail head w x e e i = 0 := by
        intro e
        simp [faceMixed, faceField, incidence]
        ring
      simp [h0]
    · intro z
      simp only [faceStep, faceField]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hinc : (∑ i : Fin n, incidence tail head i e) = 0 := by
        simp [incidence, Finset.sum_sub_distrib]
      calc ∑ i : Fin n, incidence tail head i e * Real.sqrt (faceVariance tail head w x e) * z e
          = (∑ i : Fin n, incidence tail head i e) * (Real.sqrt (faceVariance tail head w x e) * z e) := by
            simp_rw [mul_assoc, ← Finset.sum_mul]
        _ = 0 := by rw [hinc, zero_mul]
    · intro J
      simp only [faceSecondOrder, faceMixed]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hinc : (∑ i : Fin n, incidence tail head i e) = 0 := by
        simp [incidence, Finset.sum_sub_distrib]
      calc ∑ i : Fin n, incidence tail head i e * (w e / (2 * Real.sqrt (faceVariance tail head w x e))) *
              (faceField tail head w x f (tail e) + faceField tail head w x f (head e)) * J f e
          = (∑ i : Fin n, incidence tail head i e) * ((w e / (2 * Real.sqrt (faceVariance tail head w x e))) *
              (faceField tail head w x f (tail e) + faceField tail head w x f (head e)) * J f e) := by
            simp_rw [mul_assoc, ← Finset.sum_mul]
        _ = 0 := by rw [hinc, zero_mul]
  · intro Ω _ μ n m tail head w x Z dt hv hZ1 hZ2 hZ0 hZcov
    refine ⟨?_, ?_⟩
    · intro i
      simp only [faceStep]
      rw [integral_finset_sum _ (fun e _ => (hZ1 e).const_mul _)]
      simp [integral_const_mul, hZ0]
    · intro i j
      have hfun : (fun ω => faceStep tail head w x (fun e => Z e ω) i *
          faceStep tail head w x (fun e => Z e ω) j) =
          (fun ω => ∑ e, ∑ f, (faceField tail head w x e i * faceField tail head w x f j) * (Z e ω * Z f ω)) := by
        ext ω
        simp only [faceStep, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
        ring
      rw [hfun, integral_finset_sum _ (fun e _ => integrable_finset_sum _ fun f _ => (hZ2 e f).const_mul _)]
      simp_rw [integral_finset_sum _ (fun f _ => (hZ2 _ f).const_mul _), integral_const_mul, hZcov]
      simp only [faceCov, faceField, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hsq : Real.sqrt (faceVariance tail head w x e) * Real.sqrt (faceVariance tail head w x e) =
          faceVariance tail head w x e := Real.mul_self_sqrt (hv e)
      calc incidence tail head i e * Real.sqrt (faceVariance tail head w x e) *
              (incidence tail head j e * Real.sqrt (faceVariance tail head w x e)) * dt
          = dt * (incidence tail head i e * incidence tail head j e *
              (Real.sqrt (faceVariance tail head w x e) * Real.sqrt (faceVariance tail head w x e))) := by ring
        _ = dt * (incidence tail head i e * incidence tail head j e * faceVariance tail head w x e) := by
            rw [hsq]
  · simp [faceMixed, faceField, faceVariance, incidence]
    norm_num
  · intro u v drift hu hv dt hdt
    have huv : 0 < u + v := add_pos hu hv
    have hsq : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr huv
    have hset : {z : ℝ | u + drift + faceStep (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) (fun _ => 1)
        (![u, v] : State 2) (fun _ => z) 0 < 0} = Set.Ioi ((u + drift) / Real.sqrt (u + v)) := by
      ext z
      simp only [faceStep, faceField, faceVariance, incidence, Fin.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_setOf_eq, Set.mem_Ioi]
      norm_num
      rw [div_lt_iff₀ hsq]
      linarith
    rw [hset, gaussianReal_apply 0 hdt, setLIntegral_pos_iff (measurable_gaussianPDF 0 dt)]
    have hsupp : Function.support (gaussianPDF 0 dt) = Set.univ := by
      ext x
      simp [(gaussianPDF_pos 0 hdt x).ne']
    rw [hsupp, Set.univ_inter, Real.volume_Ioi]
    exact lt_top_iff_ne_top.mpr (by simp)
