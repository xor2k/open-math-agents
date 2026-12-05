import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1
open EuclideanGeometry
open scoped BigOperators

lemma erdos101_quadratic_interpolant (t y : Fin 4 → ℝ)
    (ht : Function.Injective t)
    (hz : (∑ i : Fin 4, (∏ j ∈ Finset.univ.erase i, (t i - t j))⁻¹ * y i) = 0) :
    ∃ P : Polynomial ℝ, P.natDegree < 3 ∧
      ∀ i, Polynomial.eval (t i) P = y i := by
  let s : Finset (Fin 4) := Finset.univ
  let P : Polynomial ℝ := Lagrange.interpolate s t y
  have hs : s.card = 4 := by simp [s]
  have hts : Set.InjOn t (s : Set (Fin 4)) := ht.injOn
  have he (i : Fin 4) : Polynomial.eval (t i) P = y i :=
    Lagrange.eval_interpolate_at_node y hts (by simp [s])
  have hd : P.degree < (s.card : WithBot ℕ) :=
    Lagrange.degree_interpolate_lt y hts
  have hc : P.coeff 3 = 0 := by
    have hb := Lagrange.coeff_eq_sum (s := s) (P := P) hts hd
    rw [hs] at hb
    change P.coeff 3 =
      ∑ i ∈ s, Polynomial.eval (t i) P / (∏ j ∈ s.erase i, (t i - t j)) at hb
    rw [hb]
    simpa only [he, s, div_eq_mul_inv, mul_comm] using hz
  refine ⟨P, ?_, he⟩
  by_cases hP : P = 0
  · simp [hP]
  · have hn : P.natDegree < 4 := by
      rw [Polynomial.degree_eq_natDegree hP, hs] at hd
      exact WithBot.coe_lt_coe.mp hd
    by_contra! h
    have hdeg : P.natDegree = 3 := by omega
    have hl : P.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hdeg, hc]
    exact hP (Polynomial.leadingCoeff_eq_zero.mp hl)

lemma erdos101_linear_coordinate_polynomial (x : ℝ² →ₗ[ℝ] ℝ) :
    ∃ B : MvPolynomial (Fin 2) ℝ, B.totalDegree ≤ 1 ∧
      ∀ p : ℝ², MvPolynomial.eval (fun i => p i) B = x p := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let B : MvPolynomial (Fin 2) ℝ :=
    ∑ i : Fin 2, MvPolynomial.C (x (b i)) * MvPolynomial.X i
  refine ⟨B, ?_, ?_⟩
  · dsimp only [B]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
      using (MvPolynomial.totalDegree_mul
        (MvPolynomial.C (σ := Fin 2) (x (b i))) (MvPolynomial.X i))
  · intro p
    have hb : (∑ i : Fin 2, p i • b i) = p := by
      simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr p
    calc
      MvPolynomial.eval (fun i => p i) B = ∑ i : Fin 2, p i * x (b i) := by
        simp only [B, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      _ = x (∑ i : Fin 2, p i • b i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = x p := congrArg (fun z : ℝ² => x z) hb

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1.H2 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R20_H2_R3_H1_R1.H2
  intro T x hx f hf L hL
  let S : Set ℝ² := (L : Set ℝ²) ∩ (T : Set ℝ²)
  have hcard : S.ncard = 4 := by
    have h := hL
    unfold EuclideanGeometry.linesWithPointsFor at h
    exact h.2
  have hS : S.Finite := T.finite_toSet.subset (by
    intro p hp
    exact hp.2)
  letI : Fintype S := hS.fintype
  let e : Fin 4 ≃ S :=
    (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard S).trans hcard)).symm
  let v : Fin 4 → T := fun i => ⟨(e i).val, (e i).property.2⟩
  have hv : Function.Injective v := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun p : T => p.val) hij
  have hvL (i : Fin 4) : (v i).val ∈ L := (e i).property.1
  let t : Fin 4 → ℝ := fun i => x (v i).val
  let y : Fin 4 → ℝ := fun i => f (v i)
  have ht : Function.Injective t := by
    intro i j hij
    apply hv
    apply Subtype.ext
    exact hx (v i).property (v j).property hij
  let w : Fin 4 → ℝ := fun i =>
    (∏ j ∈ Finset.univ.erase i, (t i - t j))⁻¹
  have hz := hf v hv ⟨L, hL, hvL⟩
  change (∑ p : T, (∑ i : Fin 4, if (v i).val = p.val then w i else 0) * f p) = 0 at hz
  have hsum :
      (∑ p : T, (∑ i : Fin 4, if (v i).val = p.val then w i else 0) * f p) =
        ∑ i : Fin 4, w i * y i := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    let g : T → ℝ := fun p => (if (v i).val = p.val then w i else 0) * f p
    have hg : (∑ p : T, g p) = g (v i) := by
      apply Finset.sum_eq_single_of_mem (v i) (Finset.mem_univ _)
      intro p _ hp
      have hn : (v i).val ≠ p.val := fun h => hp (Subtype.ext h.symm)
      simp only [g, if_neg hn, zero_mul]
    simpa [g, y] using hg
  obtain ⟨P, hP, he⟩ := erdos101_quadratic_interpolant t y ht (hsum.symm.trans hz)
  obtain ⟨B, hB, hBx⟩ := erdos101_linear_coordinate_polynomial x
  let Q : MvPolynomial (Fin 2) ℝ :=
    ∑ j ∈ Finset.range 3, MvPolynomial.C (P.coeff j) * B ^ j
  refine ⟨Q, ?_, ?_⟩
  · dsimp only [Q]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    have hj' : j ≤ 2 := by
      have hjlt := Finset.mem_range.mp hj
      omega
    have hpow : (B ^ j).totalDegree ≤ j := by
      refine (MvPolynomial.totalDegree_pow B j).trans ?_
      simpa only [mul_one] using Nat.mul_le_mul_left j hB
    calc
      _ ≤ (MvPolynomial.C (σ := Fin 2) (P.coeff j)).totalDegree + (B ^ j).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = (B ^ j).totalDegree := by simp only [MvPolynomial.totalDegree_C, zero_add]
      _ ≤ 2 := hpow.trans hj'
  · have hEvalQ (p : ℝ²) :
        MvPolynomial.eval (fun i => p i) Q = Polynomial.eval (x p) P := by
      simpa only [Q, map_sum, map_mul, map_pow, MvPolynomial.eval_C, hBx]
        using (Polynomial.eval_eq_sum_range' hP (x p)).symm
    intro p hp
    obtain ⟨i, hi⟩ := e.surjective (⟨p.val, ⟨hp, p.property⟩⟩ : S)
    have hvp : v i = p := by
      apply Subtype.ext
      exact congrArg (fun z : S => z.val) hi
    rw [hEvalQ, ← hvp]
    exact (he i).symm
