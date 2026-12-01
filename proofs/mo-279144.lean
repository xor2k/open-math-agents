import OMAStatements.S_mo_279144

/-!
The spin factor over a real Hahn field embeds in its Clifford algebra. Clifford reversion
extends conjugate-linearly to the complexification, where a normalized product of three
vectors has Hermitian square `-1`.
-/

open scoped BigOperators TensorProduct

namespace OMA
namespace HermitianSquares

noncomputable section

private abbrev Exponents := ℤ ×ₗ ℤ
private abbrev K := HahnSeries Exponents ℝ

private def exponent (i : Fin 4) : Exponents :=
  toLex ((![0, 1, 0, 1] : Fin 4 → ℤ) i, (![0, 0, 1, 1] : Fin 4 → ℤ) i)

private def sign (i : Fin 4) : ℝ := if i = 3 then -1 else 1

private def weight (i : Fin 4) : K := HahnSeries.single (exponent i) (sign i)

private theorem sign_ne_zero (i : Fin 4) : sign i ≠ 0 := by
  unfold sign
  split <;> norm_num

private theorem sign_mul_self (i : Fin 4) : sign i * sign i = 1 := by
  unfold sign
  split <;> norm_num

private theorem weight_ne_zero (i : Fin 4) : weight i ≠ 0 :=
  HahnSeries.single_ne_zero (sign_ne_zero i)

private theorem weight_zero : weight 0 = 1 := by
  exact HahnSeries.single_zero_one

private theorem weight_three : weight 3 = -(weight 1 * weight 2) := by
  rw [weight, weight, weight, HahnSeries.single_mul_single, ← HahnSeries.single_neg]
  congr 1
  have h₁ : (1 : Fin 4) ≠ 3 := by decide
  have h₂ : (2 : Fin 4) ≠ 3 := by decide
  simp [sign, h₁, h₂]

/-- Equal lowest exponents of weighted squares force the weights to have the same parity class. -/
private theorem same_weight_of_order_eq (j k : Fin 4) (a b : Exponents)
    (h : exponent j + (a + a) = exponent k + (b + b)) : j = k := by
  have h₁ := congrArg (fun x : Exponents => (ofLex x).1) h
  have h₂ := congrArg (fun x : Exponents => (ofLex x).2) h
  change (![0, 1, 0, 1] : Fin 4 → ℤ) j + ((ofLex a).1 + (ofLex a).1) =
    (![0, 1, 0, 1] : Fin 4 → ℤ) k + ((ofLex b).1 + (ofLex b).1) at h₁
  change (![0, 0, 1, 1] : Fin 4 → ℤ) j + ((ofLex a).2 + (ofLex a).2) =
    (![0, 0, 1, 1] : Fin 4 → ℤ) k + ((ofLex b).2 + (ofLex b).2) at h₂
  fin_cases j <;> fin_cases k <;> simp at h₁ h₂ ⊢ <;> omega

/-- At the least order, all contributing coefficients have the sign of the same weight.
Adapted from `sum_ne_zero_and_ord_of_inj_ord` in
KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H1.lean. -/
private theorem weighted_squares_zero {ι : Type*} [Fintype ι] (v : ι → Fin 4 → K)
    (h : ∑ i, ∑ j, weight j * (v i j * v i j) = 0) : ∀ i j, v i j = 0 := by
  classical
  intro i j
  by_contra hv
  let t (p : ι × Fin 4) : K := weight p.2 * (v p.1 p.2 * v p.1 p.2)
  have ht (p : ι × Fin 4) : t p ≠ 0 ↔ v p.1 p.2 ≠ 0 := by
    simp [t, mul_eq_zero, weight_ne_zero]
  let s := Finset.univ.filter fun p => t p ≠ 0
  have hmem (p : ι × Fin 4) : p ∈ s ↔ t p ≠ 0 := by simp [s]
  obtain ⟨p, hp, hmin⟩ :=
    s.exists_min_image (fun q => (t q).order) ⟨(i, j), (hmem _).mpr ((ht _).mpr hv)⟩
  let m := (t p).order
  have horder (q : ι × Fin 4) (hq : t q ≠ 0) :
      (t q).order = exponent q.2 + ((v q.1 q.2).order + (v q.1 q.2).order) := by
    have hvq := (ht q).mp hq
    change (weight q.2 * (v q.1 q.2 * v q.1 q.2)).order = _
    rw [HahnSeries.order_mul (weight_ne_zero _) (mul_ne_zero hvq hvq),
      HahnSeries.order_mul hvq hvq, weight, HahnSeries.order_single (sign_ne_zero _)]
  have hleading (q : ι × Fin 4) :
      sign q.2 * (t q).leadingCoeff = (v q.1 q.2).leadingCoeff * (v q.1 q.2).leadingCoeff := by
    simp only [t, HahnSeries.leadingCoeff_mul, weight, HahnSeries.leadingCoeff_of_single,
      ← mul_assoc, sign_mul_self, one_mul]
  let c (q : ι × Fin 4) := sign p.2 * (t q).coeff m
  have hc (q : ι × Fin 4) : 0 ≤ c q := by
    by_cases hq : t q = 0
    · simp [c, hq]
    obtain hlt | he := lt_or_eq_of_le (hmin q ((hmem q).mpr hq))
    · change 0 ≤ sign p.2 * (t q).coeff (t p).order
      rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, mul_zero]
    · have hpar := same_weight_of_order_eq p.2 q.2 _ _
        ((horder p ((hmem p).mp hp)).symm.trans (he.trans (horder q hq)))
      change 0 ≤ sign p.2 * (t q).coeff (t p).order
      rw [he, ← HahnSeries.leadingCoeff_eq, hpar, hleading]
      exact mul_self_nonneg _
  have hcp : 0 < c p := by
    change 0 < sign p.2 * (t p).coeff (t p).order
    rw [← HahnSeries.leadingCoeff_eq, hleading]
    exact mul_self_pos.mpr (HahnSeries.leadingCoeff_ne_zero.mpr ((ht p).mp ((hmem p).mp hp)))
  have hsum : (∑ q, t q) = 0 := by
    simpa only [Fintype.sum_prod_type, t] using h
  have hc_sum : (∑ q, c q) = 0 := by
    simp only [c, ← Finset.mul_sum, ← HahnSeries.coeff_sum, hsum, HahnSeries.coeff_zero, mul_zero]
  have hpos : 0 < ∑ q, c q := by
    exact Finset.sum_pos' (fun q _ => hc q) ⟨p, Finset.mem_univ p, hcp⟩
  exact hpos.ne' hc_sum

private abbrev V := Fin 3 → K

private def Q : QuadraticForm K V :=
  QuadraticMap.weightedSumSquares K (fun i : Fin 3 => weight i.succ)

private abbrev C := CliffordAlgebra Q

private local instance : IsScalarTower ℝ K K where
  smul_assoc r a b := by
    change (r • a) * b = r • (a * b)
    simp only [← HahnSeries.single_zero_mul_eq_smul, mul_assoc]

private local instance : Invertible (2 : K) := by
  let i := Invertible.map (algebraMap ℝ K) 2
  exact i.copy 2 (map_ofNat (algebraMap ℝ K) 2).symm

private local instance cliffordStar : StarRing C where
  star := CliffordAlgebra.reverse
  star_involutive := CliffordAlgebra.reverse_reverse
  star_mul := CliffordAlgebra.reverse.map_mul
  star_add := map_add CliffordAlgebra.reverse

private local instance cliffordRealStar : StarModule ℝ C where
  star_smul r x := by
    change CliffordAlgebra.reverse (r • x) = star r • CliffordAlgebra.reverse x
    rw [star_trivial, ← IsScalarTower.algebraMap_smul K r x, map_smul]
    exact IsScalarTower.algebraMap_smul K r (CliffordAlgebra.reverse x)

private abbrev A := ℂ ⊗[ℝ] C

private def right : C →ₐ[ℝ] A := Algebra.TensorProduct.includeRight

private theorem right_injective : Function.Injective right :=
  Algebra.TensorProduct.includeRight_injective (RingHom.injective (algebraMap ℝ ℂ))

private local instance : Nontrivial A := right_injective.nontrivial

private local instance complexStar : StarModule ℂ A where
  star_smul r x := by
    induction x using TensorProduct.induction_on with
    | zero =>
      change star (r • (0 : A)) = star r • star (0 : A)
      simp
    | tmul a b =>
      change star ((r * a) ⊗ₜ[ℝ] b) = (star r * star a) ⊗ₜ[ℝ] star b
      simp [TensorProduct.star_tmul, star_mul, mul_comm]
    | add x y hx hy =>
      change star (r • (x + y)) = star r • star (x + y)
      rw [smul_add, star_add, star_add, smul_add, hx, hy]

private theorem star_right (x : C) : star (right x) = right (star x) := by
  change star ((1 : ℂ) ⊗ₜ[ℝ] x) = (1 : ℂ) ⊗ₜ[ℝ] star x
  rw [TensorProduct.star_tmul, star_one]

private abbrev scalar : K →+* C := algebraMap K C

private def spin : K × V →ₗ[K] C :=
  (Algebra.linearMap K C).coprod (CliffordAlgebra.ι Q)

private theorem spin_apply (a : K) (v : V) :
    spin (a, v) = scalar a + CliffordAlgebra.ι Q v := rfl

private theorem spin_selfAdjoint (z : K × V) : star (spin z) = spin z := by
  obtain ⟨a, v⟩ := z
  rw [spin_apply]
  change CliffordAlgebra.reverse (scalar a + CliffordAlgebra.ι Q v) = _
  rw [map_add, CliffordAlgebra.reverse.commutes, CliffordAlgebra.reverse_ι]

private theorem spin_square (a : K) (v : V) :
    spin (a, v) * spin (a, v) = spin (a * a + Q v, (a + a) • v) := by
  simp only [spin_apply, map_add, add_mul, mul_add, map_mul scalar,
    CliffordAlgebra.ι_sq_scalar]
  rw [map_smul (CliffordAlgebra.ι Q), Algebra.smul_def (a + a) (CliffordAlgebra.ι Q v),
    map_add, add_mul, Algebra.commutes a (CliffordAlgebra.ι Q v)]
  abel

private def J : Submodule ℝ A :=
  LinearMap.range (right.toLinearMap.comp (spin.restrictScalars ℝ))

private theorem spin_mem (z : K × V) : right (spin z) ∈ J :=
  ⟨z, rfl⟩

private theorem J_one : (1 : A) ∈ J := by
  simpa [spin_apply] using spin_mem (1, 0)

private theorem J_selfAdjoint (x : A) (hx : x ∈ J) : star x = x := by
  obtain ⟨z, rfl⟩ := hx
  change star (right (spin z)) = right (spin z)
  rw [star_right, spin_selfAdjoint]

private theorem J_sq_closed (x : A) (hx : x ∈ J) : x * x ∈ J := by
  obtain ⟨⟨a, v⟩, rfl⟩ := hx
  change right (spin (a, v)) * right (spin (a, v)) ∈ J
  rw [← map_mul, spin_square]
  exact spin_mem _

private theorem J_jordanClosed (x : A) (hx : x ∈ J) (y : A) (hy : y ∈ J) :
    (1 / 2 : ℝ) • (x * y + y * x) ∈ J := by
  have h := J.sub_mem (J.sub_mem (J_sq_closed (x + y) (J.add_mem hx hy))
    (J_sq_closed x hx)) (J_sq_closed y hy)
  have he : (x + y) * (x + y) - x * x - y * y = x * y + y * x := by
    noncomm_ring
  exact J.smul_mem _ (he ▸ h)

/-- The grading involution separates scalars from vectors. -/
private theorem scalar_eq_zero_of_add_vector (a : K) (v : V)
    (h : scalar a + CliffordAlgebra.ι Q v = 0) : a = 0 := by
  have h' := congrArg (CliffordAlgebra.involute (Q := Q)) h
  rw [map_add, AlgHom.commutes, CliffordAlgebra.involute_ι, map_zero] at h'
  have hadd : scalar (a + a) = 0 := calc
    scalar (a + a) = (scalar a + CliffordAlgebra.ι Q v) +
        (scalar a + -(CliffordAlgebra.ι Q v)) := by rw [map_add]; abel
    _ = 0 := by rw [h, h', add_zero]
  have haa : a + a = 0 := (RingHom.injective scalar) (hadd.trans (map_zero scalar).symm)
  exact (mul_eq_zero.mp (by simpa only [two_mul] using haa : (2 : K) * a = 0)).resolve_left
    (isUnit_of_invertible (2 : K)).ne_zero

private theorem J_formallyReal (n : ℕ) (x : Fin n → J)
    (h : (∑ i, (x i : A) * (x i : A)) = 0) : ∀ i, (x i : A) = 0 := by
  classical
  have hex (i : Fin n) : ∃ z : K × V, right (spin z) = (x i : A) := (x i).property
  choose z hz using hex
  have hC : (∑ i, spin (z i) * spin (z i)) = 0 := by
    apply right_injective
    simpa only [map_sum, map_mul, hz, map_zero] using h
  have hsquare (i : Fin n) : spin (z i) * spin (z i) =
      spin ((z i).1 * (z i).1 + Q (z i).2, ((z i).1 + (z i).1) • (z i).2) :=
    spin_square _ _
  simp_rw [hsquare, spin_apply, Finset.sum_add_distrib, ← map_sum scalar,
    ← map_sum (CliffordAlgebra.ι Q)] at hC
  have hscalar := scalar_eq_zero_of_add_vector _ _ hC
  let v (i : Fin n) : Fin 4 → K := Fin.cons (z i).1 (z i).2
  have hw : (∑ i, ∑ j, weight j * (v i j * v i j)) = 0 := by
    simpa only [Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ, weight_zero, one_mul,
      Q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul] using hscalar
  have hzero := weighted_squares_zero v hw
  intro i
  have ha : (z i).1 = 0 := hzero i 0
  have hv : (z i).2 = 0 := funext fun j => hzero i j.succ
  rw [← hz i, show z i = 0 from Prod.ext ha hv, map_zero, map_zero]

private theorem J_generates : Algebra.adjoin ℂ (J : Set A) = ⊤ := by
  have hR : Algebra.adjoin ℝ (Set.range scalar ∪ Set.range (CliffordAlgebra.ι Q)) = ⊤ := by
    apply top_unique
    intro c hc
    clear hc
    induction c using CliffordAlgebra.induction with
    | algebraMap a => exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
    | ι v => exact Algebra.subset_adjoin (Or.inr ⟨v, rfl⟩)
    | mul a b ha hb => exact mul_mem ha hb
    | add a b ha hb => exact add_mem ha hb
  apply top_unique
  rw [← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := ℂ) _ hR]
  apply Algebra.adjoin_mono
  rintro _ ⟨_, ⟨a, rfl⟩ | ⟨v, rfl⟩, rfl⟩
  · change right (scalar a) ∈ J
    simpa [spin_apply] using spin_mem (a, 0)
  · change right (CliffordAlgebra.ι Q v) ∈ J
    simpa [spin_apply] using spin_mem (0, v)

private def envelope : S_mo_279144.Envelope where
  A := A
  J := J
  one_mem := J_one
  selfAdjoint := J_selfAdjoint
  jordanClosed := J_jordanClosed
  formallyReal := J_formallyReal
  generates := J_generates

private theorem hermitian_mul (a b : C) (r s : K)
    (ha : star a * a = scalar r) (hb : star b * b = scalar s) :
    star (a * b) * (a * b) = scalar (r * s) := by
  calc
    star (a * b) * (a * b) = star b * (star a * a) * b := by rw [star_mul]; simp [mul_assoc]
    _ = scalar r * (star b * b) := by
      rw [ha, ← Algebra.commutes r (star b), mul_assoc]
    _ = scalar (r * s) := by rw [hb, map_mul]

private theorem exists_square : ∃ x : A, star x * x = -1 := by
  classical
  let g (i : Fin 3) (r : K) : C := CliffordAlgebra.ι Q (r • Pi.single i 1)
  have hg (i : Fin 3) (r : K) : star (g i r) * g i r = scalar (weight i.succ * (r * r)) := by
    change CliffordAlgebra.reverse (g i r) * g i r = _
    simp only [g, CliffordAlgebra.reverse_ι, CliffordAlgebra.ι_sq_scalar]
    congr 1
    simp [Q, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, ite_mul]
  let d := weight 1 * weight 2
  have hd : d ≠ 0 := mul_ne_zero (weight_ne_zero _) (weight_ne_zero _)
  have h₁ : star (g 0 1) * g 0 1 = scalar (weight 1) := by simpa using hg 0 1
  have h₂ : star (g 1 1) * g 1 1 = scalar (weight 2) := by simpa using hg 1 1
  have h₁₂ := hermitian_mul _ _ _ _ h₁ h₂
  have h₃ : star (g 2 d⁻¹) * g 2 d⁻¹ = scalar (weight 3 * (d⁻¹ * d⁻¹)) := hg 2 d⁻¹
  have hprod := hermitian_mul _ _ _ _ h₁₂ h₃
  have hs : d * (weight 3 * (d⁻¹ * d⁻¹)) = -1 := by
    rw [weight_three]
    change d * (-d * (d⁻¹ * d⁻¹)) = -1
    field_simp [hd]
  refine ⟨right ((g 0 1 * g 1 1) * g 2 d⁻¹), ?_⟩
  rw [star_right, ← map_mul, hprod]
  change right (scalar (d * (weight 3 * (d⁻¹ * d⁻¹)))) = -1
  rw [hs, map_neg, map_one, map_neg, map_one]

private theorem constructed : type_of% @OMA.S_mo_279144.main := by
  obtain ⟨x, hx⟩ := exists_square
  refine ⟨envelope, 1, fun _ => x, ?_⟩
  change (∑ _ : Fin 1, star x * x) = (-1 : A)
  simpa only [Fin.sum_univ_one] using hx

end
end HermitianSquares
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_279144.main :=
  OMA.HermitianSquares.constructed
