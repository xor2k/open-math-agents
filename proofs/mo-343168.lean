import OMAStatements.S_mo_343168

/-!
# Intersection of finite-index normal subgroups of O₆(ℤ, J) with the Bruhat cell BwB

For any finite-index normal subgroup `G` of `O₆(ℤ, J)`, let `r = [O₆(ℤ, J) : G] > 0`.
Then `x^r ∈ G` for every `x ∈ O₆(ℤ, J)`. Taking the three simple negative root unipotents
`U₁ = I + N₁`, `U₂ = I + N₂`, `U₃ = I + N₃` (with `Nᵢ² = 0`), their product
`U₁ U₂ U₃` admits an explicit integral Borel-cell factorization `B₀ W C₀`.
Conjugating by the diagonal torus element `D(r) = diag(r⁻², r⁻¹, 1, 1, r, r²)` scales
each `Nᵢ` by `r`, yielding `u₁^r u₂^r u₃^r = D(r) B₀ W C₀ D(r)⁻¹ ∈ G ∩ B W B`.
-/

namespace OMA.S_mo_343168_proof

open OMA.S_mo_343168

lemma exists_pow_mem (G : Subgroup integralGroup) [G.Normal] [G.FiniteIndex] :
    ∃ r : ℕ, 0 < r ∧ ∀ x : integralGroup, x ^ r ∈ G := by
  have : Finite (integralGroup ⧸ G) := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype (integralGroup ⧸ G) := Fintype.ofFinite (integralGroup ⧸ G)
  refine ⟨Fintype.card (integralGroup ⧸ G), Fintype.card_pos, fun x => ?_⟩
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' G (x ^ Fintype.card (integralGroup ⧸ G)) = 1
  rw [map_pow]
  exact pow_card_eq_one

def N1 : M6 ℤ := fun i j =>
  if i = 3 ∧ j = 1 then 1 else if i = 4 ∧ j = 2 then -1 else 0

def N2 : M6 ℤ := fun i j =>
  if i = 1 ∧ j = 0 then 1 else if i = 5 ∧ j = 4 then -1 else 0

def N3 : M6 ℤ := fun i j =>
  if i = 2 ∧ j = 1 then 1 else if i = 4 ∧ j = 3 then -1 else 0

def U1 : M6 ℤ := 1 + N1
def U2 : M6 ℤ := 1 + N2
def U3 : M6 ℤ := 1 + N3

def U1_inv : M6 ℤ := 1 - N1
def U2_inv : M6 ℤ := 1 - N2
def U3_inv : M6 ℤ := 1 - N3

lemma hN1_sq : N1 * N1 = 0 := by decide
lemma hN2_sq : N2 * N2 = 0 := by decide
lemma hN3_sq : N3 * N3 = 0 := by decide

lemma hU1_mul : U1 * U1_inv = 1 := by decide
lemma hU1_mul' : U1_inv * U1 = 1 := by decide
lemma hU2_mul : U2 * U2_inv = 1 := by decide
lemma hU2_mul' : U2_inv * U2 = 1 := by decide
lemma hU3_mul : U3 * U3_inv = 1 := by decide
lemma hU3_mul' : U3_inv * U3 = 1 := by decide

lemma hU1_orth : U1.transpose * J ℤ * U1 = J ℤ := by decide
lemma hU2_orth : U2.transpose * J ℤ * U2 = J ℤ := by decide
lemma hU3_orth : U3.transpose * J ℤ * U3 = J ℤ := by decide

def u1 : integralGroup := ⟨⟨U1, U1_inv, hU1_mul, hU1_mul'⟩, hU1_orth⟩
def u2 : integralGroup := ⟨⟨U2, U2_inv, hU2_mul, hU2_mul'⟩, hU2_orth⟩
def u3 : integralGroup := ⟨⟨U3, U3_inv, hU3_mul, hU3_mul'⟩, hU3_orth⟩

lemma one_add_nilp_pow {N : M6 ℤ} (hN : N * N = 0) (r : ℕ) :
    (1 + N) ^ r = 1 + (r : ℤ) • N := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, hN, smul_zero, add_zero]
    push_cast
    rw [add_smul, one_smul, add_assoc]

def B0 : M6 ℤ := !![
  1,  0, 0, 1, -1,  0;
  0, -1, 0, 1,  0, -1;
  0,  0, 1, 0,  1, -1;
  0,  0, 0, 1,  0,  0;
  0,  0, 0, 0, -1,  0;
  0,  0, 0, 0,  0,  1]

def B0_inv : M6 ℤ := !![
  1,  0, 0, -1, -1,  0;
  0, -1, 0,  1,  0, -1;
  0,  0, 1,  0,  1,  1;
  0,  0, 0,  1,  0,  0;
  0,  0, 0,  0, -1,  0;
  0,  0, 0,  0,  0,  1]

def C0 : M6 ℤ := !![
  1, 1, 0, 1,  0,  0;
  0, 1, 1, 1, -1,  0;
  0, 0, 1, 0, -1,  0;
  0, 0, 0, 1, -1,  1;
  0, 0, 0, 0,  1, -1;
  0, 0, 0, 0,  0,  1]

def C0_inv : M6 ℤ := !![
  1, -1,  1,  0,  0, 0;
  0,  1, -1, -1, -1, 0;
  0,  0,  1,  0,  1, 1;
  0,  0,  0,  1,  1, 0;
  0,  0,  0,  0,  1, 1;
  0,  0,  0,  0,  0, 1]

def W_int : M6 ℤ := fun i j =>
  if j = (![2, 4, 5, 0, 1, 3] : Fin 6 → Fin 6) i then 1 else 0

lemma hB0_mul : B0 * B0_inv = 1 := by decide
lemma hB0_mul' : B0_inv * B0 = 1 := by decide
lemma hB0_orth : B0.transpose * J ℤ * B0 = J ℤ := by decide
lemma hB0_upper : ∀ i j : Fin 6, j < i → B0 i j = 0 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [B0]

lemma hC0_mul : C0 * C0_inv = 1 := by decide
lemma hC0_mul' : C0_inv * C0 = 1 := by decide
lemma hC0_orth : C0.transpose * J ℤ * C0 = J ℤ := by decide
lemma hC0_upper : ∀ i j : Fin 6, j < i → C0 i j = 0 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [C0]

lemma hFactor_int : U1 * U2 * U3 = B0 * W_int * C0 := by decide

noncomputable def castM : M6 ℤ →+* M6 ℂ := RingHom.mapMatrix (Int.castRingHom ℂ)

lemma castM_eq (A : M6 ℤ) : castM A = A.map (fun z : ℤ => (z : ℂ)) := rfl

lemma castM_J : castM (J ℤ) = J ℂ := by
  ext i j
  simp only [castM, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, J]
  split_ifs <;> simp

lemma castM_W : castM W_int = cellRep := by
  ext i j
  simp only [castM, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, W_int, cellRep]
  split_ifs <;> simp

lemma castM_transpose (A : M6 ℤ) : (castM A).transpose = castM A.transpose := rfl

noncomputable def b0Unit : (M6 ℂ)ˣ :=
  ⟨castM B0, castM B0_inv,
    by rw [← map_mul, hB0_mul, map_one],
    by rw [← map_mul, hB0_mul', map_one]⟩

noncomputable def c0Unit : (M6 ℂ)ˣ :=
  ⟨castM C0, castM C0_inv,
    by rw [← map_mul, hC0_mul, map_one],
    by rw [← map_mul, hC0_mul', map_one]⟩

lemma b0_inBorel : inBorel b0Unit := by
  refine ⟨?_, ?_⟩
  · change (castM B0).transpose * J ℂ * castM B0 = J ℂ
    rw [castM_transpose, ← castM_J, ← map_mul, ← map_mul, hB0_orth]
  · intro i j hij
    change castM B0 i j = 0
    simp only [castM, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    rw [hB0_upper i j hij, Int.cast_zero]

lemma c0_inBorel : inBorel c0Unit := by
  refine ⟨?_, ?_⟩
  · change (castM C0).transpose * J ℂ * castM C0 = J ℂ
    rw [castM_transpose, ← castM_J, ← map_mul, ← map_mul, hC0_orth]
  · intro i j hij
    change castM C0 i j = 0
    simp only [castM, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    rw [hC0_upper i j hij, Int.cast_zero]

lemma inBorel_mul {x y : (M6 ℂ)ˣ} (hx : inBorel x) (hy : inBorel y) : inBorel (x * y) := by
  refine ⟨?_, ?_⟩
  · change (x.val * y.val).transpose * J ℂ * (x.val * y.val) = J ℂ
    calc
      (x.val * y.val).transpose * J ℂ * (x.val * y.val)
          = y.val.transpose * (x.val.transpose * J ℂ * x.val) * y.val := by
            simp only [Matrix.transpose_mul, mul_assoc]
      _ = y.val.transpose * J ℂ * y.val := by rw [hx.1]
      _ = J ℂ := hy.1
  · intro i j hij
    change (x.val * y.val) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with hki | hik
    · rw [hx.2 i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hij hik
      rw [hy.2 k j hjk, mul_zero]

noncomputable def dVec (t : ℂ) : Fin 6 → ℂ := ![t⁻¹ ^ 2, t⁻¹, 1, 1, t, t ^ 2]
noncomputable def dInvVec (t : ℂ) : Fin 6 → ℂ := ![t ^ 2, t, 1, 1, t⁻¹, t⁻¹ ^ 2]

noncomputable def D (t : ℂ) : M6 ℂ := Matrix.diagonal (dVec t)
noncomputable def Dinv (t : ℂ) : M6 ℂ := Matrix.diagonal (dInvVec t)

lemma D_mul_Dinv {t : ℂ} (ht : t ≠ 0) : D t * Dinv t = 1 := by
  unfold D Dinv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    fin_cases i <;> simp [dVec, dInvVec, ht]
  · rfl

lemma Dinv_mul_D {t : ℂ} (ht : t ≠ 0) : Dinv t * D t = 1 := by
  unfold D Dinv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    fin_cases i <;> simp [dVec, dInvVec, ht]
  · rfl

lemma D_orth {t : ℂ} (ht : t ≠ 0) : (D t).transpose * J ℂ * D t = J ℂ := by
  unfold D
  rw [Matrix.diagonal_transpose]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [J, dVec, ht]

lemma Dinv_orth {t : ℂ} (ht : t ≠ 0) : (Dinv t).transpose * J ℂ * Dinv t = J ℂ := by
  unfold Dinv
  rw [Matrix.diagonal_transpose]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [J, dInvVec, ht]

noncomputable def dUnit (t : ℂ) (ht : t ≠ 0) : (M6 ℂ)ˣ :=
  ⟨D t, Dinv t, D_mul_Dinv ht, Dinv_mul_D ht⟩

noncomputable def dInvUnit (t : ℂ) (ht : t ≠ 0) : (M6 ℂ)ˣ :=
  ⟨Dinv t, D t, Dinv_mul_D ht, D_mul_Dinv ht⟩

lemma dUnit_inBorel {t : ℂ} (ht : t ≠ 0) : inBorel (dUnit t ht) := by
  refine ⟨D_orth ht, ?_⟩
  intro i j hij
  change D t i j = 0
  unfold D
  rw [Matrix.diagonal_apply_ne _ hij.ne']

lemma dInvUnit_inBorel {t : ℂ} (ht : t ≠ 0) : inBorel (dInvUnit t ht) := by
  refine ⟨Dinv_orth ht, ?_⟩
  intro i j hij
  change Dinv t i j = 0
  unfold Dinv
  rw [Matrix.diagonal_apply_ne _ hij.ne']

lemma hConj1 (r : ℕ) (hr : 0 < r) :
    D (r : ℂ) * castM U1 * Dinv (r : ℂ) = castM (1 + (r : ℤ) • N1) := by
  have ht : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold D Dinv
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, castM, RingHom.mapMatrix_apply,
    Matrix.map_apply, Int.coe_castRingHom, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [U1, N1, dVec, dInvVec, ht]

lemma hConj2 (r : ℕ) (hr : 0 < r) :
    D (r : ℂ) * castM U2 * Dinv (r : ℂ) = castM (1 + (r : ℤ) • N2) := by
  have ht : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold D Dinv
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, castM, RingHom.mapMatrix_apply,
    Matrix.map_apply, Int.coe_castRingHom, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [U2, N2, dVec, dInvVec, ht, sq, mul_assoc]

lemma hConj3 (r : ℕ) (hr : 0 < r) :
    D (r : ℂ) * castM U3 * Dinv (r : ℂ) = castM (1 + (r : ℤ) • N3) := by
  have ht : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold D Dinv
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, castM, RingHom.mapMatrix_apply,
    Matrix.map_apply, Int.coe_castRingHom, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [U3, N3, dVec, dInvVec, ht]

end OMA.S_mo_343168_proof

theorem OMA.solution : type_of% @OMA.S_mo_343168.main := by
  open OMA.S_mo_343168 OMA.S_mo_343168_proof in
  intro G _ _
  obtain ⟨r, hr_pos, hr⟩ := exists_pow_mem G
  let t : ℂ := (r : ℂ)
  have ht : t ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
  let g : G := ⟨u1 ^ r * u2 ^ r * u3 ^ r, G.mul_mem (G.mul_mem (hr u1) (hr u2)) (hr u3)⟩
  let b : (M6 ℂ)ˣ := dUnit t ht * b0Unit
  let c : (M6 ℂ)ˣ := c0Unit * dInvUnit t ht
  refine ⟨g, b, c, inBorel_mul (dUnit_inBorel ht) b0_inBorel,
    inBorel_mul c0_inBorel (dInvUnit_inBorel ht), ?_⟩
  rw [← castM_eq]
  have hg_val : g.val.val.val = U1 ^ r * U2 ^ r * U3 ^ r := by
    change (u1.val.val ^ r) * (u2.val.val ^ r) * (u3.val.val ^ r) = _
    rfl
  rw [hg_val, show U1 = 1 + N1 from rfl, show U2 = 1 + N2 from rfl, show U3 = 1 + N3 from rfl]
  rw [one_add_nilp_pow hN1_sq r, one_add_nilp_pow hN2_sq r, one_add_nilp_pow hN3_sq r]
  rw [map_mul, map_mul]
  rw [← hConj1 r hr_pos, ← hConj2 r hr_pos, ← hConj3 r hr_pos]
  calc
    (D t * castM U1 * Dinv t) * (D t * castM U2 * Dinv t) * (D t * castM U3 * Dinv t)
        = D t * castM U1 * (Dinv t * D t) * castM U2 * (Dinv t * D t) * castM U3 * Dinv t := by
          simp only [mul_assoc]
    _ = D t * (castM U1 * castM U2 * castM U3) * Dinv t := by
          rw [Dinv_mul_D ht]
          simp only [mul_one, mul_assoc]
    _ = D t * castM (U1 * U2 * U3) * Dinv t := by
          simp only [map_mul]
    _ = D t * (castM B0 * cellRep * castM C0) * Dinv t := by
          rw [hFactor_int, map_mul, map_mul, castM_W]
    _ = (D t * castM B0) * cellRep * (castM C0 * Dinv t) := by
          simp only [mul_assoc]
    _ = b.val * cellRep * c.val := rfl
