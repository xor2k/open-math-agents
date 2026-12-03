import OMAStatements.S_mo_460657
open OMA.S_mo_460657
open scoped InnerProductSpace

namespace OMA.Mo460657

abbrev V := E 2

noncomputable def q (i : Fin 3) : V →L[ℝ] ℝ :=
  EuclideanSpace.proj i

noncomputable def e (i : Fin 3) : V :=
  EuclideanSpace.single i 1

@[local simp] lemma q_e (i j : Fin 3) :
    q i (e j) = if i = j then 1 else 0 := by
  exact PiLp.single_apply 2 ℝ j 1 i

lemma inner_coords (x y : V) :
    ⟪x, y⟫_ℝ = q 0 x * q 0 y + q 1 x * q 1 y + q 2 x * q 2 y := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change q 0 y * q 0 x + q 1 y * q 1 x + q 2 y * q 2 x = _
  ring

noncomputable def K (x : V) : V →L[ℝ] V :=
  q 0 x • ((q 1).smulRight (e 2) - (q 2).smulRight (e 1)) +
  q 1 x • ((q 2).smulRight (e 0) - (q 0).smulRight (e 2)) +
  q 2 x • ((q 0).smulRight (e 1) - (q 1).smulRight (e 0))

@[local simp] lemma q_zero_K (x v : V) :
    q 0 (K x v) = q 1 x * q 2 v - q 2 x * q 1 v := by
  simp [K, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

@[local simp] lemma q_one_K (x v : V) :
    q 1 (K x v) = q 2 x * q 0 v - q 0 x * q 2 v := by
  simp [K, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

@[local simp] lemma q_two_K (x v : V) :
    q 2 (K x v) = q 0 x * q 1 v - q 1 x * q 0 v := by
  simp [K, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

lemma inner_K (x v : V) : ⟪x, K x v⟫_ℝ = 0 := by
  simp only [inner_coords, q_zero_K, q_one_K, q_two_K]
  ring

lemma K_inner (x v : V) : ⟪K x v, v⟫_ℝ = 0 := by
  simp only [inner_coords, q_zero_K, q_one_K, q_two_K]
  ring

lemma eq_of_coords {v w : V} (h : ∀ i, q i v = q i w) : v = w :=
  PiLp.ext h

lemma K_sq (x v : V) :
    K x (K x v) = ⟪x, v⟫_ℝ • x - ⟪x, x⟫_ℝ • v := by
  apply eq_of_coords
  intro i
  fin_cases i <;>
    simp only [Fin.reduceFinMk, q_zero_K, q_one_K, q_two_K, map_sub, map_smul,
      smul_eq_mul, inner_coords] <;> ring

lemma K_smooth : ContDiff ℝ (⊤ : ℕ∞) K := by
  unfold K
  exact (((q 0).contDiff.smul contDiff_const).add
    ((q 1).contDiff.smul contDiff_const)).add ((q 2).contDiff.smul contDiff_const)

noncomputable def t (x : V) : V :=
  e 0 - q 0 x • x

noncomputable def w (x : V) : V :=
  K x (e 0)

noncomputable def N (x : V) : V →L[ℝ] V :=
  (innerSL ℝ (w x)).smulRight (t x)

lemma N_apply (x v : V) : N x v = ⟪w x, v⟫_ℝ • t x := rfl

lemma N_smooth : ContDiff ℝ (⊤ : ℕ∞) N := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := K_smooth.clm_apply contDiff_const
  have ht : ContDiff ℝ (⊤ : ℕ∞) t :=
    contDiff_const.sub ((q 0).contDiff.smul contDiff_id)
  let L : V →L[ℝ] (V →L[ℝ] ℝ) := innerSL ℝ
  exact ((ContinuousLinearMap.smulRightL ℝ V V).contDiff.comp
    (L.contDiff.comp hw)).clm_apply ht

lemma inner_t (x : V) (hx : ⟪x, x⟫_ℝ = 1) : ⟪x, t x⟫_ℝ = 0 := by
  have h : ⟪x, e 0⟫_ℝ = q 0 x := by
    change ⟪x, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫_ℝ = x.ofLp 0
    simp [EuclideanSpace.inner_single_right]
  rw [t, inner_sub_right, real_inner_smul_right, hx, h, mul_one, sub_self]

lemma w_inner_t (x : V) : ⟪w x, t x⟫_ℝ = 0 := by
  rw [t, inner_sub_right, real_inner_smul_right]
  change ⟪K x (e 0), e 0⟫_ℝ - q 0 x * ⟪K x (e 0), x⟫_ℝ = 0
  rw [K_inner, real_inner_comm x (K x (e 0)), inner_K, mul_zero, sub_self]

lemma N_sq (x v : V) : N x (N x v) = 0 := by
  rw [N_apply x (N x v), N_apply x v, real_inner_smul_right, w_inner_t,
    mul_zero, zero_smul]

noncomputable def A (x : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V + N x

noncomputable def B (x : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - N x

lemma A_apply (x v : V) : A x v = v + N x v := rfl

lemma B_apply (x v : V) : B x v = v - N x v := rfl

lemma A_B (x v : V) : A x (B x v) = v := by
  simp [A_apply, B_apply, map_sub, N_sq]

lemma B_A (x v : V) : B x (A x v) = v := by
  simp [A_apply, B_apply, map_add, N_sq]

lemma N_tangent (x v : V) (hx : ⟪x, x⟫_ℝ = 1) : ⟪x, N x v⟫_ℝ = 0 := by
  rw [N_apply, real_inner_smul_right, inner_t x hx, mul_zero]

noncomputable def J (x : V) : V →L[ℝ] V :=
  (A x).comp ((K x).comp (B x))

lemma J_apply (x v : V) : J x v = A x (K x (B x v)) := rfl

lemma J_smooth : ContDiff ℝ (⊤ : ℕ∞) J :=
  (contDiff_const.add N_smooth).clm_comp
    (K_smooth.clm_comp (contDiff_const.sub N_smooth))

lemma J_structure : IsAlmostComplexOnSphere 2 J := by
  intro x hx v hv
  have hx' : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx, one_pow]
  have hb : ⟪x, B x v⟫_ℝ = 0 := by
    rw [B_apply, inner_sub_right, hv, N_tangent x v hx', sub_self]
  constructor
  · rw [J_apply, A_apply, inner_add_right, inner_K, N_tangent _ _ hx', add_zero]
  · rw [J_apply x (J x v), J_apply x v, B_A, K_sq, hb, hx', zero_smul,
      one_smul, zero_sub, map_neg, A_B]

lemma e_two_sphere : e 2 ∈ Metric.sphere (0 : V) 1 := by
  rw [mem_sphere_zero_iff_norm]
  change ‖PiLp.single (β := fun _ : Fin 3 => ℝ) 2 2 1‖ = 1
  rw [PiLp.norm_single, norm_one]

lemma inner_e (i j : Fin 3) : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := by
  rw [e, EuclideanSpace.inner_single_left]
  change 1 * q i (e j) = _
  rw [one_mul, q_e]

lemma e_two_inner_e_zero : ⟪e 2, e 0⟫_ℝ = 0 := by
  have h : (2 : Fin 3) ≠ 0 := by decide
  simp [inner_e, h]

lemma K_e_two_e_zero : K (e 2) (e 0) = e 1 := by
  apply eq_of_coords
  intro i
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  fin_cases i <;>
    simp [Fin.reduceFinMk, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]

lemma J_e_two_e_zero : ⟪J (e 2) (e 0), e 0⟫_ℝ = 1 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have ht : t (e 2) = e 0 := by
    simp [t, h02]
  have hw : w (e 2) = e 1 := K_e_two_e_zero
  have hB : B (e 2) (e 0) = e 0 := by
    rw [B_apply, N_apply, hw]
    simp [inner_e, h10]
  rw [J_apply, hB, K_e_two_e_zero, A_apply, N_apply, hw, ht,
    inner_add_left, real_inner_smul_left]
  simp only [inner_e, if_neg h10, if_true, one_mul, zero_add]

end OMA.Mo460657

open OMA.Mo460657

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460657.main) := by
  intro h
  obtain ⟨c, hc, hJ⟩ := h 2 J J_smooth J_structure
  have he := hJ (e 2) e_two_sphere (e 0) e_two_inner_e_zero
  have horth : ⟪c (e 2) (e 0), e 0⟫_ℝ = 0 := by
    rw [hc.1 (e 2) (e 0), inner_neg_left, hc.2.1, neg_zero]
  rw [he, J_e_two_e_zero] at horth
  exact one_ne_zero horth
