import OMAStatements.S_mo_424510

open OMA.S_mo_424510 MvPolynomial

namespace OMA.P_mo_424510

theorem sgn_sq (a b : Bool) : sgn a b * sgn a b = 1 := by
  cases a <;> cases b <;> rfl

theorem sgn_comm (a b : Bool) : sgn a b = sgn b a := by
  cases a <;> cases b <;> rfl

theorem sgn_xor (a b c : Bool) : sgn (xor a b) c = sgn a c * sgn b c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sgn_xor_right (a b c : Bool) : sgn a (xor b c) = sgn a b * sgn a c := by
  cases a <;> cases b <;> cases c <;> rfl

section
variable {A ι : Type} [Ring A] [DecidableEq ι] {p : ι → Bool} {Z W : ι → A}

theorem of_sbr {a b : Bool} {x y z : A} (h : sbr a b x y = z) :
    x * y = sgn a b • (y * x) + z := by
  unfold sbr at h
  rw [← h]; abel

theorem genZ (h : IsSupertwistor p Z W) (i j k : ι) :
    gen Z W i j * Z k = sgn (deg p i j) (p k) • (Z k * gen Z W i j)
      + (if j = k then Z i else 0) := by
  have h1 := of_sbr (h.1 j k)
  have h2 : Z i * Z k = sgn (p i) (p k) • (Z k * Z i) := by
    simpa using of_sbr (h.2.1 i k)
  unfold gen deg
  rw [mul_assoc, h1, mul_add, mul_smul_comm, ← mul_assoc, h2, smul_mul_assoc, smul_smul, sgn_xor,
    mul_comm (sgn (p j) (p k)), mul_assoc]
  split <;> simp

theorem genW (h : IsSupertwistor p Z W) (i j k : ι) :
    gen Z W i j * W k = sgn (deg p i j) (p k) • (W k * gen Z W i j)
      - sgn (deg p i j) (p k) • (if k = i then W j else 0) := by
  have h1 := of_sbr (h.1 k i)
  have h2 : W j * W k = sgn (p j) (p k) • (W k * W j) := by
    simpa using of_sbr (h.2.2 j k)
  have h3 : Z i * W k = sgn (p k) (p i) • (W k * Z i) - sgn (p k) (p i) • (if k = i then 1 else 0) := by
    rw [h1, smul_add, smul_smul, sgn_sq, one_smul, add_sub_cancel_right]
  unfold gen deg
  rw [mul_assoc, h2, mul_smul_comm, ← mul_assoc, h3, sub_mul, smul_mul_assoc, smul_mul_assoc,
    smul_sub, smul_smul, smul_smul, sgn_xor, sgn_comm (p k) (p i), mul_comm (sgn (p j) (p k)),
    mul_assoc]
  split <;> simp

theorem bracket (h : IsSupertwistor p Z W) (i j k l : ι) :
    sbr (deg p i j) (deg p k l) (gen Z W i j) (gen Z W k l)
      = (if j = k then gen Z W i l else 0)
        - sgn (deg p i j) (deg p k l) • (if l = i then gen Z W k j else 0) := by
  have hs : sgn (deg p i j) (deg p k l)
      = sgn (deg p i j) (p k) * sgn (deg p i j) (p l) := sgn_xor_right _ _ _
  have e : gen Z W i j * gen Z W k l
      = sgn (deg p i j) (deg p k l) • (gen Z W k l * gen Z W i j)
        + (if j = k then gen Z W i l else 0)
        - sgn (deg p i j) (deg p k l) • (if l = i then gen Z W k j else 0) := by
    have e1 : gen Z W i j * gen Z W k l = (gen Z W i j * Z k) * W l := by
      rw [mul_assoc]; rfl
    have e2 : gen Z W k l * gen Z W i j = Z k * (W l * gen Z W i j) := by
      rw [← mul_assoc]; rfl
    have e3 : (if j = k then Z i else 0) * W l = if j = k then gen Z W i l else 0 := by
      split <;> simp [gen]
    have e4 : Z k * (if l = i then W j else 0) = if l = i then gen Z W k j else 0 := by
      split <;> simp [gen]
    rw [e1, genZ h, add_mul, smul_mul_assoc, mul_assoc, genW h, mul_sub, mul_smul_comm,
      mul_smul_comm, e3, e4, ← e2, smul_sub, smul_smul, smul_smul, ← hs]
    abel
  unfold sbr
  rw [e]; abel

end

abbrev R := MvPolynomial (Fin 4) ℂ

noncomputable def mulX (i : Fin 4) : Module.End ℂ R := LinearMap.mulLeft ℂ (X i)

noncomputable def dX (i : Fin 4) : Module.End ℂ R := (pderiv i).toLinearMap

theorem ccr (i j : Fin 4) : dX i * mulX j = mulX j * dX i + if i = j then 1 else 0 := by
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, dX, mulX,
    Derivation.coeFn_coe, LinearMap.mulLeft_apply, pderiv_mul, pderiv_X]
  by_cases h : i = j
  · subst h; simp [add_comm]
  · simp [h, Ne.symm h]

theorem comm_X (i j : Fin 4) : mulX i * mulX j = mulX j * mulX i := by
  refine LinearMap.ext fun f => ?_
  simp [mulX, mul_left_comm]

theorem comm_d (i j : Fin 4) : dX i * dX j = dX j * dX i := by
  refine LinearMap.ext fun f => ?_
  have h : ⁅pderiv (R := ℂ) i, pderiv (R := ℂ) j⁆ = 0 := by
    refine derivation_ext fun k => ?_
    rw [Derivation.commutator_apply]
    simp only [pderiv_X, Pi.single_apply, Derivation.zero_apply]
    split <;> split <;> simp
  have := DFunLike.congr_fun h f
  rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at this
  simpa [dX] using this

abbrev M2 := Matrix (Fin 2) (Fin 2) (Module.End ℂ R)

noncomputable def D (a : Module.End ℂ R) : M2 := Matrix.diagonal fun _ => a

noncomputable def up : M2 := !![0, 1; 0, 0]

noncomputable def dn : M2 := !![0, 0; 1, 0]

theorem D_mul (a b : Module.End ℂ R) : D a * D b = D (a * b) := by
  simp [D]

theorem D_up (a : Module.End ℂ R) : D a * up = up * D a := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [D, up]

theorem D_dn (a : Module.End ℂ R) : D a * dn = dn * D a := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [D, dn]

theorem up_up : up * up = 0 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [up, Matrix.mul_apply, Fin.sum_univ_two]

theorem dn_dn : dn * dn = 0 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [dn, Matrix.mul_apply, Fin.sum_univ_two]

theorem up_dn : up * dn + dn * up = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [up, dn, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def Zm : Fin 4 ⊕ Unit → M2 := Sum.elim (fun i => D (mulX i)) (fun _ => dn)

noncomputable def Wm : Fin 4 ⊕ Unit → M2 := Sum.elim (fun i => D (dX i)) (fun _ => up)

theorem model : IsSupertwistor par Zm Wm := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | ⟨⟩) (j | ⟨⟩) <;>
      simp only [sbr, sgn, par, Zm, Wm, Sum.elim_inl, Sum.elim_inr, Bool.and_self, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, if_false, if_true, one_smul, neg_smul, sub_neg_eq_add,
        reduceCtorEq, Sum.inl.injEq]
    · rw [D_mul, D_mul, ccr]
      unfold D
      rw [Matrix.diagonal_sub]
      split <;> simp
    · rw [D_dn, sub_self]
    · rw [← D_up, sub_self]
    · exact up_dn
  · rintro (i | ⟨⟩) (j | ⟨⟩) <;>
      simp only [sbr, sgn, par, Zm, Sum.elim_inl, Sum.elim_inr, Bool.and_self, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, if_false, if_true, one_smul, neg_smul, sub_neg_eq_add]
    · rw [D_mul, D_mul, comm_X, sub_self]
    · rw [D_dn, sub_self]
    · rw [← D_dn, sub_self]
    · rw [dn_dn, add_zero]
  · rintro (i | ⟨⟩) (j | ⟨⟩) <;>
      simp only [sbr, sgn, par, Wm, Sum.elim_inl, Sum.elim_inr, Bool.and_self, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, if_false, if_true, one_smul, neg_smul, sub_neg_eq_add]
    · rw [D_mul, D_mul, comm_d, sub_self]
    · rw [D_up, sub_self]
    · rw [← D_up, sub_self]
    · rw [up_up, add_zero]

end OMA.P_mo_424510

theorem OMA.solution : type_of% @OMA.S_mo_424510.main := by
  refine ⟨?_, ?_⟩
  · intro A ι _ _ _ p Z W h
    refine ⟨fun i j k l => OMA.P_mo_424510.bracket h i j k l, ?_, ?_⟩
    · intro i j k
      unfold sbr
      rw [OMA.P_mo_424510.genZ h, add_sub_cancel_left]
    · intro i j
      have key : ∀ k, gen Z W i j * gen Z W k k - gen Z W k k * gen Z W i j
          = (if j = k then gen Z W i k else 0) - (if k = i then gen Z W k j else 0) := by
        intro k
        have := OMA.P_mo_424510.bracket h i j k k
        have hd : deg p k k = false := by simp [deg]
        have hs : sgn (deg p i j) false = 1 := by simp [sgn]
        rwa [hd, sbr, hs, one_smul, one_smul] at this
      refine (sub_eq_zero.1 ?_).symm
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      simp only [key, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, sub_self]
  · exact ⟨OMA.P_mo_424510.M2, inferInstance, inferInstance, OMA.P_mo_424510.Zm,
      OMA.P_mo_424510.Wm, OMA.P_mo_424510.model⟩
