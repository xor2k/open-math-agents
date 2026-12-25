import OMAStatements.S_mo_327621
import Mathlib

namespace OMA.P_mo_327621

open OMA.S_mo_327621

private lemma matI_sq : matI * matI = -1 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [matI, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Complex.I_mul_I]

private lemma matJ_sq : matJ * matJ = -1 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [matJ, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

private lemma matK_sq : matK * matK = -1 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [matK, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Complex.I_mul_I]

private lemma matIJ : matI * matJ = matK := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [matI, matJ, matK, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

private lemma matJK : matJ * matK = matI := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [matI, matJ, matK, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]

private lemma matKI : matK * matI = matJ := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [matI, matJ, matK, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Complex.I_mul_I]

private lemma biquat_equiv :
    Nonempty (QuaternionAlgebra ℂ (-1) 0 (-1) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  let toM : QuaternionAlgebra ℂ (-1) 0 (-1) → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
    Matrix.of ![![q.re + Complex.I * q.imI, -q.imJ - Complex.I * q.imK],
                ![q.imJ - Complex.I * q.imK, q.re - Complex.I * q.imI]]
  let invM : Matrix (Fin 2) (Fin 2) ℂ → QuaternionAlgebra ℂ (-1) 0 (-1) := fun M =>
    ⟨(M 0 0 + M 1 1) / 2,
     -Complex.I * (M 0 0 - M 1 1) / 2,
     (M 1 0 - M 0 1) / 2,
     Complex.I * (M 0 1 + M 1 0) / 2⟩
  let f : QuaternionAlgebra ℂ (-1) 0 (-1) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := toM
      map_one' := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
          simp [toM, Matrix.of_apply, Fin.zero_eta, Fin.mk_one]
      map_mul' := fun z w => by
        rcases z with ⟨z0, z1, z2, z3⟩
        rcases w with ⟨w0, w1, w2, w3⟩
        rw [QuaternionAlgebra.mk_mul_mk]
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
          (simp only [toM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta,
             Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one];
           ring_nf; simp only [Complex.I_sq]; ring)
      map_zero' := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
          simp [toM, Matrix.of_apply, Fin.zero_eta, Fin.mk_one]
      map_add' := fun z w => by
        rcases z with ⟨z0, z1, z2, z3⟩
        rcases w with ⟨w0, w1, w2, w3⟩
        rw [QuaternionAlgebra.mk_add_mk]
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
          (simp only [toM, Matrix.add_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
             Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      commutes' := fun c => by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
          simp [toM, Algebra.algebraMap_eq_smul_one, Matrix.of_apply, Fin.zero_eta, Fin.mk_one] }
  have hleft : Function.LeftInverse invM f := by
    rintro ⟨a, b, c, d⟩
    exact QuaternionAlgebra.ext
      (by simp only [invM, f, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            toM, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      (by simp only [invM, f, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            toM, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf; simp only [Complex.I_sq]; ring)
      (by simp only [invM, f, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            toM, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      (by simp only [invM, f, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            toM, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf; simp only [Complex.I_sq]; ring)
  have hright : Function.RightInverse invM f := by
    intro M
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      (simp only [invM, f, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
         toM, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
         Matrix.cons_val_zero, Matrix.cons_val_one];
       ring_nf; simp only [Complex.I_sq]; ring)
  exact ⟨AlgEquiv.ofBijective f ⟨hleft.injective, hright.surjective⟩⟩

private lemma matAct_mul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matAct (E := E) (A * B) = matAct A * matAct B := by
  apply LinearMap.ext; intro x; apply Prod.ext
  · simp [matAct, Module.End.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      smul_add, add_smul, smul_smul]; abel
  · simp [matAct, Module.End.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      smul_add, add_smul, smul_smul]; abel

private lemma matAct_one {E : Type*} [AddCommGroup E] [Module ℂ E] :
    matAct (E := E) 1 = 1 := by
  ext x <;> simp [matAct]

private lemma matAct_zero {E : Type*} [AddCommGroup E] [Module ℂ E] :
    matAct (E := E) 0 = 0 := by
  ext x <;> simp [matAct]

private lemma matAct_add {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matAct (E := E) (A + B) = matAct A + matAct B := by
  ext x <;> simp [matAct, add_smul, add_add_add_comm]

private lemma matAct_neg {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    matAct (E := E) (-A) = -matAct A := by
  ext x <;> simp [matAct, neg_smul, add_comm]

private lemma tau_c_antilin {E : Type*} [AddCommGroup E] [Module ℂ E]
    (jE : E →ₗ[ℝ] E) (hjI : ∀ v : E, jE (Complex.I • v) = -Complex.I • jE v)
    (c : ℂ) (x : E × E) : tau jE (c • x) = star c • tau jE x := by
  have hjc : ∀ v : E, jE (c • v) = star c • jE v := by
    intro v
    have hc : c = (c.re : ℝ) • (1 : ℂ) + (c.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    have hsc : star c = (c.re : ℝ) • (1 : ℂ) - (c.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    have hl : c • v = c.re • v + c.im • (Complex.I • v) := by
      rw [show c.re • v = (c.re : ℂ) • v from (algebraMap_smul ℂ c.re v).symm,
          show c.im • (Complex.I • v) = ((c.im : ℂ) * Complex.I) • v by
            rw [mul_smul]; exact (algebraMap_smul ℂ c.im (Complex.I • v)).symm,
          ← add_smul]
      congr 1; apply Complex.ext <;> simp
    have hr : star c • jE v = c.re • jE v - c.im • (Complex.I • jE v) := by
      rw [show c.re • jE v = (c.re : ℂ) • jE v from (algebraMap_smul ℂ c.re (jE v)).symm,
          show c.im • (Complex.I • jE v) = ((c.im : ℂ) * Complex.I) • jE v by
            rw [mul_smul]; exact (algebraMap_smul ℂ c.im (Complex.I • jE v)).symm,
          ← sub_smul]
      congr 1; apply Complex.ext <;> simp
    rw [hl, map_add, map_smul, map_smul, hjI, neg_smul, smul_neg, hr, sub_eq_add_neg]
  apply Prod.ext
  · simp [tau, hjc, smul_neg]
  · simp [tau, hjc]

end OMA.P_mo_327621

open OMA.P_mo_327621 OMA.S_mo_327621 in
theorem OMA.solution : type_of% @OMA.S_mo_327621.main := by
  refine ⟨biquat_equiv, ⟨matI_sq, matJ_sq, matK_sq, matIJ, matJK, matKI, by rw [matIJ, matK_sq]⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c w; apply Prod.ext <;> simp [antipodal]
  · intro w; apply Prod.ext <;> simp [antipodal]
  · intro w hw c heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [antipodal, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have h1s : star w.2 = -c * w.1 := by linear_combination -h1
    have h2s : w.1 = star c * star w.2 := by
      have := congrArg star h2
      simpa [mul_comm] using this
    have hmul : (c * star c + 1) * w.1 = 0 := by
      rw [h1s] at h2s
      linear_combination h2s
    have hpos : (c * star c + 1 : ℂ) ≠ 0 := by
      intro hz
      have hre := congrArg Complex.re hz
      simp [Complex.mul_re] at hre
      nlinarith [sq_nonneg c.re, sq_nonneg c.im]
    have hw1 : w.1 = 0 := (mul_eq_zero.mp hmul).resolve_left hpos
    have hw2 : w.2 = 0 := by
      rw [hw1, mul_zero] at h1s
      simpa using congrArg star h1s
    exact hw (Prod.ext hw1 hw2)
  · intro E _ _ n jE hdim hjI hj2
    have hjc : ∀ c : ℂ, ∀ v : E, jE (c • v) = star c • jE v := fun c v => by
      have hl : c • v = c.re • v + c.im • (Complex.I • v) := by
        rw [show c.re • v = (c.re : ℂ) • v from (algebraMap_smul ℂ c.re v).symm,
            show c.im • (Complex.I • v) = ((c.im : ℂ) * Complex.I) • v by
              rw [mul_smul]; exact (algebraMap_smul ℂ c.im (Complex.I • v)).symm,
            ← add_smul]
        congr 1; apply Complex.ext <;> simp
      have hr : star c • jE v = c.re • jE v - c.im • (Complex.I • jE v) := by
        rw [show c.re • jE v = (c.re : ℂ) • jE v from (algebraMap_smul ℂ c.re (jE v)).symm,
            show c.im • (Complex.I • jE v) = ((c.im : ℂ) * Complex.I) • jE v by
              rw [mul_smul]; exact (algebraMap_smul ℂ c.im (Complex.I • jE v)).symm,
            ← sub_smul]
        congr 1; apply Complex.ext <;> simp
      rw [hl, map_add, map_smul, map_smul, hjI, neg_smul, smul_neg, hr, sub_eq_add_neg]
    let φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ (E × E) :=
      { toFun := matAct
        map_one' := matAct_one
        map_mul' := matAct_mul
        map_zero' := matAct_zero
        map_add' := matAct_add
        commutes' := fun c => by
          ext x <;> simp [matAct, Algebra.algebraMap_eq_smul_one] }
    have htau2 : ∀ x : E × E, tau jE (tau jE x) = x := fun ⟨v0, v1⟩ => by
      apply Prod.ext <;> simp [tau, hj2]
    have hcommI : ∀ x : E × E, matAct matI (tau jE x) = tau jE (matAct matI x) := fun ⟨v0, v1⟩ => by
      apply Prod.ext <;> simp [matAct, matI, tau, hjI, smul_neg]
    have hcommJ : ∀ x : E × E, matAct matJ (tau jE x) = tau jE (matAct matJ x) := fun ⟨v0, v1⟩ => by
      apply Prod.ext <;> simp [matAct, matJ, tau]
    have hcommK : ∀ x : E × E, matAct matK (tau jE x) = tau jE (matAct matK x) := fun x => by
      rw [← matIJ, matAct_mul, Module.End.mul_apply, Module.End.mul_apply, hcommJ, hcommI]
    let restrictEnd (M : Matrix (Fin 2) (Fin 2) ℂ)
        (hM : ∀ x : E × E, matAct M (tau jE x) = tau jE (matAct M x)) :
        Module.End ℝ (fixedTau jE) :=
      { toFun := fun x => ⟨matAct M x.1, by
          change tau jE (matAct M x.1) = matAct M x.1
          rw [← hM, x.2]⟩
        map_add' := fun x y => Subtype.ext (map_add (matAct M) x.1 y.1)
        map_smul' := fun r x => Subtype.ext (by
          change matAct M (r • x.1) = r • matAct M x.1
          rw [show r • x.1 = (r : ℂ) • x.1 from (algebraMap_smul ℂ r x.1).symm,
              map_smul]
          exact algebraMap_smul ℂ r (matAct M x.1)) }
    have hres_congr : ∀ {A B : Matrix (Fin 2) (Fin 2) ℂ}
        (hA : ∀ x : E × E, matAct A (tau jE x) = tau jE (matAct A x))
        (hB : ∀ x : E × E, matAct B (tau jE x) = tau jE (matAct B x)),
        A = B → restrictEnd A hA = restrictEnd B hB := by
      intro A B hA hB h; subst h; rfl
    have hres_mul : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ)
        (hA : ∀ x : E × E, matAct A (tau jE x) = tau jE (matAct A x))
        (hB : ∀ x : E × E, matAct B (tau jE x) = tau jE (matAct B x))
        (hAB : ∀ x : E × E, matAct (A * B) (tau jE x) = tau jE (matAct (A * B) x)),
        restrictEnd A hA * restrictEnd B hB = restrictEnd (A * B) hAB := by
      intro A B hA hB hAB
      apply LinearMap.ext; intro x; apply Subtype.ext
      change matAct A (matAct B x.1) = matAct (A * B) x.1
      rw [matAct_mul, Module.End.mul_apply]
    have hres_neg_one : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ)
        (hA : ∀ x : E × E, matAct A (tau jE x) = tau jE (matAct A x)),
        A * A = -1 → restrictEnd A hA * restrictEnd A hA = -1 := by
      intro A hA hsq
      apply LinearMap.ext; intro x; apply Subtype.ext
      change matAct A (matAct A x.1) = -x.1
      rw [← Module.End.mul_apply, ← matAct_mul, hsq, matAct_neg, matAct_one]
      rfl
    have hfix_dim : Module.finrank ℝ (fixedTau jE) = 4 * n := by
      let e : E ≃ₗ[ℝ] fixedTau jE :=
        { toFun := fun v => ⟨(v, jE v), by apply Prod.ext <;> simp [tau, hj2]⟩
          invFun := fun x => x.1.1
          map_add' := fun u v => Subtype.ext (Prod.ext rfl (map_add jE u v))
          map_smul' := fun r v => Subtype.ext (Prod.ext rfl (map_smul jE r v))
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨v0, v1⟩, h⟩ => Subtype.ext (Prod.ext rfl (by
            have h2 := congrArg Prod.snd h; simpa [tau] using h2)) }
      rw [← e.finrank_eq]
      have hrc : Module.finrank ℝ E = 2 * Module.finrank ℂ E :=
        (Complex.finrank_real_complex ▸ Module.finrank_mul_finrank ℝ ℂ E).symm
      rw [hdim] at hrc; omega
    refine ⟨⟨φ, fun _ => rfl⟩, ?_, tau_c_antilin jE hjI, htau2,
      fun x => ⟨hcommI x, hcommJ x, hcommK x⟩,
      ⟨restrictEnd matI hcommI, restrictEnd matJ hcommJ, restrictEnd matK hcommK,
        hres_neg_one matI hcommI matI_sq,
        hres_neg_one matJ hcommJ matJ_sq,
        hres_neg_one matK hcommK matK_sq,
        (hres_mul matI matJ hcommI hcommJ (by rw [matIJ]; exact hcommK)).trans
          (hres_congr (by rw [matIJ]; exact hcommK) hcommK matIJ),
        (hres_mul matJ matK hcommJ hcommK (by rw [matJK]; exact hcommI)).trans
          (hres_congr (by rw [matJK]; exact hcommI) hcommI matJK),
        (hres_mul matK matI hcommK hcommI (by rw [matKI]; exact hcommJ)).trans
          (hres_congr (by rw [matKI]; exact hcommJ) hcommJ matKI)⟩,
      hfix_dim, ?_⟩
    · by_cases hfin : Module.Finite ℂ E
      · rw [Module.finrank_prod, hdim]; ring
      · have hn0 : n = 0 := by
          have := Module.finrank_of_not_finite hfin
          omega
        have hnp : ¬Module.Finite ℂ (E × E) := fun hp =>
          hfin (Module.Finite.of_surjective (LinearMap.fst ℂ E E) Prod.fst_surjective)
        rw [Module.finrank_of_not_finite hnp, hn0]
    · rintro ⟨w0, w1⟩ ⟨v0, v1⟩ h
      have hv1 : jE v0 = v1 := by simpa [tau] using congrArg Prod.snd h
      have hv0 : -jE v1 = v0 := by simpa [tau] using congrArg Prod.fst h
      simp only [ev, antipodal, map_add, hjc, hv1, smul_neg, neg_smul]
      rw [show jE v1 = -v0 by rw [← hv0, neg_neg], smul_neg]
      abel
