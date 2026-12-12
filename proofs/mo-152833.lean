import OMAStatements.S_mo_152833
import Mathlib

namespace OMA.S_mo_152833.SolutionAux

noncomputable section

private abbrev OneForm (n r : ℕ) := RealCoord n →L[ℝ] Mat r

private def adj {r : ℕ} : Mat r →L[ℝ] Mat r :=
  ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.pi fun b =>
      Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.proj b : Mat r →L[ℝ] _))

private theorem adj_apply {r : ℕ} (X : Mat r) : adj X = matConjTranspose X := rfl

private theorem adj_invol {r : ℕ} (X : Mat r) : adj (adj X) = X := by
  ext a b
  simp [adj_apply, matConjTranspose]

private theorem adj_csmul {r : ℕ} (c : ℂ) (X : Mat r) :
    adj (c • X) = (starRingEnd ℂ c) • adj X := by
  ext a b
  simp [adj_apply, matConjTranspose, smul_eq_mul]

private theorem adj_I {r : ℕ} (X : Mat r) : adj (Complex.I • X) = -(Complex.I • adj X) := by
  rw [adj_csmul]
  ext a b
  simp [smul_eq_mul]

private def iMul {r : ℕ} : Mat r →L[ℝ] Mat r :=
  Complex.I • (ContinuousLinearMap.id ℂ (Mat r)).restrictScalars ℝ

private theorem iMul_apply {r : ℕ} (X : Mat r) : iMul X = Complex.I • X := rfl

private theorem form01_eval {n r : ℕ} (A : OneForm n r) (v : RealCoord n) :
    form01 A v = (1 / 2 : ℝ) • (A v + Complex.I • A (complexStruct n v)) := by
  simp [form01, smul_add]

private theorem form10_eval {n r : ℕ} (A : OneForm n r) (v : RealCoord n) :
    form10 A v = (1 / 2 : ℝ) • (A v - Complex.I • A (complexStruct n v)) := by
  simp [form10, smul_sub]

private theorem decomp {n r : ℕ} (A : OneForm n r) (v : RealCoord n) :
    A v = form10 A v + form01 A v := by
  ext a b
  simp [form01_eval, form10_eval, Complex.real_smul, smul_eq_mul]
  ring

private theorem adj_form {n r : ℕ} (A : OneForm n r) (h : ∀ v, adj (A v) = -A v)
    (v : RealCoord n) : form10 A v = -adj (form01 A v) := by
  rw [form01_eval, form10_eval, map_smul, map_add, adj_I, h, h]
  simp [smul_neg, sub_eq_add_neg, add_comm]

private theorem recover {n r : ℕ} (C : ConnForm n r)
    (hC : ∀ p v, C p (complexStruct n v) = -Complex.I • C p v) :
    ∃! A : ConnForm n r, IsUnitaryConn A ∧ conn01 A = C := by
  refine ⟨fun p => C p - adj.comp (C p), ⟨?_, ?_⟩, ?_⟩
  · intro p v
    change adj (C p v - adj (C p v)) = -(C p v - adj (C p v))
    rw [map_sub, adj_invol, neg_sub]
  · funext p
    apply ContinuousLinearMap.ext
    intro v
    funext a b
    change (form01 (C p - adj.comp (C p)) v) a b = _
    rw [form01_eval]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, hC,
      adj_csmul, smul_sub, smul_smul, map_neg, Complex.conj_I,
      neg_neg, mul_neg, Complex.I_mul_I, one_smul, neg_one_smul]
    simp [Complex.real_smul]
    ring
  · intro A ⟨hA, hAC⟩
    funext p
    apply ContinuousLinearMap.ext
    intro v
    have hc : form01 (A p) v = C p v :=
      congrArg (fun B : ConnForm n r => B p v) hAC
    change A p v = C p v - adj (C p v)
    rw [← hc, decomp (A p) v, adj_form (A p) (hA p), sub_eq_add_neg]
    exact add_comm _ _

private def postAdj {n r : ℕ} : OneForm n r →L[ℝ] OneForm n r :=
  ContinuousLinearMap.compL ℝ _ _ _ adj

private def preJ {n r : ℕ} : OneForm n r →L[ℝ] OneForm n r :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip (complexStruct n)

private def postI {n r : ℕ} : OneForm n r →L[ℝ] OneForm n r :=
  ContinuousLinearMap.compL ℝ _ _ _ iMul

private def proj01 {n r : ℕ} : OneForm n r →L[ℝ] OneForm n r :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _ + (1 / 2 : ℝ) • (postI.comp preJ)

private def proj10 {n r : ℕ} : OneForm n r →L[ℝ] OneForm n r :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _ - (1 / 2 : ℝ) • (postI.comp preJ)

private theorem postAdj_eq {n r : ℕ} (A : ConnForm n r) (h : IsUnitaryConn A) :
    postAdj ∘ A = -A := by
  funext p
  apply ContinuousLinearMap.ext
  exact h p

private theorem part1 :
    ∀ (n r : ℕ) (A : ConnForm n r), IsUnitaryConn A →
      IsUnitaryConn (connToReal A) ∧
      (∀ p v, A p v = conn10 A p v + conn01 A p v) ∧
      (∀ p v, conn10 A p v = -matConjTranspose (conn01 A p v)) ∧
      (∀ p v, A p v = conn01 A p v - matConjTranspose (conn01 A p v)) := by
  intro n r A hA
  refine ⟨hA, fun p v => decomp (A p) v, fun p v => adj_form (A p) (hA p) v, ?_⟩
  intro p v
  change A p v = form01 (A p) v - adj (form01 (A p) v)
  rw [decomp (A p) v, adj_form (A p) (hA p), sub_eq_add_neg, add_comm]


private theorem frob_neg_adj {r : ℕ} (X : Mat r) : frobNormSq (-adj X) = frobNormSq X := by
  simp only [frobNormSq, Pi.neg_apply, adj_apply, matConjTranspose, Complex.normSq_neg,
    Complex.normSq_conj]
  rw [Finset.sum_comm]

private theorem frob_neg {r : ℕ} (X : Mat r) : frobNormSq (-X) = frobNormSq X := by
  simp [frobNormSq, Complex.normSq_neg]

private theorem frob_pair {r : ℕ} (X Y : Mat r) :
    frobNormSq ((1 / 2 : ℝ) • (X + Complex.I • Y)) +
      frobNormSq ((1 / 2 : ℝ) • (X - Complex.I • Y)) =
      (1 / 2 : ℝ) * (frobNormSq X + frobNormSq Y) := by
  simp only [frobNormSq, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    smul_eq_mul, Complex.mul_re, Complex.mul_im]
  ring

private theorem basis_Jx {n : ℕ} (j : Fin n) :
    complexStruct n (stdBasisVec n (Sum.inl j)) = stdBasisVec n (Sum.inr j) := by
  simp [complexStruct, stdBasisVec]

private theorem basis_Jy {n : ℕ} (j : Fin n) :
    complexStruct n (stdBasisVec n (Sum.inr j)) = -stdBasisVec n (Sum.inl j) := by
  simp [complexStruct, stdBasisVec]

private theorem norm_parts {n r : ℕ} (A : OneForm n r) (hA : ∀ v, adj (A v) = -A v) :
    formNormSq (form01 A) = (1 / 2 : ℝ) * formNormSq A ∧
      formNormSq (form10 A) = (1 / 2 : ℝ) * formNormSq A := by
  have heq : formNormSq (form10 A) = formNormSq (form01 A) := by
    unfold formNormSq
    apply Finset.sum_congr rfl
    intro e _
    rw [adj_form A hA, frob_neg_adj]
  have hJ : (∑ e : Fin n ⊕ Fin n, frobNormSq (A (complexStruct n (stdBasisVec n e)))) =
      formNormSq A := by
    simp [formNormSq, Fintype.sum_sum_type, basis_Jx, basis_Jy, frob_neg, add_comm]
  have hsum : formNormSq (form01 A) + formNormSq (form10 A) = formNormSq A := by
    calc
      _ = ∑ e : Fin n ⊕ Fin n, (1 / 2 : ℝ) *
          (frobNormSq (A (stdBasisVec n e)) +
            frobNormSq (A (complexStruct n (stdBasisVec n e)))) := by
        unfold formNormSq
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        rw [form01_eval, form10_eval, frob_pair]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hJ]
        change (1 / 2 : ℝ) * (formNormSq A + formNormSq A) = formNormSq A
        ring
  constructor <;> linarith

private theorem iter_comp {n r k m : ℕ} (L : OneForm n r →L[ℝ] OneForm n r)
    {A : ConnForm n r} (hA : ContDiff ℝ k A) (hm : m ≤ k) (p : RealCoord n)
    (w : Fin m → RealCoord n) :
    iteratedFDeriv ℝ m (L ∘ A) p w = L (iteratedFDeriv ℝ m A p w) := by
  rw [L.iteratedFDeriv_comp_left hA.contDiffAt (by exact_mod_cast hm)]
  rfl

private theorem deriv_skew {n r k m : ℕ} {A : ConnForm n r} (hA : IsUnitaryConn A)
    (hd : ContDiff ℝ k A) (hm : m ≤ k) (p v : RealCoord n) (w : Fin m → RealCoord n) :
    adj (iteratedFDeriv ℝ m A p w v) = -iteratedFDeriv ℝ m A p w v := by
  have h := iter_comp postAdj hd hm p w
  rw [postAdj_eq A hA, iteratedFDeriv_neg_apply] at h
  exact (congrArg (fun L : OneForm n r => L v) h).symm

private theorem deriv_parts {n r k m : ℕ} {A : ConnForm n r} (hA : IsUnitaryConn A)
    (hd : ContDiff ℝ k A) (hm : m ≤ k) (p : RealCoord n) :
    derivNormSq m (connToReal A) p = derivNormSq m A p ∧
    derivNormSq m (conn01 A) p = (1 / 2 : ℝ) * derivNormSq m A p ∧
    derivNormSq m (conn10 A) p = (1 / 2 : ℝ) * derivNormSq m A p := by
  refine ⟨rfl, ?_, ?_⟩ <;> unfold derivNormSq <;> rw [Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intro w _
  · change formNormSq (iteratedFDeriv ℝ m (proj01 ∘ A) p _) = _
    rw [iter_comp proj01 hd hm]
    exact (norm_parts _ (fun v => deriv_skew hA hd hm p v _)).1
  · change formNormSq (iteratedFDeriv ℝ m (proj10 ∘ A) p _) = _
    rw [iter_comp proj10 hd hm]
    exact (norm_parts _ (fun v => deriv_skew hA hd hm p v _)).2

private theorem part3 {n r k : ℕ} {A : ConnForm n r} (hA : IsUnitaryConn A)
    (hd : ContDiff ℝ k A) :
    (∀ m ≤ k, ∀ p,
        derivNormSq m (connToReal A) p = derivNormSq m A p ∧
        derivNormSq m (conn01 A) p = (1 / 2 : ℝ) * derivNormSq m A p ∧
        derivNormSq m (conn10 A) p = (1 / 2 : ℝ) * derivNormSq m A p) ∧
      (∀ (N q : ℕ) (pts : Fin N → RealCoord n) (wts : Fin N → ℝ),
        sobolevPow k q pts wts (connToReal A) = sobolevPow k q pts wts A ∧
        sobolevPow k q pts wts A =
          (Real.sqrt 2) ^ q * sobolevPow k q pts wts (conn01 A)) := by
  refine ⟨fun m hm p => deriv_parts hA hd hm p, fun N q pts wts => ⟨rfl, ?_⟩⟩
  unfold sobolevPow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm (Real.sqrt 2 ^ q) (wts i)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← mul_pow, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [(deriv_parts hA hd (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) (pts i)).2.1]
  ring_nf


private abbrev SqMat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

private def mx {r : ℕ} (X : Mat r) : SqMat r := X

private theorem mx_inj {r : ℕ} {X Y : Mat r} (h : mx X = mx Y) : X = Y := h

private theorem mx_mul {r : ℕ} (X Y : Mat r) : mx (matMul X Y) = mx X * mx Y := rfl
private theorem mx_id (r : ℕ) : mx (matId r) = 1 := rfl
private theorem mx_adj {r : ℕ} (X : Mat r) : mx (adj X) = star (mx X) := rfl
private theorem mx_add {r : ℕ} (X Y : Mat r) : mx (X + Y) = mx X + mx Y := rfl
private theorem mx_sub {r : ℕ} (X Y : Mat r) : mx (X - Y) = mx X - mx Y := rfl
private theorem mx_neg {r : ℕ} (X : Mat r) : mx (-X) = -mx X := rfl
private theorem mx_zero (r : ℕ) : mx (0 : Mat r) = 0 := rfl

private theorem mulLeft_eval {r : ℕ} (X Y : Mat r) :
    matMulLeftCLM X Y = matMul X Y := by
  ext a b
  simp [matMulLeftCLM, matMul, smul_eq_mul]

private theorem mulRight_eval {r : ℕ} (X Y : Mat r) :
    matMulRightCLM Y X = matMul X Y := by
  ext a b
  simp [matMulRightCLM, matMul, smul_eq_mul, mul_comm]

private def mulB {r : ℕ} : Mat r →L[ℝ] Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap
    { toFun := matMulLeftCLM
      map_add' := fun X Y => by
        apply ContinuousLinearMap.ext
        intro Z
        simp only [add_apply, mulLeft_eval]
        apply mx_inj
        simp only [mx_mul, mx_add, add_mul]
      map_smul' := fun c X => by
        apply ContinuousLinearMap.ext
        intro Z
        simp only [smul_apply, RingHom.id_apply, mulLeft_eval]
        ext a b
        simp [matMul, Finset.smul_sum, mul_assoc] }

private theorem mulB_eval {r : ℕ} (X Y : Mat r) : mulB X Y = matMul X Y :=
  mulLeft_eval X Y

private theorem flip_mulB {r : ℕ} (Y : Mat r) : mulB.flip Y = matMulRightCLM Y := by
  apply ContinuousLinearMap.ext
  intro X
  rw [ContinuousLinearMap.flip_apply, mulB_eval, mulRight_eval]

private theorem gauge_eval {n r : ℕ} (f : RealCoord n → Mat r) (A : ConnForm n r)
    (p v : RealCoord n) :
    gaugeAct f A p v = matMul (matMul (adj (f p)) (A p v)) (f p) +
      matMul (adj (f p)) (fderiv ℝ f p v) := by
  simp [gaugeAct, mulRight_eval, mulLeft_eval, adj_apply]

private theorem gauge_diff {n r : ℕ} {f : RealCoord n → Mat r} {A : ConnForm n r}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (fderiv ℝ f))
    (hA : Differentiable ℝ A) : Differentiable ℝ (gaugeAct f A) := by
  have hr : Differentiable ℝ (fun p => matMulRightCLM (f p)) := by
    simpa only [Function.comp_def, flip_mulB] using mulB.flip.differentiable.comp hf
  have hl : Differentiable ℝ (fun p => matMulLeftCLM (matConjTranspose (f p))) :=
    mulB.differentiable.comp (adj.differentiable.comp hf)
  exact (hr.clm_comp (hl.clm_comp hA)).add (hl.clm_comp hf')

private theorem fderiv_eval {n r : ℕ} {A : ConnForm n r}
    (h : Differentiable ℝ A) (p u v : RealCoord n) :
    fderiv ℝ (fun q => A q v) p u = fderiv ℝ A p u v := by
  exact congrArg (fun L : RealCoord n →L[ℝ] Mat r => L u)
    (((ContinuousLinearMap.apply ℝ (Mat r) v).hasFDerivAt.comp p
      (h p).hasFDerivAt).fderiv)

private theorem dmul {n r : ℕ} {f g : RealCoord n → Mat r}
    {p : RealCoord n} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (u : RealCoord n) :
    fderiv ℝ (fun q => matMul (f q) (g q)) p u =
      matMul (fderiv ℝ f p u) (g p) + matMul (f p) (fderiv ℝ g p u) := by
  have h := (mulB.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv
  have he := congrArg (fun L : RealCoord n →L[ℝ] Mat r => L u) h
  change _ = mulB (f p) (fderiv ℝ g p u) + mulB (fderiv ℝ f p u) (g p) at he
  simpa only [mulB_eval, add_comm] using he

private theorem ddiff_mul {n r : ℕ} {f g : RealCoord n → Mat r}
    {p : RealCoord n} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q => matMul (f q) (g q)) p := by
  simpa only [mulB_eval] using
    (mulB.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

private theorem diff_eval {n r : ℕ} {A : ConnForm n r}
    (h : Differentiable ℝ A) (p v : RealCoord n) :
    DifferentiableAt ℝ (fun q => A q v) p :=
  ((ContinuousLinearMap.apply ℝ (Mat r) v).hasFDerivAt.comp p
      (h p).hasFDerivAt).differentiableAt

private theorem dadd {n r : ℕ} {f g : RealCoord n → Mat r}
    {p : RealCoord n} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (u : RealCoord n) :
    fderiv ℝ (fun q => f q + g q) p u = fderiv ℝ f p u + fderiv ℝ g p u := by
  exact congrArg (fun L : RealCoord n →L[ℝ] Mat r => L u)
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv

private theorem dadj {n r : ℕ} {f : RealCoord n → Mat r}
    (h : Differentiable ℝ f) (p u : RealCoord n) :
    fderiv ℝ (fun q => adj (f q)) p u = adj (fderiv ℝ f p u) := by
  exact congrArg (fun L : RealCoord n →L[ℝ] Mat r => L u)
    (adj.hasFDerivAt.comp p (h p).hasFDerivAt).fderiv

private theorem skew_d {n r : ℕ} {A : ConnForm n r} (hA : IsUnitaryConn A)
    (hd : Differentiable ℝ A) (p u v : RealCoord n) :
    adj (fderiv ℝ A p u v) = -fderiv ℝ A p u v := by
  have he : (fun q => adj (A q v)) = fun q => -A q v := funext (fun q => hA q v)
  have h := dadj (f := fun q => A q v) (fun q => diff_eval hd q v) p u
  rw [he] at h
  have hneg : fderiv ℝ (fun q => -A q v) p u =
      -fderiv ℝ (fun q => A q v) p u :=
    congrArg (fun L : RealCoord n →L[ℝ] Mat r => L u)
      (diff_eval hd p v).hasFDerivAt.neg.fderiv
  rw [hneg, fderiv_eval hd] at h
  exact h.symm


private theorem skew_curv {n r : ℕ} {A : ConnForm n r} (hA : IsUnitaryConn A)
    (hd : Differentiable ℝ A) (p u v : RealCoord n) :
    IsSkewHermitian (curvature A p u v) := by
  change adj (curvature A p u v) = -curvature A p u v
  have hAu : adj (A p u) = -A p u := hA p u
  have hAv : adj (A p v) = -A p v := hA p v
  unfold curvature
  rw [map_sub, map_add, map_sub, skew_d hA hd, skew_d hA hd]
  apply mx_inj
  simp only [mx_sub, mx_add, mx_neg, mx_mul, mx_adj, star_mul]
  simp only [← mx_adj, hAu, hAv, mx_neg]
  noncomm_ring

private theorem type_curv {n r : ℕ} {A : ConnForm n r} (hA : IsUnitaryConn A)
    (hd : Differentiable ℝ A) (p u v : RealCoord n) :
    curvature20 A p u v = -matConjTranspose (curvature02 A p u v) := by
  have H (s t : RealCoord n) : adj (curvature A p s t) = -curvature A p s t :=
    skew_curv hA hd p s t
  change curvature20 A p u v = -adj (curvature02 A p u v)
  simp only [curvature20, curvature02, map_smul, map_add, map_sub, adj_I, H,
    neg_neg, ← smul_neg]
  congr 1
  abel

private theorem part4 {n r : ℕ} {A : ConnForm n r} (hA : IsUnitaryConn A)
    (hd : Differentiable ℝ A) :
      (∀ p u v, IsSkewHermitian (curvature A p u v)) ∧
      (∀ p u v, curvature20 A p u v = -matConjTranspose (curvature02 A p u v)) ∧
      (IsIntegrableConn A →
        ∀ p u v, curvature A p (complexStruct n u) (complexStruct n v) = curvature A p u v) := by
  refine ⟨skew_curv hA hd, type_curv hA hd, ?_⟩
  intro hi p u v
  have h02 := hi p u v
  have h20 := type_curv hA hd p u v
  rw [h02, ← adj_apply, map_zero, neg_zero] at h20
  have hs : curvature02 A p u v + curvature20 A p u v =
      (1 / 2 : ℝ) • (curvature A p u v -
        curvature A p (complexStruct n u) (complexStruct n v)) := by
    unfold curvature02 curvature20
    module
  rw [h02, h20, add_zero, eq_comm, smul_eq_zero] at hs
  exact (sub_eq_zero.mp (hs.resolve_left (by norm_num))).symm


private theorem unit_mx {n r : ℕ} {f : RealCoord n → Mat r} (hU : ∀ p, IsUnitary (f p))
    (p : RealCoord n) :
    star (mx (f p)) * mx (f p) = 1 ∧ mx (f p) * star (mx (f p)) = 1 := by
  constructor
  · simpa only [mx_mul, ← adj_apply, mx_adj, mx_id] using congrArg mx (hU p).1
  · simpa only [mx_mul, ← adj_apply, mx_adj, mx_id] using congrArg mx (hU p).2

private theorem gauge_mul {n r : ℕ} {f : RealCoord n → Mat r} {A : ConnForm n r}
    (hU : ∀ p, IsUnitary (f p)) (p v : RealCoord n) :
    matMul (f p) (gaugeAct f A p v) = matMul (A p v) (f p) + fderiv ℝ f p v := by
  apply mx_inj
  simp only [gauge_eval, mx_mul, mx_add, mx_adj, mul_add, ← mul_assoc, (unit_mx hU p).2,
    one_mul]

private theorem gauge_deriv_mul {n r : ℕ} {f : RealCoord n → Mat r} {A : ConnForm n r}
    (hU : ∀ p, IsUnitary (f p)) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (fderiv ℝ f)) (hA : Differentiable ℝ A)
    (p u v : RealCoord n) :
    mx (f p) * mx (fderiv ℝ (gaugeAct f A) p u v) =
      mx (fderiv ℝ A p u v) * mx (f p) + mx (A p v) * mx (fderiv ℝ f p u) +
        mx (fderiv ℝ (fderiv ℝ f) p u v) -
        mx (fderiv ℝ f p u) * mx (gaugeAct f A p v) := by
  have hB := gauge_diff hf hf' hA
  have he := congrArg (fun F : RealCoord n → Mat r => fderiv ℝ F p u)
    (funext (fun q => gauge_mul (A := A) hU q v))
  rw [dmul (hf p) (diff_eval hB p v),
    dadd (ddiff_mul (diff_eval hA p v) (hf p)) (diff_eval hf' p v),
    dmul (diff_eval hA p v) (hf p),
    fderiv_eval hB, fderiv_eval hA, fderiv_eval hf'] at he
  have he' := congrArg mx he
  simp only [mx_add, mx_mul] at he'
  exact eq_sub_of_add_eq (by simpa only [add_comm] using he')

private theorem gauge_skew {n r : ℕ} {f : RealCoord n → Mat r} {A : ConnForm n r}
    (hU : ∀ p, IsUnitary (f p)) (hf : Differentiable ℝ f) (hA : IsUnitaryConn A) :
    IsUnitaryConn (gaugeAct f A) := by
  intro p v
  have hconst : (fun q => matMul (adj (f q)) (f q)) = fun _ => matId r :=
    funext (fun q => (hU q).1)
  have he := congrArg (fun F : RealCoord n → Mat r => fderiv ℝ F p v) hconst
  have hdf : DifferentiableAt ℝ (fun q => adj (f q)) p := (adj.differentiable.comp hf) p
  rw [dmul hdf (hf p), dadj hf, fderiv_fun_const] at he
  have he' := congrArg mx he
  simp only [mx_add, mx_mul, mx_adj] at he'
  change _ = (0 : SqMat r) at he'
  have hneg := eq_neg_iff_add_eq_zero.mpr he'
  have hs : star (mx (A p v)) = -mx (A p v) := congrArg mx (hA p v)
  change adj (gaugeAct f A p v) = -gaugeAct f A p v
  apply mx_inj
  simp only [gauge_eval, mx_neg, mx_adj, mx_add, mx_mul, star_add, star_mul, hs,
    star_star, hneg]
  noncomm_ring

private theorem gauge_curv {n r : ℕ} {f : RealCoord n → Mat r} {A : ConnForm n r}
    (hU : ∀ p, IsUnitary (f p)) (hf2 : ContDiff ℝ 2 f) (hA : Differentiable ℝ A)
    (p u v : RealCoord n) :
    curvature (gaugeAct f A) p u v =
      matMul (matMul (adj (f p)) (curvature A p u v)) (f p) := by
  have hf := hf2.differentiable (by norm_num)
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have hsym : fderiv ℝ (fderiv ℝ f) p u v = fderiv ℝ (fderiv ℝ f) p v u := by
    exact second_derivative_symmetric (fun q => (hf q).hasFDerivAt) (hf' p).hasFDerivAt u v
  have hu := congrArg mx (gauge_mul (A := A) hU p u)
  have hv := congrArg mx (gauge_mul (A := A) hU p v)
  simp only [mx_mul, mx_add] at hu hv
  have he : mx (f p) * mx (curvature (gaugeAct f A) p u v) =
      mx (curvature A p u v) * mx (f p) := by
    simp only [curvature, mx_sub, mx_add, mx_mul, mul_sub, mul_add, ← mul_assoc]
    rw [gauge_deriv_mul hU hf hf' hA p u v, gauge_deriv_mul hU hf hf' hA p v u,
      hu, hv, hsym]
    simp only [add_mul, mul_assoc, hu, hv]
    noncomm_ring
  apply mx_inj
  have hs := congrArg (fun X : SqMat r => star (mx (f p)) * X) he
  simpa only [← mul_assoc, (unit_mx hU p).1, one_mul, mx_mul, mx_adj] using hs


private theorem mx_smul {r : ℕ} {R : Type*} [SMul R ℂ] (c : R) (X : Mat r) :
    mx (c • X) = c • mx X := rfl

private theorem gauge_proj {n r : ℕ} (f : RealCoord n → Mat r) (A : ConnForm n r)
    (p v : RealCoord n) :
    conn01 (gaugeAct f A) p v =
      matMul (matMul (matConjTranspose (f p)) (conn01 A p v)) (f p) +
      matMul (matConjTranspose (f p)) (form01 (fderiv ℝ f p) v) := by
  apply mx_inj
  simp only [conn01, form01_eval, gauge_eval, ← adj_apply, mx_smul, mx_add, mx_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, smul_add]
  abel

private theorem gauge_integrable {n r : ℕ} {f : RealCoord n → Mat r} {A : ConnForm n r}
    (hU : ∀ p, IsUnitary (f p)) (hf : ContDiff ℝ 2 f) (hA : Differentiable ℝ A)
    (hi : IsIntegrableConn A) : IsIntegrableConn (gaugeAct f A) := by
  intro p u v
  apply mx_inj
  have he := congrArg (fun X : Mat r => mx (matMul (matMul (adj (f p)) X) (f p))) (hi p u v)
  simp only [curvature02, gauge_curv hU hf hA, mx_mul, mx_smul, mx_add, mx_sub, mx_zero,
    Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_sub, sub_mul, mul_zero,
    zero_mul] at he ⊢
  exact he

private theorem complex_eval {n r : ℕ} (R S : ConnForm n r) (p v : RealCoord n) :
    complexifiedFormEval R S p v = R p v + Complex.I • S p v := rfl

private theorem part6 {n r : ℕ} {R S : ConnForm n r} (hR : IsUnitaryConn R)
    (hS : IsUnitaryConn S) :
    IsUnitaryConn (complexifiedFormEval R S) ↔ ∀ p v, S p v = 0 := by
  have he (p v : RealCoord n) :
      adj (complexifiedFormEval R S p v) = -R p v + Complex.I • S p v := by
    have hr : adj (R p v) = -R p v := hR p v
    have hs : adj (S p v) = -S p v := hS p v
    rw [complex_eval, map_add, adj_I, hr, hs, smul_neg, neg_neg]
  constructor
  · intro h p v
    have h' : adj (complexifiedFormEval R S p v) = -complexifiedFormEval R S p v := h p v
    rw [he, complex_eval] at h'
    have hz : (2 : ℝ) • (Complex.I • S p v) = 0 := by
      rw [two_smul]
      calc
        _ = R p v + (-R p v + Complex.I • S p v) + Complex.I • S p v := by abel
        _ = 0 := by rw [h']; abel
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_left
      Complex.I_ne_zero
  · intro h p v
    change adj (complexifiedFormEval R S p v) = -complexifiedFormEval R S p v
    rw [he, complex_eval, h, smul_zero, add_zero, add_zero]

private theorem frob_nonneg {r : ℕ} (X : Mat r) : 0 ≤ frobNormSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem part7 (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ R S : ConnForm n r,
      IsUnitaryConn R ∧ IsUnitaryConn S ∧
      (∀ p v, R p v = 0) ∧
      (∀ p, 0 < formNormSq (complexifiedFormEval R S p)) ∧
      ¬ IsUnitaryConn (complexifiedFormEval R S) := by
  let j : Fin n := ⟨0, hn⟩
  let a : Fin r := ⟨0, hr⟩
  let L : RealCoord n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
  let R : ConnForm n r := 0
  let S : ConnForm n r := fun _ => L.smulRight (Complex.I • matId r)
  have hR : IsUnitaryConn R := by
    intro p v
    change adj (0 : Mat r) = -0
    simp
  have hId : adj (matId r) = matId r := by
    apply mx_inj
    simp only [mx_adj, mx_id, star_one]
  have hS : IsUnitaryConn S := by
    intro p v
    change adj (L v • (Complex.I • matId r)) = -(L v • (Complex.I • matId r))
    rw [map_smul, adj_I, hId, smul_neg]
  let e : Fin n ⊕ Fin n := Sum.inl j
  let v := stdBasisVec n e
  have hL : L v = 1 := by simp [L, v, e, stdBasisVec]
  have hs (p : RealCoord n) : S p v = Complex.I • matId r := by
    change L v • (Complex.I • matId r) = _
    rw [hL, one_smul]
  have hs' (p : RealCoord n) : S p v a a = Complex.I := by
    simp [hs, matId]
  have hx (p : RealCoord n) : complexifiedFormEval R S p v a a = -1 := by
    rw [complex_eval]
    change 0 + Complex.I * (S p v a a) = -1
    rw [zero_add, hs' p, Complex.I_mul_I]
  refine ⟨R, S, hR, hS, fun _ _ => rfl, ?_, ?_⟩
  · intro p
    let B := complexifiedFormEval R S p
    have h₁ : Complex.normSq (B v a a) ≤ ∑ b : Fin r, Complex.normSq (B v a b) :=
      Finset.single_le_sum (fun b _ => Complex.normSq_nonneg (B v a b)) (Finset.mem_univ a)
    have h₂ : (∑ b : Fin r, Complex.normSq (B v a b)) ≤ frobNormSq (B v) :=
      Finset.single_le_sum (fun c _ => Finset.sum_nonneg
        (fun b _ => Complex.normSq_nonneg (B v c b))) (Finset.mem_univ a)
    have h₃ : frobNormSq (B v) ≤ formNormSq B :=
      Finset.single_le_sum (fun t _ => frob_nonneg (B (stdBasisVec n t))) (Finset.mem_univ e)
    have hp : 0 < Complex.normSq (B v a a) := by change 0 < Complex.normSq _; rw [hx]; norm_num
    exact hp.trans_le (h₁.trans (h₂.trans h₃))
  · intro h
    have he := congrArg (fun X : Mat r => X a a) ((part6 hR hS).mp h 0 v)
    exact Complex.I_ne_zero ((hs' 0).symm.trans he)

end

end OMA.S_mo_152833.SolutionAux

open OMA.S_mo_152833.SolutionAux in
theorem OMA.solution : type_of% @OMA.S_mo_152833.main := by
  refine ⟨part1, fun _ _ C hC => recover C hC, fun _ _ _ _ hA hd => part3 hA hd,
    fun _ _ _ hA hd => part4 hA hd, ?_, fun _ _ _ _ hR hS => part6 hR hS, part7⟩
  intro n r f A hU hf hA hd
  exact ⟨gauge_skew hU (hf.differentiable (by norm_num)) hA, gauge_proj f A,
    gauge_curv hU hf hd, gauge_integrable hU hf hd⟩
