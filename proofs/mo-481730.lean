import OMAStatements.S_mo_481730
import Mathlib
open OMA.S_mo_481730 NormedSpace
open scoped RealInnerProductSpace
namespace Aux481
noncomputable section
section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
lemma radial (X : A) : (fderiv ℝ (exp : A → A)) X X = X * exp X := by
  have h := (exp_analytic (𝕂 := ℝ) ((1 : ℝ) • X)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).smul_const X)
  simpa using h.unique (hasDerivAt_exp_smul_const' X 1)

lemma second (X Y : A) :
    fderiv ℝ (fderiv ℝ (exp : A → A)) X X Y + (fderiv ℝ (exp : A → A)) X Y = Y * exp X + X * (fderiv ℝ (exp : A → A)) X Y := by
  have h : ContDiffAt ℝ 2 (exp : A → A) X := (exp_analytic X).contDiffAt
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have p := d.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) X)
  have q := (hasFDerivAt_id (𝕜 := ℝ) X).mul' ((exp_analytic (𝕂 := ℝ) X).differentiableAt.hasFDerivAt)
  simp only [id, radial] at p q
  rw [h.isSymmSndFDerivAt (by norm_num) X Y]
  simpa [add_comm] using DFunLike.congr_fun (p.unique q) Y

lemma constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0

lemma cancel (X : A) : exp X * exp (-X) = 1 := by
  let :=  NormedAlgebra.restrictScalars ℚ ℝ A
  rw [← exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel, exp_zero]

lemma conjug (X Y : A) (t : ℝ) :
    exp (t • (-adCLM X)) Y = exp (t • (-X)) * Y * exp (t • X) := by
  let f := fun u : ℝ => exp (u • X) * exp (u • (-adCLM X)) Y * exp (u • (-X))
  have h : ∀ u, HasDerivAt f 0 u := by
    intro u
    have d := (hasDerivAt_exp_smul_const' (-adCLM X) u).clm_apply (hasDerivAt_const u Y)
    convert ((hasDerivAt_exp_smul_const X u).mul d).mul
      (hasDerivAt_exp_smul_const' (-X) u) using 1
    · rfl
    simp only [map_zero, add_zero, Pi.mul_apply]
    have ax (B : A →L[ℝ] A) : (-adCLM X * B) Y = -(X * B Y - B Y * X) := rfl
    rw [ax]
    noncomm_ring
  have e := constant h t
  simp [f] at e
  have b : exp (-(t • X)) * exp (t • X) = 1 := by simpa using cancel (-(t • X))
  simp only [smul_neg]
  conv_rhs => rw [← e, ← mul_assoc, ← mul_assoc, b, one_mul, mul_assoc, b, mul_one]

end
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def prim (T : E →L[ℝ] E) (t : ℝ) :=
  ∑' n : ℕ, (t^(n+1) / (n+1).factorial : ℝ) • T^n

lemma dp (T : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (prim T) (exp (t • T)) t := by
  rcases subsingleton_or_nontrivial E with h|h
  · have a : prim T = fun _ => (0 : E →L[ℝ] E) := Subsingleton.elim _ _
    rw [a, Subsingleton.elim (exp (t • T)) 0]
    exact hasDerivAt_const _ _
  let R := |t| + 1
  have hr : 0 < R := by unfold R; positivity
  have e := expSeries_hasSum_exp (𝕂 := ℝ) (t • T)
  simp only [expSeries_apply_eq, smul_pow, smul_smul, ← div_eq_inv_mul] at e
  rw [← e.tsum_eq]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n (x : ℝ) =>
    (x^(n+1) / (n+1).factorial : ℝ) • T^n)
    (g' := fun n (x : ℝ) => (x^n / n.factorial : ℝ) • T^n)
    (Real.summable_pow_div_factorial (R * ‖T‖)) isOpen_Ioo
    (isPreconnected_Ioo (a := -R) (b := R)) ?_ ?_ (y₀ := 0) (by constructor <;> linarith)
    (by simp) (by rw [Set.mem_Ioo, ← abs_lt]; unfold R; linarith)
  · intro n x _
    convert (((hasDerivAt_id' x).pow (n+1)).div_const ((n+1).factorial : ℝ)).smul_const (T^n) using 1
    all_goals simp [Nat.factorial_succ]
    field_simp
  · intro n x hx
    have le := (abs_lt.mpr hx).le
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, mul_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) le n)
      (norm_pow_le _ _) (norm_nonneg _) (by positivity)) (by positivity)
end

lemma np {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) (n : ℕ) :
    (-T)^n = (-1 : ℝ)^n • T^n := by rw [← smul_pow, neg_one_smul]

lemma duhamel {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] (X : A) :
    HasFDerivAt (exp : A → A) ((leftMulCLM (exp X)).comp (dexpSeries (adCLM X))) X := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let D := fderiv ℝ (exp : A → A)
  suffices D X = (leftMulCLM (exp X)).comp (dexpSeries (adCLM X)) by
    rw [← this]
    exact (exp_analytic X).differentiableAt.hasFDerivAt
  ext Y
  let f := fun u : ℝ => exp (u • (-X)) * D (u • X) (u • Y) - prim (-adCLM X) u Y
  have h : ∀ u, HasDerivAt f 0 u := by
    intro u
    have d : ContDiffAt ℝ 2 (exp : A → A) (u • X) := (exp_analytic _).contDiffAt
    have p : HasDerivAt (fun t : ℝ => D (t • X)) (fderiv ℝ D (u • X) X) u := by
      simpa [D, Function.comp_def] using! ((d.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id' u).smul_const X)
    have q : HasDerivAt (fun t : ℝ => t • Y) Y u := by simpa using (hasDerivAt_id' u).smul_const Y
    convert ((hasDerivAt_exp_smul_const (-X) u).mul (p.clm_apply q)).sub
      ((dp (-adCLM X) u).clm_apply (hasDerivAt_const u Y)) using 1
    all_goals try rfl
    have s := second (u • X) Y
    change fderiv ℝ D (u • X) (u • X) Y + D (u • X) Y = _ at s
    rw [map_smul, ContinuousLinearMap.smul_apply, Algebra.smul_mul_assoc] at s
    rw [map_smul (fderiv ℝ D _ X), s, map_zero, add_zero, conjug, map_smul, ← Algebra.mul_smul_comm]
    unfold D
    noncomm_ring
    simp
  have e := constant h 1
  simp [f, prim] at e
  change D X Y = exp X * dexpSeries (adCLM X) Y
  unfold dexpSeries
  simp only [np, smul_smul, ← div_eq_inv_mul] at e
  rw [← sub_eq_zero.mp e, ← mul_assoc, cancel, one_mul]

def b (r : ℝ) := if r = 0 then (1:ℝ)/2 else (1 - Real.cos r)/r^2

lemma trig (r : ℝ) :
    HasSum (fun n : ℕ => (-r^2)^n / (2*n+1).factorial) (realSinc r) ∧
    HasSum (fun n : ℕ => (-r^2)^n / (2*n+2).factorial) (b r) ∧
    realSinc r ^ 2 + r^2 * b r ^ 2 = realSinc (r/2)^2 ∧
    2 * b r = realSinc (r/2)^2 := by
  by_cases h : r = 0
  · subst r
    simp [realSinc, b]
    constructor
    · convert hasSum_single (0 : ℕ) (f := fun n : ℕ => (0:ℝ)^n / (2*n+1).factorial)
        (fun n hn => by simp [zero_pow hn]) using 1
      norm_num
    · convert hasSum_single (0 : ℕ) (f := fun n : ℕ => (0:ℝ)^n / (2*n+2).factorial)
        (fun n hn => by simp [zero_pow hn]) using 1
      norm_num [Nat.factorial]
  have c := Real.hasSum_cos r
  have d := (hasSum_nat_add_iff (f := fun n : ℕ => (-1:ℝ)^n * r^(2*n) / (2*n).factorial)
    (g := Real.cos r - 1) 1).mpr (by simpa using c)
  simp only [realSinc, b, if_neg h, if_neg (div_ne_zero h (two_ne_zero : (2:ℝ) ≠ 0))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ((Real.hasSum_sin r).div_const r).congr_fun
    intro n
    rw [neg_eq_neg_one_mul (r^2), mul_pow, ← pow_mul, pow_succ]
    field_simp
  · rw [← neg_sub (Real.cos r) 1]
    apply (d.neg.div_const (r^2)).congr_fun
    intro n
    rw [Nat.mul_add, Nat.mul_one, pow_succ (-1:ℝ) n, pow_add r, neg_eq_neg_one_mul (r^2), mul_pow, ← pow_mul]
    field_simp
  all_goals
    have e := Real.sin_sq_add_cos_sq r
    have g := Real.cos_two_mul (r/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at g
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (r/2)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
lemma series (T : E →L[ℝ] E) (c : ℕ → ℝ)
    (h : ∀ n, |c n| ≤ 2 / n.factorial) :
    HasSum (fun n => c n • T^n) (∑' n, c n • T^n) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  rcases subsingleton_or_nontrivial E with h'|h'
  · have e : (fun n => c n • T^n) = 0 := Subsingleton.elim _ _
    rw [e]
    exact (summable_zero).hasSum
  apply Summable.hasSum
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial ‖T‖).mul_left 2)
  intro n
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (h n) (norm_pow_le T n) (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma ds (T : E →L[ℝ] E) :
    HasSum (fun n : ℕ => ((-1:ℝ)^n / (n+1).factorial) • T^n) (dexpSeries T) := by
  apply series
  intro n
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
  exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))

lemma es (T : E →L[ℝ] E) :
    HasSum (fun n : ℕ => ((2:ℝ) / (2*n+2).factorial) • T^n) (evenDexpSeries T) := by
  apply series
  intro n
  rw [abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast Nat.factorial_le (show n ≤ 2*n+2 by omega))

lemma adj (T : E →L[ℝ] E) (h : IsSkewAdjoint T) :
    LinearMap.adjoint (dexpSeries T).toLinearMap = (dexpSeries (-T)).toLinearMap := by
  ext x
  apply ext_inner_left ℝ
  intro y
  rw [LinearMap.adjoint_inner_right]
  have p (n : ℕ) (z : E) : ⟪(T^n) y, z⟫ = ⟪y, ((-T)^n) z⟫ := by
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ]
      change ⟪T ((T^n) y), z⟫ = ⟪y, ((-T)^n) (-(T z))⟫
      rw [h, ih, map_neg, inner_neg_right]
  have a := (ds T).map ((innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ E y)) (by fun_prop)
  have c := (ds (-T)).map ((innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ E x)) (by fun_prop)
  rw [real_inner_comm]
  apply a.unique
  apply c.congr_fun
  intro n
  have e := p n x
  rw [real_inner_comm] at e
  simp at e
  simp [e]

omit [FiniteDimensional ℝ E] in
lemma powers (T : E →L[ℝ] E) (x : E) (r : ℝ) (h : T (T x) = (-r^2) • x) (n : ℕ) :
    (T^(2*n)) x = (-r^2)^n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, pow_succ]
    change (T^(2*n)) (T (T x)) = _
    rw [h, map_smul, ih, smul_smul, mul_comm, pow_succ (-r^2) n]

lemma action (T : E →L[ℝ] E) (x : E) (r : ℝ) (h : T (T x) = (-r^2) • x) :
    dexpSeries T x = realSinc r • x + b r • (-T x) := by
  apply ((ds T).map (ContinuousLinearMap.apply ℝ E x) (by fun_prop)).unique
  apply HasSum.even_add_odd
  · apply ((trig r).1.smul_const x).congr_fun
    intro n
    simp [powers T x r h, Even.neg_one_pow (even_two_mul n), smul_smul, ← div_eq_inv_mul]
  · apply ((trig r).2.1.smul_const (-T x)).congr_fun
    intro n
    simp [pow_succ' T (2*n), powers T x r h, pow_succ (-1:ℝ) (2*n),
      Even.neg_one_pow (even_two_mul n), smul_smul, ← div_eq_inv_mul, neg_div, Nat.add_assoc]

def gram (T : E →L[ℝ] E) :=
  (dexpSeries T).toLinearMap.comp (LinearMap.adjoint (dexpSeries T).toLinearMap)

lemma act (T : E →L[ℝ] E) (ht : IsSkewAdjoint T) (x : E) (r : ℝ)
    (h : T (T x) = (-r^2) • x) :
    gram T x = realSinc (r/2)^2 • x ∧ evenDexpSeries (T^2) x = realSinc (r/2)^2 • x := by
  constructor
  · unfold gram
    rw [adj T ht]
    change dexpSeries T (dexpSeries (-T) x) = _
    rw [action (-T) x r (by simpa using h), ← (trig r).2.2.1]
    simp only [ContinuousLinearMap.neg_apply, neg_neg, map_add, map_smul,
      action T x r h, action T (T x) r (by rw [h, map_smul]), h]
    module
  · rw [← (trig r).2.2.2]
    apply ((es (T^2)).map (ContinuousLinearMap.apply ℝ E x) (by fun_prop)).unique
    apply (((trig r).2.1.mul_left 2).smul_const x).congr_fun
    intro n
    simp [← pow_mul, powers T x r h, smul_smul, div_mul_eq_mul_div, mul_div_assoc]

def S (T : E →L[ℝ] E) := -(T^2).toLinearMap

omit [FiniteDimensional ℝ E] in
lemma symm (T : E →L[ℝ] E) (h : IsSkewAdjoint T) : (S T).IsSymmetric := by
  intro x y
  change ⟪-(T (T x)), y⟫ = ⟪x, -(T (T y))⟫
  rw [inner_neg_left, inner_neg_right, h, h, neg_neg]

lemma spectral (T : E →L[ℝ] E) (h : IsSkewAdjoint T)
    {d : ℕ} (hd : Module.finrank ℝ E = d) :
    gram T = (evenDexpSeries (T^2)).toLinearMap ∧
    (∀ i, 0 ≤ (symm T h).eigenvalues hd i) ∧
    linearJacobian (dexpSeries T).toLinearMap =
      ∏ i, |realSinc (Real.sqrt ((symm T h).eigenvalues hd i) / 2)| := by
  let B := (symm T h).eigenvectorBasis hd
  let l := (symm T h).eigenvalues hd
  have e (i : Fin d) : -(T (T (B i))) = l i • B i := (symm T h).apply_eigenvectorBasis hd i
  have p (i : Fin d) : 0 ≤ l i := by
    have q := congrArg (fun z => ⟪z, B i⟫) (e i)
    simp only [inner_neg_left, h (T _), neg_neg, real_inner_smul_left, real_inner_self_eq_norm_sq,
      B.norm_eq_one, one_pow, mul_one] at q
    exact q ▸ sq_nonneg _
  let a := fun i => realSinc (Real.sqrt (l i) / 2)
  have f (i : Fin d) := act T h (B i) (Real.sqrt (l i)) (by
    rw [Real.sq_sqrt (p i), neg_smul, ← e, neg_neg])
  refine ⟨B.toBasis.ext (fun i => (f i).1.trans (f i).2.symm), p, ?_⟩
  have m : LinearMap.toMatrix B.toBasis B.toBasis (gram T) = Matrix.diagonal (fun i => a i ^ 2) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change B.toBasis.repr (gram T (B j)) i = _
    rw [(f j).1, map_smul]
    change (a j^2 • B.toBasis.repr (B.toBasis j)) i = _
    rw [Module.Basis.repr_self, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  change Real.sqrt (LinearMap.det (gram T)) = ∏ i, |a i|
  rw [← LinearMap.det_toMatrix B.toBasis, m, Matrix.det_diagonal, Real.sqrt_prod _ (by intros; positivity)]
  simp [Real.sqrt_sq_eq_abs]

lemma iso {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (L : E →ₗ[ℝ] E) :
    linearJacobian (U.toLinearEquiv.toLinearMap.comp L) = linearJacobian L := by
  have a : LinearMap.adjoint U.toLinearEquiv.toLinearMap = U.toLinearEquiv.symm.toLinearMap := by
    ext x
    apply ext_inner_left ℝ
    intro y
    rw [LinearMap.adjoint_inner_right]
    exact U.inner_map_eq_flip _ _
  unfold linearJacobian
  rw [LinearMap.adjoint_comp, a]
  exact congrArg Real.sqrt (LinearMap.det_conj (L.comp (LinearMap.adjoint L)) U.toLinearEquiv)

lemma rs (x : ℝ) : realSinc x = Real.sinc x := by
  by_cases h : x = 0
  · simp [realSinc, h]
  · simp [realSinc, h, Real.sinc_of_ne_zero h]

lemma roots {d : ℕ} {j : ℝ} (hj : 0 ≤ j) (hu : j ≤ 1) (hd : d ≤ 1 → j = 1) :
    ∃ (m : ℕ) (α : Fin m → ℝ), 2*m ≤ d ∧ (∀ r, 0 < α r) ∧
      j = ∏ r, realSinc (α r / 2)^2 ∧ j ≤ 1 ∧ ((∀ r, α r < 2 * Real.pi) → 0 < j) := by
  by_cases h : j = 1
  · exact ⟨0, fun _ => 1, by simp [h]⟩
  have a : 2 ≤ d := by by_contra! e; exact h (hd (by omega))
  have c : Continuous (fun x => Real.sinc x ^ 2) := Real.continuous_sinc.pow 2
  obtain ⟨x, ⟨hx, _⟩, ex⟩ := intermediate_value_Icc' Real.pi_pos.le c.continuousOn
    (show j ∈ Set.Icc (Real.sinc Real.pi ^ 2) (Real.sinc 0 ^ 2) by
      simpa [Real.sinc_of_ne_zero Real.pi_ne_zero] using And.intro hj hu)
  have p : 0 < x := hx.lt_of_ne (by rintro rfl; simp at ex; exact h ex.symm)
  refine ⟨1, fun _ => 2*x, by simpa, fun _ => by positivity, by simp [rs, ex], hu, ?_⟩
  intro l
  have q := Real.sin_pos_of_pos_of_lt_pi p (by linarith [l 0])
  change Real.sinc x ^ 2 = j at ex
  rw [← ex, Real.sinc_of_ne_zero p.ne']
  positivity

lemma small (T : E →L[ℝ] E) (h : IsSkewAdjoint T) (hd : Module.finrank ℝ E ≤ 1) :
    linearJacobian (dexpSeries T).toLinearMap = 1 := by
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hd
  have z (x : E) : T x = 0 := by
    obtain ⟨a,rfl⟩ := hv x
    rw [map_smul]
    have e : T v = 0 := by
      apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
      obtain ⟨b,hb⟩ := hv (T v)
      have q := h v v
      rw [real_inner_comm v] at q
      conv_lhs => rhs; rw [← hb]
      rw [real_inner_smul_right, show ⟪T v,v⟫ = 0 by rw [real_inner_comm]; linarith, mul_zero]
    rw [e, smul_zero]
  have e : gram T = LinearMap.id := by
    ext x
    simpa [realSinc] using (act T h x 0 (by simp [z])).1
  change Real.sqrt (LinearMap.det (gram T)) = _
  simp [e]

abbrev V := EuclideanSpace ℝ (Fin 3)

lemma skew (v : V) : IsSkewAdjoint (crossCLM v) := by
  intro x y
  simp [PiLp.inner_apply, Fin.sum_univ_succ, crossCLM]
  ring

lemma cube (v x : V) : crossCLM v (crossCLM v (crossCLM v x)) = (-‖v‖^2) • crossCLM v x := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_succ, crossCLM] <;> ring

lemma tr (v : V) : LinearMap.trace ℝ V (S (crossCLM v)) = 2 * ‖v‖^2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [Matrix.trace, LinearMap.toMatrix_apply, S, pow_two,
    Fin.sum_univ_succ, crossCLM, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  ring

lemma so (v : V) :
    linearJacobian (dexpSeries (crossCLM v)).toLinearMap = realSinc (‖v‖ / 2)^2 := by
  have hd : Module.finrank ℝ V = 3 := by simp [V]
  let T := crossCLM v
  let s := symm T (skew v)
  let l := s.eigenvalues hd
  have a (i : Fin 3) : l i = 0 ∨ l i = ‖v‖^2 := by
    let x := s.eigenvectorBasis hd i
    have e : -(T (T x)) = l i • x := s.apply_eigenvectorBasis hd i
    have nx : x ≠ 0 := (s.eigenvectorBasis hd).toBasis.ne_zero i
    by_cases z : T x = 0
    · left
      rw [z, map_zero, neg_zero] at e
      exact (smul_eq_zero.mp e.symm).resolve_right nx
    right
    have q := congrArg T e
    have c : T (T (T x)) = (-‖v‖^2) • T x := cube v x
    rw [map_neg, c, neg_smul, neg_neg, map_smul] at q
    exact (smul_left_injective ℝ z) q.symm
  have u : ∑ i, l i = 2 * ‖v‖^2 := (s.trace_eq_sum_eigenvalues hd).symm.trans (tr v)
  rw [(spectral T (skew v) hd).2.2]
  change ∏ i, |realSinc (Real.sqrt (l i) / 2)| = _
  rw [Fin.sum_univ_three] at u
  rw [Fin.prod_univ_three]
  rcases a 0 with h|h <;> rcases a 1 with k|k <;> rcases a 2 with m|m <;>
    rw [h,k,m] at u ⊢
  all_goals
    try
      have z : ‖v‖ = 0 := by nlinarith
      rw [z]
  all_goals simp [Real.sqrt_sq (norm_nonneg v), show realSinc 0 = 1 by simp [realSinc],
    ← sq, sq_abs]

end
end Aux481

open Aux481

theorem OMA.solution : type_of% @OMA.S_mo_481730.main := by
  refine ⟨fun _ _ _ _ => duhamel, fun _ _ _ _ _ _ _ _ => iso, ?_, fun v => ⟨skew v, so v⟩⟩
  intro E _ _ _ d hd T h
  obtain ⟨e, p, q⟩ := spectral T h hd
  refine ⟨symm T h, e, p, q, roots (Real.sqrt_nonneg _) ?_ ?_⟩
  · rw [q]
    apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
    intro i _
    rw [rs]
    exact Real.abs_sinc_le_one _
  · intro l
    exact small T h (hd.symm ▸ l)
