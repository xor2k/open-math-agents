import OMAStatements.S_mo_325617
import Mathlib

namespace OMA.P325617
open OMA.S_mo_325617
open scoped RealInnerProductSpace

section calc1
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}

theorem at_of_on {f : ℝ → ℝ → F} {n : WithTop ℕ∞}
    (h : ContDiffOn ℝ n (Function.uncurry f) (Set.univ ×ˢ Set.Ioo a b)) (u : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo a b) : ContDiffAt ℝ n (Function.uncurry f) (u, t) :=
  h.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨Set.mem_univ u, ht⟩)

theorem hdu (u t : ℝ) : HasDerivAt (fun x : ℝ => (x, t)) ((1 : ℝ), (0 : ℝ)) u :=
  (hasDerivAt_id u).prodMk (hasDerivAt_const u t)

theorem hdt (u t : ℝ) : HasDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t u).prodMk (hasDerivAt_id t)

theorem diff_t {f : ℝ → ℝ → F}
    (h : ContDiffOn ℝ 3 (Function.uncurry f) (Set.univ ×ˢ Set.Ioo a b)) (u : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo a b) : HasDerivAt (fun s => f u s) (deriv (fun s => f u s) t) t := by
  have h1 := ((at_of_on h u ht).differentiableAt (by norm_num)).hasFDerivAt
  exact (h1.comp_hasDerivAt t (hdt u t)).differentiableAt.hasDerivAt

theorem diff_u {f : ℝ → ℝ → F}
    (h : ContDiffOn ℝ 3 (Function.uncurry f) (Set.univ ×ˢ Set.Ioo a b)) (u : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo a b) : HasDerivAt (fun x => f x t) (deriv (fun x => f x t) u) u := by
  have h1 := ((at_of_on h u ht).differentiableAt (by norm_num)).hasFDerivAt
  exact (h1.comp_hasDerivAt u (hdu u t)).differentiableAt.hasDerivAt

theorem app {G : ℝ × ℝ → F} {D : ℝ × ℝ →L[ℝ] F} {c : ℝ → ℝ × ℝ} {c' : ℝ × ℝ} {x : ℝ}
    (h : HasFDerivAt G D (c x)) (hc : HasDerivAt c c' x) :
    HasDerivAt (fun y => G (c y)) (D c') x := h.comp_hasDerivAt x hc

theorem slice_d {G : ℝ × ℝ → (ℝ × ℝ →L[ℝ] F)} {D : ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] F)} {c : ℝ → ℝ × ℝ}
    {c' : ℝ × ℝ} {x : ℝ} (h : HasFDerivAt G D (c x)) (hc : HasDerivAt c c' x) (v : ℝ × ℝ) :
    HasDerivAt (fun y => G (c y) v) (D c' v) x := by
  have h1 : HasDerivAt (fun y => G (c y)) (D c') x := h.comp_hasDerivAt x hc
  have h2 := h1.clm_apply (hasDerivAt_const x v)
  simpa using h2

/-- Mixed partial derivatives agree. -/
theorem clairaut {f p q : ℝ → ℝ → F}
    (h : ContDiffOn ℝ 3 (Function.uncurry f) (Set.univ ×ˢ Set.Ioo a b))
    (hp : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x => f x t) (p u t) u)
    (hq : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => f u s) (q u t) t)
    (u : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo a b) {r : F} (hr : HasDerivAt (fun s => p u s) r t) :
    HasDerivAt (fun x => q x t) r u := by
  have hc := at_of_on h u ht
  have hfp : ∀ u, ∀ t ∈ Set.Ioo a b, p u t = fderiv ℝ (Function.uncurry f) (u, t) (1, 0) := by
    intro u t ht
    have h1 := ((at_of_on h u ht).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun x => f x t) (fderiv ℝ (Function.uncurry f) (u, t) (1, 0)) u :=
      app (c := fun x => (x, t)) h1 (hdu u t)
    exact (hp u t ht).unique h2
  have hfq : ∀ u, ∀ t ∈ Set.Ioo a b, q u t = fderiv ℝ (Function.uncurry f) (u, t) (0, 1) := by
    intro u t ht
    have h1 := ((at_of_on h u ht).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun s => f u s) (fderiv ℝ (Function.uncurry f) (u, t) (0, 1)) t :=
      app (c := fun s => (u, s)) h1 (hdt u t)
    exact (hq u t ht).unique h2
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry f)) (u, t) :=
    hc.fderiv_right (by norm_num)
  have h3 := (h2.differentiableAt (by norm_num)).hasFDerivAt
  have hsym : IsSymmSndFDerivAt ℝ (Function.uncurry f) (u, t) :=
    hc.isSymmSndFDerivAt (by simp; norm_num)
  have e1 : HasDerivAt (fun x => fderiv ℝ (Function.uncurry f) (x, t) (0, 1))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (u, t) (1, 0) (0, 1)) u :=
    slice_d (c := fun x => (x, t)) h3 (hdu u t) (0, 1)
  have e2 : HasDerivAt (fun s => fderiv ℝ (Function.uncurry f) (u, s) (1, 0))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (u, t) (0, 1) (1, 0)) t :=
    slice_d (c := fun s => (u, s)) h3 (hdt u t) (1, 0)
  have e3 : HasDerivAt (fun s => p u s)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (u, t) (0, 1) (1, 0)) t := by
    refine e2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hfp u s hs
  rw [hr.unique e3, hsym.eq (0, 1) (1, 0)]
  have : (fun x => q x t) = fun x => fderiv ℝ (Function.uncurry f) (x, t) (0, 1) :=
    funext fun x => hfq x t ht
  rw [this]; exact e1

end calc1

section main
variable {a b : ℝ} {γ T N B : ℝ → ℝ → E3} {g κ τ : ℝ → ℝ → ℝ}

theorem tab (h : IsFlow a b γ T N B g κ τ) (u : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    ⟪T u t, T u t⟫ = 1 ∧ ⟪N u t, N u t⟫ = 1 ∧ ⟪B u t, B u t⟫ = 1 ∧
    ⟪T u t, N u t⟫ = 0 ∧ ⟪N u t, T u t⟫ = 0 ∧ ⟪T u t, B u t⟫ = 0 ∧ ⟪B u t, T u t⟫ = 0 ∧
    ⟪N u t, B u t⟫ = 0 ∧ ⟪B u t, N u t⟫ = 0 := by
  have h1 := orthonormal_iff_ite.mp (h.frame u t ht)
  exact ⟨by simpa using h1 0 0, by simpa using h1 1 1, by simpa using h1 2 2,
    by simpa using h1 0 1, by simpa using h1 1 0, by simpa using h1 0 2, by simpa using h1 2 0,
    by simpa using h1 1 2, by simpa using h1 2 1⟩

/-- Expansion in the frame. -/
theorem expand (h : IsFlow a b γ T N B g κ τ) (u : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo a b) (v : E3) :
    v = ⟪T u t, v⟫ • T u t + ⟪N u t, v⟫ • N u t + ⟪B u t, v⟫ • B u t := by
  have ho := h.frame u t ht
  let e : Module.Basis (Fin 3) ℝ E3 := basisOfOrthonormalOfCardEqFinrank ho (by simp)
  have he : (e : Fin 3 → E3) = ![T u t, N u t, B u t] :=
    coe_basisOfOrthonormalOfCardEqFinrank ho (by simp)
  let o : OrthonormalBasis (Fin 3) ℝ E3 := e.toOrthonormalBasis (by rw [he]; exact ho)
  have hoe : (o : Fin 3 → E3) = ![T u t, N u t, B u t] := by
    rw [Module.Basis.coe_toOrthonormalBasis, he]
  have h1 := (o.sum_repr v).symm
  simp only [o.repr_apply_apply, hoe, Fin.sum_univ_three] at h1
  simpa using h1

/-- Derivative of a constant inner product. -/
theorem dconst {x y : ℝ → E3} {x' y' : E3} {t c : ℝ} (ht : t ∈ Set.Ioo a b)
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hc : ∀ s ∈ Set.Ioo a b, ⟪x s, y s⟫ = c) : ⟪x t, y'⟫ + ⟪x', y t⟫ = 0 := by
  have h1 := hx.inner ℝ hy
  have h2 : HasDerivAt (fun s => ⟪x s, y s⟫) 0 t := by
    refine (hasDerivAt_const t c).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hc s hs
  exact h1.unique h2

/-- All evolution equations of the frame that are needed. -/
theorem evol (h : IsFlow a b γ T N B g κ τ) (u : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s => g u s) (-(κ u t * (√(τ u t))⁻¹ * g u t)) t ∧
    HasDerivAt (fun s => τ u s) (2 * √(τ u t) * κ u t) t ∧
    ⟪deriv (fun s => N u s) t, B u t⟫ = 0 := by
  have hw : ∀ u, ∀ t ∈ Set.Ioo a b, 0 < √(τ u t) := fun u t ht => Real.sqrt_pos.mpr (h.τ_pos u t ht)
  have hsq : ∀ u, ∀ t ∈ Set.Ioo a b, √(τ u t) * √(τ u t) = τ u t := fun u t ht =>
    Real.mul_self_sqrt (h.τ_pos u t ht).le
  let Tt : ℝ → ℝ → E3 := fun u t => deriv (fun s => T u s) t
  let Nt : ℝ → ℝ → E3 := fun u t => deriv (fun s => N u s) t
  let Bt : ℝ → ℝ → E3 := fun u t => deriv (fun s => B u s) t
  let gt : ℝ → ℝ → ℝ := fun u t => deriv (fun s => g u s) t
  have hT : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => T u s) (Tt u t) t :=
    fun u t ht => diff_t h.smooth_T u ht
  have hN : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => N u s) (Nt u t) t :=
    fun u t ht => diff_t h.smooth_N u ht
  have hB : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => B u s) (Bt u t) t :=
    fun u t ht => diff_t h.smooth_B u ht
  have hg : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => g u s) (gt u t) t :=
    fun u t ht => diff_t h.smooth_g u ht
  -- derivative of sqrt tau in u
  let σ : ℝ → ℝ := fun x => deriv (fun y => τ y t) x / (2 * √(τ x t))
  have hσ : ∀ u, HasDerivAt (fun x => √(τ x t)) (σ u) u := fun u =>
    (diff_u h.smooth_τ u ht).sqrt (h.τ_pos u t ht).ne'
  -- first commutation, for the position vector
  have E1 : ∀ u, g u t • Tt u t + gt u t • T u t
      = (√(τ u t))⁻¹ • (g u t • (-(κ u t) • T u t + τ u t • B u t))
        + (-(σ u) / √(τ u t) ^ 2) • N u t := by
    intro u
    have h1 := (hg u t ht).smul (hT u t ht)
    have h2 := clairaut h.smooth_γ h.deriv_γ h.flow u ht h1
    have h3 := ((hσ u).inv (hw u t ht).ne').smul (h.deriv_N u t ht)
    exact h2.unique h3
  have T0 : ∀ u, ⟪T u t, Tt u t⟫ = 0 := by
    intro u
    have h1 := dconst ht (hT u t ht) (hT u t ht) (fun s hs => (tab h u hs).1)
    rw [real_inner_comm (T u t) (Tt u t)] at h1
    linarith
  have TB : ∀ u, ⟪Tt u t, B u t⟫ = √(τ u t) := by
    intro u
    obtain ⟨-, -, t3, -, -, t6, -, t8, -⟩ := tab h u ht
    have h1 := congrArg (fun v => ⟪v, B u t⟫) (E1 u)
    simp only [inner_add_left, real_inner_smul_left, t3, t6, t8] at h1
    have hgp := h.g_pos u t ht
    have hwp := hw u t ht
    have h2 : (√(τ u t))⁻¹ * τ u t = √(τ u t) := by
      rw [inv_mul_eq_iff_eq_mul₀ hwp.ne', hsq u t ht]
    refine mul_left_cancel₀ hgp.ne' ?_
    linear_combination h1 + g u t * h2
  have TN : ∀ u, g u t * ⟪Tt u t, N u t⟫ = -(σ u) / √(τ u t) ^ 2 := by
    intro u
    obtain ⟨-, t2, -, t4, -, -, -, -, t9⟩ := tab h u ht
    have h1 := congrArg (fun v => ⟪v, N u t⟫) (E1 u)
    simp only [inner_add_left, real_inner_smul_left, t2, t4, t9] at h1
    linarith
  have G1 : ∀ u, gt u t = -(κ u t * (√(τ u t))⁻¹ * g u t) := by
    intro u
    obtain ⟨t1, -, -, t4, -, t6, -, -, -⟩ := tab h u ht
    have h1 := congrArg (fun v => ⟪T u t, v⟫) (E1 u)
    simp only [inner_add_right, real_inner_smul_right, t1, t4, t6, T0 u] at h1
    linarith
  -- second commutation, for the tangent
  have NB : ∀ u, ⟪Nt u t, B u t⟫ = 0 := by
    intro u
    have hgk : HasDerivAt (fun s => g u s * κ u s)
        (gt u t * κ u t + g u t * deriv (fun s => κ u s) t) t :=
      (hg u t ht).mul (diff_t h.smooth_κ u ht)
    have h1 := hgk.smul (hN u t ht)
    have h2 := clairaut h.smooth_T h.deriv_T hT u ht h1
    have h3 := h2.inner ℝ (h.deriv_B u t ht)
    have h4 : (fun x => ⟪Tt x t, B x t⟫) = fun x => √(τ x t) := funext TB
    rw [h4] at h3
    have h5 := h3.unique (hσ u)
    obtain ⟨-, -, -, -, -, -, -, t8, -⟩ := tab h u ht
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, t8] at h5
    have h6 := TN u
    have h7 := hsq u t ht
    have hwp := hw u t ht
    have h8 : g u t * ⟪Tt u t, N u t⟫ * τ u t = -(σ u) := by
      rw [h6, sq, h7]; exact div_mul_cancel₀ _ (h.τ_pos u t ht).ne'
    have h9 : g u t * κ u t * ⟪Nt u t, B u t⟫ = 0 := by nlinarith [h5, h8]
    have := mul_pos (h.g_pos u t ht) (h.κ_pos u t ht)
    exact (mul_eq_zero.mp h9).resolve_left this.ne'
  refine ⟨by rw [← G1]; exact hg u t ht, ?_, NB u⟩
  -- third commutation, for the binormal
  have hBt : ∀ u, ⟪T u t, Bt u t⟫ = -√(τ u t) := by
    intro u
    have h1 := dconst ht (hT u t ht) (hB u t ht) (fun s hs => (tab h u hs).2.2.2.2.2.1)
    rw [TB u] at h1; linarith
  have hBN : ∀ u, ⟪N u t, Bt u t⟫ = 0 := by
    intro u
    have h1 := dconst ht (hN u t ht) (hB u t ht) (fun s hs => (tab h u hs).2.2.2.2.2.2.2.1)
    rw [NB u] at h1; linarith
  let τt := deriv (fun s => τ u s) t
  have hτ : HasDerivAt (fun s => τ u s) τt t := diff_t h.smooth_τ u ht
  have h1 := (((hg u t ht).mul hτ).neg).smul (hN u t ht)
  have h2 := clairaut h.smooth_B h.deriv_B hB u ht h1
  -- differentiate the inner product with N, which vanishes identically
  have hBB : ⟪B u t, Bt u t⟫ = 0 := by
    have := dconst ht (hB u t ht) (hB u t ht) (fun s hs => (tab h u hs).2.2.1)
    rw [real_inner_comm (B u t) (Bt u t)] at this
    linarith
  have hNNt : ⟪N u t, Nt u t⟫ = 0 := by
    have := dconst ht (hN u t ht) (hN u t ht) (fun s hs => (tab h u hs).2.1)
    rw [real_inner_comm (N u t) (Nt u t)] at this
    linarith
  have h3 := (h.deriv_N u t ht).inner ℝ h2
  have h4 : (fun x => ⟪N x t, Bt x t⟫) = fun _ => (0 : ℝ) := funext hBN
  rw [h4] at h3
  have h5 := h3.unique (hasDerivAt_const u (0 : ℝ))
  obtain ⟨-, t2, -, -, -, -, -, -, -⟩ := tab h u ht
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, t2,
    hNNt, hBt u, hBB] at h5
  have h6 : (√(τ u t))⁻¹ * τ u t = √(τ u t) := by
    rw [inv_mul_eq_iff_eq_mul₀ (hw u t ht).ne', hsq u t ht]
  have h7 : τt = 2 * √(τ u t) * κ u t := by
    refine mul_left_cancel₀ (h.g_pos u t ht).ne' ?_
    have h8 := G1 u
    rw [h8] at h5
    linear_combination (-1 : ℝ) * h5 + κ u t * g u t * h6
  rw [← h7]; exact hτ

end main

section example1

theorem vec_deriv {a b c : ℝ → ℝ} {a' b' c' x : ℝ} (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x)
    (hc : HasDerivAt c c' x) : HasDerivAt (fun y => (!₂[a y, b y, c y] : E3)) !₂[a', b', c'] x := by
  have h1 : HasDerivAt (fun y => (![a y, b y, c y] : Fin 3 → ℝ)) ![a', b', c'] x := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact ha
    · exact hb
    · exact hc
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h1

theorem vec_smooth {a b c : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b)
    (hc : ContDiff ℝ 3 c) : ContDiff ℝ 3 (fun y => (!₂[a y, b y, c y] : E3)) := by
  rw [contDiff_euclidean]
  intro i; fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem vec_inner (a b c a' b' c' : ℝ) :
    ⟪(!₂[a, b, c] : E3), !₂[a', b', c']⟫ = a * a' + b * b' + c * c' := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem vec_smul (r a b c : ℝ) : r • (!₂[a, b, c] : E3) = !₂[r * a, r * b, r * c] := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp

theorem vec_add (a b c a' b' c' : ℝ) :
    (!₂[a, b, c] : E3) + !₂[a', b', c'] = !₂[a + a', b + b', c + c'] := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp

theorem vec_eq {a b c a' b' c' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    (!₂[a, b, c] : E3) = !₂[a', b', c'] := by rw [h1, h2, h3]

theorem ortho3 {a b c : E3} (h11 : ⟪a, a⟫ = 1) (h22 : ⟪b, b⟫ = 1) (h33 : ⟪c, c⟫ = 1)
    (h12 : ⟪a, b⟫ = 0) (h13 : ⟪a, c⟫ = 0) (h23 : ⟪b, c⟫ = 0) : Orthonormal ℝ ![a, b, c] := by
  have h21 : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪c, a⟫ = 0 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪c, b⟫ = 0 := by rw [real_inner_comm]; exact h23
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · exact h11
  · exact h12
  · exact h13
  · exact h21
  · exact h22
  · exact h23
  · exact h31
  · exact h32
  · exact h33

theorem helicoid : IsFlow (-1) 0
    (fun u t => !₂[Real.sinh (-t) * Real.cos u, Real.sinh (-t) * Real.sin u, u])
    (fun u t => !₂[-(Real.sinh (-t) * Real.sin u / Real.cosh t),
      Real.sinh (-t) * Real.cos u / Real.cosh t, 1 / Real.cosh t])
    (fun u _ => !₂[-Real.cos u, -Real.sin u, 0])
    (fun u t => !₂[Real.sin u / Real.cosh t, -(Real.cos u / Real.cosh t),
      Real.sinh (-t) / Real.cosh t])
    (fun _ t => Real.cosh t) (fun _ t => Real.sinh (-t) / Real.cosh t ^ 2)
    (fun _ t => 1 / Real.cosh t ^ 2) := by
  have hc : ∀ t, Real.cosh t ≠ 0 := fun t => (Real.cosh_pos t).ne'
  have hcs : ∀ t, Real.cosh t ^ 2 = Real.sinh (-t) ^ 2 + 1 := by
    intro t; rw [Real.sinh_neg, Real.cosh_sq]; ring
  have hsc : ∀ u, Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := fun u => Real.sin_sq u
  have c1 : ContDiff ℝ 3 (fun p : ℝ × ℝ => Real.cosh p.2) := Real.contDiff_cosh.comp contDiff_snd
  have c2 : ContDiff ℝ 3 (fun p : ℝ × ℝ => Real.sinh (-p.2)) :=
    Real.contDiff_sinh.comp contDiff_snd.neg
  have c3 : ContDiff ℝ 3 (fun p : ℝ × ℝ => Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
  have c4 : ContDiff ℝ 3 (fun p : ℝ × ℝ => Real.sin p.1) := Real.contDiff_sin.comp contDiff_fst
  have hc2 : ∀ p : ℝ × ℝ, Real.cosh p.2 ≠ 0 := fun p => hc p.2
  refine
    { smooth_γ := (vec_smooth (c2.mul c3) (c2.mul c4) contDiff_fst).contDiffOn
      smooth_T := (vec_smooth ((c2.mul c4).div c1 hc2).neg ((c2.mul c3).div c1 hc2)
        (contDiff_const.div c1 hc2)).contDiffOn
      smooth_N := (vec_smooth c3.neg c4.neg contDiff_const).contDiffOn
      smooth_B := (vec_smooth (c4.div c1 hc2) (c3.div c1 hc2).neg (c2.div c1 hc2)).contDiffOn
      smooth_g := c1.contDiffOn
      smooth_κ := (c2.div (c1.pow 2) fun p => pow_ne_zero 2 (hc2 p)).contDiffOn
      smooth_τ := (contDiff_const.div (c1.pow 2) fun p => pow_ne_zero 2 (hc2 p)).contDiffOn
      frame := ?_
      g_pos := fun u t _ => Real.cosh_pos t
      κ_pos := ?_
      τ_pos := fun u t _ => by have := Real.cosh_pos t; positivity
      deriv_γ := ?_
      deriv_T := ?_
      deriv_N := ?_
      deriv_B := ?_
      flow := ?_ }
  · intro u t _
    have hS : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    have h1 := hcs t
    have hq : (Real.cosh t)⁻¹ * Real.cosh t = 1 := inv_mul_cancel₀ (hc t)
    simp only [div_eq_mul_inv]
    apply ortho3 <;> rw [vec_inner]
    · linear_combination ((Real.cosh t)⁻¹ ^ 2 * Real.sinh (-t) ^ 2) * hS - (Real.cosh t)⁻¹ ^ 2 * h1
        + ((Real.cosh t)⁻¹ * Real.cosh t + 1) * hq
    · linear_combination hS
    · linear_combination ((Real.cosh t)⁻¹ ^ 2) * hS - (Real.cosh t)⁻¹ ^ 2 * h1
        + ((Real.cosh t)⁻¹ * Real.cosh t + 1) * hq
    · ring
    · linear_combination (-Real.sinh (-t) * (Real.cosh t)⁻¹ ^ 2) * hS
    · ring
  · intro u t ht
    have h1 : 0 < Real.sinh (-t) := Real.sinh_pos_iff.mpr (by linarith [ht.2])
    have := Real.cosh_pos t
    positivity
  · intro u t _
    have h := hc t
    have h1 := vec_deriv ((Real.hasDerivAt_cos u).const_mul (Real.sinh (-t)))
      ((Real.hasDerivAt_sin u).const_mul (Real.sinh (-t))) (hasDerivAt_id u)
    refine HasDerivAt.congr_deriv h1 (Eq.symm ?_)
    rw [vec_smul]
    refine vec_eq ?_ ?_ ?_ <;> field_simp <;> ring
  · intro u t _
    have h := hc t
    have h1 := vec_deriv (((Real.hasDerivAt_sin u).const_mul (Real.sinh (-t))).div_const
        (Real.cosh t)).neg (((Real.hasDerivAt_cos u).const_mul (Real.sinh (-t))).div_const
        (Real.cosh t)) (hasDerivAt_const u (1 / Real.cosh t))
    refine HasDerivAt.congr_deriv h1 (Eq.symm ?_)
    rw [vec_smul]
    refine vec_eq ?_ ?_ ?_ <;> field_simp <;> ring
  · intro u t _
    have h := hc t
    have h0 := hcs t
    have h1 := vec_deriv (Real.hasDerivAt_cos u).neg (Real.hasDerivAt_sin u).neg
      (hasDerivAt_const u (0 : ℝ))
    refine HasDerivAt.congr_deriv h1 (Eq.symm ?_)
    have hq : (Real.cosh t)⁻¹ * Real.cosh t = 1 := inv_mul_cancel₀ h
    simp only [div_eq_mul_inv, vec_smul, vec_add]
    refine vec_eq ?_ ?_ ?_
    · linear_combination (-Real.sin u * (Real.cosh t)⁻¹ ^ 2 * (Real.cosh t)⁻¹ * Real.cosh t) * h0
        + Real.sin u * ((Real.cosh t)⁻¹ ^ 2 * Real.cosh t ^ 2 + (Real.cosh t)⁻¹ * Real.cosh t + 1) * hq
    · linear_combination (Real.cos u * (Real.cosh t)⁻¹ ^ 2 * (Real.cosh t)⁻¹ * Real.cosh t) * h0
        - Real.cos u * ((Real.cosh t)⁻¹ ^ 2 * Real.cosh t ^ 2 + (Real.cosh t)⁻¹ * Real.cosh t + 1) * hq
    · ring
  · intro u t _
    have h := hc t
    have h1 := vec_deriv ((Real.hasDerivAt_sin u).div_const (Real.cosh t))
      ((Real.hasDerivAt_cos u).div_const (Real.cosh t)).neg
      (hasDerivAt_const u (Real.sinh (-t) / Real.cosh t))
    refine HasDerivAt.congr_deriv h1 (Eq.symm ?_)
    rw [vec_smul]
    refine vec_eq ?_ ?_ ?_ <;> field_simp <;> ring
  · intro u t _
    have h := hc t
    have h2 : √(1 / Real.cosh t ^ 2) = 1 / Real.cosh t := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (Real.cosh_pos t).le]
    have h3 : HasDerivAt (fun s => Real.sinh (-s)) (-Real.cosh t) t := by
      have := (Real.hasDerivAt_sinh (-t)).comp t (hasDerivAt_neg t)
      simpa [Real.cosh_neg, Function.comp_def] using this
    have h1 := vec_deriv (h3.mul_const (Real.cos u)) (h3.mul_const (Real.sin u)) (hasDerivAt_const t u)
    refine HasDerivAt.congr_deriv h1 (Eq.symm ?_)
    rw [h2, vec_smul]
    refine vec_eq ?_ ?_ ?_ <;> simp

end example1

end OMA.P325617

open OMA.P325617 OMA.S_mo_325617 in
open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_325617.main := by
  refine ⟨?_, _, _, _, _, _, _, helicoid⟩
  intro a b γ T N B g κ τ h
  have hs : ∀ u, ∀ t ∈ Set.Ioo a b, 0 < √(τ u t) := fun u t ht => Real.sqrt_pos.mpr (h.τ_pos u t ht)
  have hsd : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => √(τ u s)) (κ u t) t := by
    intro u t ht
    have h1 := (evol h u ht).2.1.sqrt (h.τ_pos u t ht).ne'
    have h2 : 2 * √(τ u t) * κ u t / (2 * √(τ u t)) = κ u t := by
      have := (hs u t ht).ne'
      field_simp
    rwa [h2] at h1
  refine ⟨?_, fun u t ht => ⟨hsd u t ht, (evol h u ht).1⟩, ?_⟩
  · intro u t ht
    have eu : ∀ x, Xu γ x t = g x t • T x t := fun x => (h.deriv_γ x t ht).deriv
    have et : ∀ s ∈ Set.Ioo a b, Xt γ u s = (√(τ u s))⁻¹ • N u s := fun s hs => (h.flow u s hs).deriv
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := tab h u ht
    have hgp := h.g_pos u t ht
    have hsp := hs u t ht
    have hgram : 0 < gram γ u t := by
      unfold gram
      rw [eu, et t ht]
      simp only [real_inner_smul_left, real_inner_smul_right, t1, t2, t4]
      have : 0 < (√(τ u t))⁻¹ := inv_pos.mpr hsp
      have := mul_pos (mul_pos hgp hgp) (mul_pos this this)
      nlinarith [this]
    have huu : ⟪Xuu γ u t, B u t⟫ = 0 := by
      have h1 : (fun x => Xu γ x t) = fun x => g x t • T x t := funext eu
      have h2 : HasDerivAt (fun x => g x t • T x t)
          (g u t • ((g u t * κ u t) • N u t) + deriv (fun x => g x t) u • T u t) u :=
        (diff_u h.smooth_g u ht).smul (h.deriv_T u t ht)
      rw [Xuu, h1, h2.deriv]
      simp only [inner_add_left, real_inner_smul_left, t6, t8, mul_zero, add_zero]
    have htt : ⟪Xtt γ u t, B u t⟫ = 0 := by
      have h2 : HasDerivAt (fun s => (√(τ u s))⁻¹ • N u s)
          ((√(τ u t))⁻¹ • deriv (fun s => N u s) t + (-(κ u t) / √(τ u t) ^ 2) • N u t) t :=
        ((hsd u t ht).inv hsp.ne').smul (diff_t h.smooth_N u ht)
      have h4 : (fun s => Xt γ u s) =ᶠ[nhds t] fun s => (√(τ u s))⁻¹ • N u s := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using et s hs
      rw [Xtt, h4.deriv_eq, h2.deriv]
      simp only [inner_add_left, real_inner_smul_left, t8, (evol h u ht).2.2, mul_zero, add_zero]
    have hF : ⟪Xu γ u t, Xt γ u t⟫ = 0 := by
      rw [eu, et t ht]
      simp only [real_inner_smul_left, real_inner_smul_right, t4, mul_zero]
    refine ⟨hgram, ?_, ?_, ?_, ?_⟩
    · have := (h.frame u t ht).1 2
      simpa using this
    · rw [eu]; simp only [real_inner_smul_left, t6, mul_zero]
    · rw [et t ht]; simp only [real_inner_smul_left, t8, mul_zero]
    · unfold meanCurv
      rw [huu, htt, hF]; simp
  · intro u s hs' t ht hst
    have hsub : Set.Icc s t ⊆ Set.Ioo a b := fun r hr =>
      ⟨lt_of_lt_of_le hs'.1 hr.1, lt_of_le_of_lt hr.2 ht.2⟩
    have hcont : ContinuousOn (fun r => κ u r) (Set.Icc s t) := fun r hr =>
      (diff_t h.smooth_κ u (hsub hr)).continuousAt.continuousWithinAt
    have hint : ∫ r in s..t, κ u r = √(τ u t) - √(τ u s) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => √(τ u r)) ?_ ?_
      · intro r hr
        rw [Set.uIcc_of_le hst] at hr
        exact hsd u r (hsub hr)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hst]; exact hcont
    have hnn : 0 ≤ ∫ r in s..t, κ u r :=
      intervalIntegral.integral_nonneg hst fun r hr => (h.κ_pos u r (hsub hr)).le
    refine ⟨?_, ?_, ?_⟩
    · rw [hint, add_sub_cancel, Real.sq_sqrt (h.τ_pos u t ht).le]
    · have : √(τ u s) ≤ √(τ u t) := by linarith
      exact (Real.sqrt_le_sqrt_iff (h.τ_pos u t ht).le).mp this
    · refine antitoneOn_of_deriv_nonpos (convex_Icc s t) (f := fun r => g u r) ?_ ?_ ?_
        (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
      · exact fun r hr => (evol h u (hsub hr)).1.continuousAt.continuousWithinAt
      · intro r hr
        exact (evol h u (hsub (interior_subset hr))).1.differentiableAt.differentiableWithinAt
      · intro r hr
        have hr' := hsub (interior_subset hr)
        rw [(evol h u hr').1.deriv]
        have h1 := h.κ_pos u r hr'
        have h2 := inv_pos.mpr (hs u r hr')
        have h3 := h.g_pos u r hr'
        have := mul_pos (mul_pos h1 h2) h3
        linarith
