import OMAStatements.S_mo_379920

open OMA.S_mo_379920 Matrix

variable {n : ℕ}

lemma mul_deriv {A B : ℝ → Matrix (Fin n) (Fin n) ℝ} {A' B' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hA : HasMDeriv A A' t) (hB : HasMDeriv B B' t) :
    HasMDeriv (fun s => A s * B s) (A' * B t + A t * B') t := by
  intro i j
  have := HasDerivAt.sum (u := Finset.univ) fun k _ => (hA i k).mul (hB k j)
  refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib]

lemma kernel_lie (ξ v : Fin n → ℝ) : symbol ξ (lie ξ v) = 0 := by
  ext i j
  have h1 : (lie ξ v) *ᵥ ξ = (v ⬝ᵥ ξ) • ξ + (ξ ⬝ᵥ ξ) • v := by
    ext k
    simp only [lie, add_mulVec, vecMulVec_mulVec, Pi.add_apply, Pi.smul_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    ring
  have h2 : (lie ξ v).trace = 2 * (v ⬝ᵥ ξ) := by
    rw [lie, trace_add, trace_vecMulVec, trace_vecMulVec, dotProduct_comm ξ v]
    ring
  unfold symbol
  rw [h1, h2]
  simp only [lie, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
  ring

lemma deturck (ξ : Fin n → ℝ) (h : Matrix (Fin n) (Fin n) ℝ) :
    symbol ξ h + lie ξ (bianchi ξ h) = (ξ ⬝ᵥ ξ) • h := by
  ext i j
  simp only [symbol, lie, bianchi, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_379920.main := by
  intro n
  refine ⟨kernel_lie, ?_, deturck, ?_, ?_, ?_⟩
  · intro ξ h _ hξ
    have h0 : ξ ⬝ᵥ ξ ≠ 0 := fun e => hξ (dotProduct_self_eq_zero.mp e)
    constructor
    · intro hs
      have := deturck ξ h
      rw [hs, zero_add] at this
      refine ⟨(ξ ⬝ᵥ ξ)⁻¹ • bianchi ξ h, ?_⟩
      have e : lie ξ ((ξ ⬝ᵥ ξ)⁻¹ • bianchi ξ h) = (ξ ⬝ᵥ ξ)⁻¹ • lie ξ (bianchi ξ h) := by
        ext i j
        simp only [lie, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      rw [e, this, smul_smul, inv_mul_cancel₀ h0, one_smul]
    · rintro ⟨v, rfl⟩
      exact kernel_lie ξ v
  · intro g u R A t hg hu
    have hut : HasMDeriv (fun s => (u s)ᵀ) (A * u t)ᵀ t := fun i j => hu j i
    have := mul_deriv (mul_deriv hut hg) hu
    have e : ((A * u t)ᵀ * g t + (u t)ᵀ * ((-2 : ℝ) • R)) * u t + (u t)ᵀ * g t * (A * u t)
        = (u t)ᵀ * ((-2 : ℝ) • R + Aᵀ * g t + g t * A) * u t := by
      rw [transpose_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [e] at this
    exact this
  · intro g R A hg hR
    have e : Aᵀ * g = (g * A)ᵀ := by rw [transpose_mul, hg]
    constructor
    · intro hz
      refine ⟨g * A - R, ?_, by abel⟩
      rw [transpose_sub, ← e, hR]
      ext i j
      have := congrFun (congrFun hz i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
      simp only [Matrix.sub_apply, Matrix.neg_apply]
      linarith
    · rintro ⟨S, hS, hA⟩
      rw [e, hA, transpose_add, hR, hS]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Matrix.neg_apply]
      ring
  · intro g u R A hg hu hgs hgA hRs s t
    have hz : ∀ t, HasMDeriv (fun s => (u s)ᵀ * g s * u s) 0 t := by
      intro t
      have hut : HasMDeriv (fun s => (u s)ᵀ) (A t * u t)ᵀ t := fun i j => hu t j i
      have := mul_deriv (mul_deriv hut (hg t)) (hu t)
      have e : (A t)ᵀ * g t = R t := by
        have : (A t)ᵀ * g t = (g t * A t)ᵀ := by rw [transpose_mul, hgs]
        rw [this, hgA, hRs]
      have z : ((A t * u t)ᵀ * g t + (u t)ᵀ * ((-2 : ℝ) • R t)) * u t
          + (u t)ᵀ * g t * (A t * u t) = 0 := by
        have h2 : (A t * u t)ᵀ * g t = (u t)ᵀ * R t := by
          rw [transpose_mul, Matrix.mul_assoc, e]
        have h3 : (u t)ᵀ * g t * (A t * u t) = (u t)ᵀ * R t * u t := by
          rw [← hgA t]; simp only [Matrix.mul_assoc]
        rw [h2, h3, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        module
      rw [z] at this
      exact this
    ext i j
    exact is_const_of_deriv_eq_zero (f := fun s => ((u s)ᵀ * g s * u s) i j)
      (fun t => (hz t i j).differentiableAt) (fun t => (hz t i j).deriv) s t
