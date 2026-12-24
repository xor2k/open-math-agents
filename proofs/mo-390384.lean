import OMAStatements.S_mo_390384
import Mathlib

namespace OMA_Helpers
open scoped Matrix

lemma deriv_quad (f : ℝ → ℝ) (A B C : ℝ) (h : ∀ s, f s = A + B * s + C * s ^ 2) :
    deriv f = fun x => B + 2 * C * x := by
  funext x
  have hf : f = fun s => A + B * s + C * s ^ 2 := funext h
  rw [hf]
  have h1 := (((hasDerivAt_id x).const_mul B).const_add A).add
    (((hasDerivAt_id x).pow 2).const_mul C)
  have h2 : HasDerivAt (fun s : ℝ => A + B * s + C * s ^ 2) (B + 2 * C * x) x := by
    refine HasDerivAt.congr_deriv h1 ?_
    norm_num [id]
    try ring
  exact h2.deriv

lemma deriv_diff (f : ℝ → ℝ) (x : ℝ)
    (h : ∀ s, f s = f 0 + (f 1 - f (-1)) / 2 * s + ((f 1 + f (-1)) / 2 - f 0) * s ^ 2) :
    deriv f x = (f (x + 1) - f (x - 1)) / 2 := by
  rw [deriv_quad f _ _ _ h]
  rw [h (x + 1), h (x - 1)]
  ring

lemma deriv2 (f : ℝ → ℝ) (A B C : ℝ) (h : ∀ s, f s = A + B * s + C * s ^ 2) (x : ℝ) :
    deriv (deriv f) x = 2 * C := by
  rw [deriv_quad f A B C h, deriv_quad _ B (2 * C) 0 (fun s => by ring)]
  ring

lemma posDef_J (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G.PosDef) (a b : ℝ) :
    ((Matrix.of ![![1, 0, 0], ![0, 1, 0], ![a, b, 1]] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * G *
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![a, b, 1]]).PosDef := by
  have := hG.conjTranspose_mul_mul_same
    (B := (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![a, b, 1]] : Matrix (Fin 3) (Fin 3) ℝ)) (by
      apply Matrix.mulVec_injective_of_isUnit
      rw [Matrix.isUnit_iff_isUnit_det]
      simp [Matrix.det_fin_three])
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this

lemma exp_heis (a b c : ℝ) :
    NormedSpace.exp (Matrix.of ![![0, a, c], ![0, 0, b], ![0, 0, 0]] : Matrix (Fin 3) (Fin 3) ℝ)
      = Matrix.of ![![1, a, c + a * b / 2], ![0, 1, b], ![0, 0, 1]] := by
  set X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, a, c], ![0, 0, b], ![0, 0, 0]] with hX
  have h3 : X ^ 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hX, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  rw [NormedSpace.exp_eq_tsum ℝ]
  beta_reduce
  rw [tsum_eq_sum (s := Finset.range 3)]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Finset.sum_range_succ, hX, pow_succ, Matrix.mul_apply, Fin.sum_univ_three,
        Nat.factorial] <;> ring
  · intro n hn
    have : 3 ≤ n := by simpa using hn
    rw [pow_eq_zero_of_le this h3, smul_zero]

end OMA_Helpers

open OMA_Helpers in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_390384.main := by
  intro heisMul heisInv heisMat heisLie heisBracket oneParam AdMat JL JR psi psiInv Jpsi Gamma
    metricLeft metricFlat pderiv
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p q h
    have h0 := congrFun (congrFun h 0) 1
    have h1 := congrFun (congrFun h 1) 2
    have h2 := congrFun (congrFun h 0) 2
    simp [heisMat] at h0 h1 h2
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [heisMat]
  · intro p q
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [heisMat, heisMul, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · intro p
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [heisMat, heisInv, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · intro v s t
    ext i; fin_cases i <;> simp [oneParam, heisMul] <;> ring
  · intro v t
    have h : t • heisLie v =
        Matrix.of ![![0, t * v 0, t * v 2], ![0, 0, t * v 1], ![0, 0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [heisLie]
    rw [h, exp_heis]
    ext i j; fin_cases i <;> fin_cases j <;> simp [heisMat, oneParam] <;> ring
  · intro G hG
    have h22 : 0 < G 2 2 := hG.diag_pos
    refine ⟨⟨![0, 1, 0], fun h => ?_⟩, ![1, 0, (1 - G 2 0) / G 2 2], ![0, 1, 0], ?_⟩
    · have := congrFun (congrFun h 0) 2
      simp [AdMat, Matrix.mul_apply, Fin.sum_univ_three] at this
      linarith
    · simp [heisBracket, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      field_simp
      norm_num
  · intro G hG
    have h22 : 0 < G 2 2 := hG.diag_pos
    have s1 : G 2 0 = G 0 2 := by simpa using hG.isHermitian.apply 0 2
    have s2 : G 2 1 = G 1 2 := by simpa using hG.isHermitian.apply 1 2
    have s3 : G 1 0 = G 0 1 := by simpa using hG.isHermitian.apply 0 1
    refine ⟨fun p => posDef_J G hG _ _, ?_, ![1, 0, (1 - G 0 2) / G 2 2], 1, ?_⟩
    · intro p q
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [metricLeft, JL, heisInv, heisMul, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    · have hp : ∀ i j k, pderiv (fun p => metricLeft G p j k) i 0 =
          (metricLeft G (Function.update 0 i 1) j k
            - metricLeft G (Function.update 0 i (-1)) j k) / 2 := by
        intro i j k
        have := deriv_diff (fun s => metricLeft G (Function.update 0 i s) j k) 0 (by
          intro s
          fin_cases i <;> fin_cases j <;> fin_cases k <;>
            simp [metricLeft, JL, heisInv, Matrix.mul_apply, Fin.sum_univ_three,
              Function.update] <;> ring)
        simpa [pderiv] using this
      have hd : ∀ v : Fin 3 → ℝ, ∀ i, deriv (fun t => oneParam v t i) 0 = v i := by
        intro v i
        rw [deriv_quad _ 0 (v i) (if i = 2 then v 0 * v 1 / 2 else 0) (by
          intro s; fin_cases i <;> simp [oneParam] <;> ring)]
        simp
      have hdd : ∀ v : Fin 3 → ℝ, ∀ i, deriv (deriv (fun t => oneParam v t i)) 0
          = 2 * (if i = 2 then v 0 * v 1 / 2 else 0) := by
        intro v i
        exact deriv2 _ 0 (v i) _ (by
          intro s; fin_cases i <;> simp [oneParam] <;> ring) 0
      simp only [hp, hd, hdd]
      simp [metricLeft, JL, heisInv, Matrix.mul_apply, Fin.sum_univ_three, Function.update]
      field_simp
      intro h
      nlinarith [s1, s2, s3]
  · intro k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Gamma]
  · intro i j k l
    fin_cases k <;> fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [Gamma, Fin.sum_univ_three]
  · intro p v t k γL γR
    have hL : ∀ i s, γL s i = p i + (v i + if i = 2 then p 0 * v 1 else 0) * s
        + (if i = 2 then v 0 * v 1 / 2 else 0) * s ^ 2 := by
      intro i s; fin_cases i <;> simp [γL, heisMul, oneParam] <;> ring
    have hR : ∀ i s, γR s i = p i + (v i + if i = 2 then v 0 * p 1 else 0) * s
        + (if i = 2 then v 0 * v 1 / 2 else 0) * s ^ 2 := by
      intro i s; fin_cases i <;> simp [γR, heisMul, oneParam] <;> ring
    constructor
    · rw [deriv2 _ _ _ _ (hL k)]
      simp only [fun i => deriv_quad _ _ _ _ (hL i)]
      fin_cases k <;> simp [Gamma, Fin.sum_univ_three]
      ring
    · rw [deriv2 _ _ _ _ (hR k)]
      simp only [fun i => deriv_quad _ _ _ _ (hR i)]
      fin_cases k <;> simp [Gamma, Fin.sum_univ_three]
      ring
  · intro p; ext i; fin_cases i <;> simp [psi, psiInv]
  · intro p; ext i; fin_cases i <;> simp [psi, psiInv]
  · intro p v
    refine ⟨⟨![v 0, v 1, v 2 + p 0 * v 1 / 2 - v 0 * p 1 / 2], fun t => ?_⟩,
      ⟨![v 0, v 1, v 2 - p 0 * v 1 / 2 + v 0 * p 1 / 2], fun t => ?_⟩⟩ <;>
    · ext i; fin_cases i <;> simp [psi, heisMul, oneParam] <;> ring
  · intro G hG
    have h22 : 0 < G 2 2 := hG.diag_pos
    have s1 : G 2 0 = G 0 2 := by simpa using hG.isHermitian.apply 0 2
    have s2 : G 2 1 = G 1 2 := by simpa using hG.isHermitian.apply 1 2
    have s3 : G 1 0 = G 0 1 := by simpa using hG.isHermitian.apply 0 1
    refine ⟨fun p => posDef_J G hG _ _, ?_, ⟨![1, 0, 0], 0, fun h => ?_⟩,
      ⟨![1, 0, 0], 0, fun h => ?_⟩⟩
    · intro p i j k
      have hp : ∀ i j k, pderiv (fun p => metricFlat G p j k) i p =
          (metricFlat G (Function.update p i (p i + 1)) j k
            - metricFlat G (Function.update p i (p i - 1)) j k) / 2 := by
        intro i j k
        exact deriv_diff (fun s => metricFlat G (Function.update p i s) j k) (p i) (by
          intro s
          fin_cases i <;> fin_cases j <;> fin_cases k <;>
            simp [metricFlat, Jpsi, Matrix.mul_apply, Fin.sum_univ_three,
              Function.update] <;> ring)
      simp only [hp]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [metricFlat, Jpsi, Gamma, Matrix.mul_apply, Fin.sum_univ_three,
          Function.update, s1, s2, s3] <;> ring
    · have := congrFun (congrFun h 1) 2
      simp [metricFlat, Jpsi, JL, heisMul, Matrix.mul_apply, Fin.sum_univ_three] at this
      linarith
    · have := congrFun (congrFun h 1) 2
      simp [metricFlat, Jpsi, JR, heisMul, Matrix.mul_apply, Fin.sum_univ_three] at this
      linarith
