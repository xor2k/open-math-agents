import OMAStatements.S_mo_487762

/-!
# Regularity of bounded divergence-free vector fields with `L^2` curl

We prove `OMA.S_mo_487762.main` via the Helmholtz/Fourier identity on tempered distributions:
for each `j, k : Fin 3`, `∂_j v_k` has Fourier transform supported outside `{0}` given by the
bounded Fourier multiplier `(ξ_j ξ_{k+2} ̂ω_{k+1} - ξ_j ξ_{k+1} ̂ω_{k+2}) / ‖ξ‖^2 ∈ L^2`, and
testing against a regularized Schwartz function `φ_ε` with multiplier `ε / (ε + ‖ξ‖^2)` shows
the difference vanishes as `ε → 0⁺`.
-/

namespace OMA.S_mo_487762.Proof

noncomputable section

open MeasureTheory Filter Topology Real FourierTransform
open scoped LineDeriv SchwartzMap Laplacian ENNReal

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def eVec (j : Fin 3) : E3 := EuclideanSpace.single j (1 : ℝ)

lemma inner_eVec (ξ : E3) (j : Fin 3) : inner ℝ ξ (eVec j) = ξ j := by
  simp [eVec, EuclideanSpace.inner_single_right]

lemma norm_sq_eq_sum_fin3 (ξ : E3) : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma lineDerivOp_postcompCLM {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (φ : 𝓢(E3, F)) (m x : E3) :
    ∂_{m} (φ.postcompCLM L) x = L (∂_{m} φ x) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hcomp : HasFDerivAt (fun y ↦ L (φ y)) (L.comp (fderiv ℝ φ x)) x :=
    L.hasFDerivAt.comp x (φ.hasFDerivAt x)
  change fderiv ℝ (fun y ↦ L (φ y)) x m = L (fderiv ℝ φ x m)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]

lemma memLp_comp_real_top {v : E3 → E3} (hv : MemLp v ⊤ volume) (k : Fin 3) :
    MemLp (fun x ↦ v x k) ⊤ volume :=
  ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ)).comp_memLp' hv

lemma memLp_comp_real_two {ω : E3 → E3} (hω : MemLp ω 2 volume) (k : Fin 3) :
    MemLp (fun x ↦ ω x k) 2 volume :=
  ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ)).comp_memLp' hω

lemma memLp_comp_complex_top {v : E3 → E3} (hv : MemLp v ⊤ volume) (k : Fin 3) :
    MemLp (fun x ↦ (v x k : ℂ)) ⊤ volume :=
  Complex.ofRealCLM.comp_memLp' (memLp_comp_real_top hv k)

lemma memLp_comp_complex_two {ω : E3 → E3} (hω : MemLp ω 2 volume) (k : Fin 3) :
    MemLp (fun x ↦ (ω x k : ℂ)) 2 volume :=
  Complex.ofRealCLM.comp_memLp' (memLp_comp_real_two hω k)

lemma hasTemperateGrowth_coord (j : Fin 3) :
    Function.HasTemperateGrowth (fun ξ : E3 ↦ (ξ j : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ)).hasTemperateGrowth

lemma hasTemperateGrowth_norm_sq_complex :
    Function.HasTemperateGrowth (fun ξ : E3 ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_norm_sq E3)

def Vdist {v : E3 → E3} (hv : MemLp v ⊤ volume) (k : Fin 3) : 𝓢'(E3, ℂ) :=
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  MeasureTheory.Lp.toTemperedDistribution ((memLp_comp_complex_top hv k).toLp (fun x ↦ (v x k : ℂ)))

def Wlp {ω : E3 → E3} (hω : MemLp ω 2 volume) (k : Fin 3) : Lp (α := E3) ℂ 2 volume :=
  (memLp_comp_complex_two hω k).toLp (fun x ↦ (ω x k : ℂ))

def What {ω : E3 → E3} (hω : MemLp ω 2 volume) (k : Fin 3) : Lp (α := E3) ℂ 2 volume :=
  𝓕 (Wlp hω k)

def Wdist {ω : E3 → E3} (hω : MemLp ω 2 volume) (k : Fin 3) : 𝓢'(E3, ℂ) :=
  MeasureTheory.Lp.toTemperedDistribution (Wlp hω k)

lemma integrable_schwartz_mul_top {v : E3 → E3} (hv : MemLp v ⊤ volume) (k : Fin 3)
    (φ : 𝓢(E3, ℂ)) : Integrable (fun x ↦ φ x * (v x k : ℂ)) volume := by
  have hφ : MemLp (fun x ↦ φ x) 1 volume := φ.memLp 1 volume
  have hvk : MemLp (fun x ↦ (v x k : ℂ)) ⊤ volume := memLp_comp_complex_top hv k
  simpa [Pi.mul_def, mul_comm] using hvk.integrable_mul hφ

lemma integrable_schwartz_mul_two {ω : E3 → E3} (hω : MemLp ω 2 volume) (k : Fin 3)
    (φ : 𝓢(E3, ℂ)) : Integrable (fun x ↦ φ x * (ω x k : ℂ)) volume := by
  have hφ : MemLp (fun x ↦ φ x) 2 volume := φ.memLp 2 volume
  have hωk : MemLp (fun x ↦ (ω x k : ℂ)) 2 volume := memLp_comp_complex_two hω k
  simpa [Pi.mul_def, mul_comm] using hωk.integrable_mul hφ

lemma integrable_schwartz_real_mul_top {v : E3 → E3} (hv : MemLp v ⊤ volume) (k : Fin 3)
    (φ : 𝓢(E3, ℝ)) : Integrable (fun x ↦ v x k * φ x) volume :=
  (memLp_comp_real_top hv k).integrable_mul (φ.memLp 1 volume)

lemma integrable_schwartz_real_mul_two {ω : E3 → E3} (hω : MemLp ω 2 volume) (k : Fin 3)
    (φ : 𝓢(E3, ℝ)) : Integrable (fun x ↦ ω x k * φ x) volume :=
  (memLp_comp_real_two hω k).integrable_mul (φ.memLp 2 volume)

lemma Vdist_apply {v : E3 → E3} (hv : MemLp v ⊤ volume) (k : Fin 3) (φ : 𝓢(E3, ℂ)) :
    Vdist hv k φ = ∫ x, φ x * (v x k : ℂ) := by
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  rw [Vdist, MeasureTheory.Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(memLp_comp_complex_top hv k).coeFn_toLp] with x hx
  simp [hx]

lemma Wdist_apply {ω : E3 → E3} (hω : MemLp ω 2 volume) (k : Fin 3) (φ : 𝓢(E3, ℂ)) :
    Wdist hω k φ = ∫ x, φ x * (ω x k : ℂ) := by
  rw [Wdist, Wlp, MeasureTheory.Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(memLp_comp_complex_two hω k).coeFn_toLp] with x hx
  simp [hx]

lemma hdiv_dist {v : E3 → E3} (hv : MemLp v ⊤ volume)
    (hdiv : ∀ φ : 𝓢(E3, ℝ), ∫ x, ∑ j : Fin 3, v x j * ∂_{eVec j} φ x = 0) :
    ∂_{eVec 0} (Vdist hv 0) + ∂_{eVec 1} (Vdist hv 1) + ∂_{eVec 2} (Vdist hv 2) = 0 := by
  ext φ
  change (∂_{eVec 0} (Vdist hv 0)) φ + (∂_{eVec 1} (Vdist hv 1)) φ +
    (∂_{eVec 2} (Vdist hv 2)) φ = 0
  simp only [TemperedDistribution.lineDerivOp_apply_apply, Vdist_apply]
  have hint (k : Fin 3) : Integrable (fun x ↦ (-∂_{eVec k} φ) x * (v x k : ℂ)) volume :=
    integrable_schwartz_mul_top hv k (-∂_{eVec k} φ)
  have h01 : (∫ x, (-∂_{eVec 0} φ) x * (v x 0 : ℂ)) + (∫ x, (-∂_{eVec 1} φ) x * (v x 1 : ℂ)) =
      ∫ x, ((-∂_{eVec 0} φ) x * (v x 0 : ℂ) + (-∂_{eVec 1} φ) x * (v x 1 : ℂ)) :=
    (integral_add (hint 0) (hint 1)).symm
  have h012 : (∫ x, ((-∂_{eVec 0} φ) x * (v x 0 : ℂ) + (-∂_{eVec 1} φ) x * (v x 1 : ℂ))) +
      (∫ x, (-∂_{eVec 2} φ) x * (v x 2 : ℂ)) =
      ∫ x, (((-∂_{eVec 0} φ) x * (v x 0 : ℂ) + (-∂_{eVec 1} φ) x * (v x 1 : ℂ)) +
        (-∂_{eVec 2} φ) x * (v x 2 : ℂ)) :=
    (integral_add ((hint 0).add (hint 1)) (hint 2)).symm
  rw [h01, h012]
  have hsum_eq : (fun x ↦ ((-∂_{eVec 0} φ) x * (v x 0 : ℂ) + (-∂_{eVec 1} φ) x * (v x 1 : ℂ)) +
      (-∂_{eVec 2} φ) x * (v x 2 : ℂ)) =
      fun x ↦ - ∑ j : Fin 3, (v x j : ℂ) * ∂_{eVec j} φ x := by
    ext x
    simp [Fin.sum_univ_three]
    ring
  rw [hsum_eq, integral_neg, neg_eq_zero]
  have hreal (ψ : 𝓢(E3, ℝ)) : ∫ x, ∑ j : Fin 3, v x j * ∂_{eVec j} ψ x = 0 := hdiv ψ
  have hintC : Integrable (fun x ↦ ∑ j : Fin 3, (v x j : ℂ) * ∂_{eVec j} φ x) volume := by
    refine integrable_finsetSum _ fun j _ ↦ ?_
    simpa [mul_comm] using integrable_schwartz_mul_top hv j (∂_{eVec j} φ)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintC]
    simp only [Complex.reCLM_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hmatch : (fun x ↦ ∑ j : Fin 3, v x j * (∂_{eVec j} φ x).re) =
        fun x ↦ ∑ j : Fin 3, v x j * ∂_{eVec j} (φ.postcompCLM Complex.reCLM) x := by
      ext x
      congr 1 with j
      rw [lineDerivOp_postcompCLM]
      rfl
    rw [hmatch]
    exact hreal (φ.postcompCLM Complex.reCLM)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hintC]
    simp only [Complex.imCLM_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have hmatch : (fun x ↦ ∑ j : Fin 3, v x j * (∂_{eVec j} φ x).im) =
        fun x ↦ ∑ j : Fin 3, v x j * ∂_{eVec j} (φ.postcompCLM Complex.imCLM) x := by
      ext x
      congr 1 with j
      rw [lineDerivOp_postcompCLM]
      rfl
    rw [hmatch]
    exact hreal (φ.postcompCLM Complex.imCLM)

lemma curl_comp_eq {v ω : E3 → E3} (hv : MemLp v ⊤ volume) (hω : MemLp ω 2 volume)
    (a b : Fin 3) (k : Fin 3)
    (hreal : ∀ ψ : 𝓢(E3, ℝ),
      ∫ x, (v x a * ∂_{eVec b} ψ x - v x b * ∂_{eVec a} ψ x) = ∫ x, ω x k * ψ x) :
    ∂_{eVec a} (Vdist hv b) - ∂_{eVec b} (Vdist hv a) = Wdist hω k := by
  ext φ
  change (∂_{eVec a} (Vdist hv b)) φ - (∂_{eVec b} (Vdist hv a)) φ = Wdist hω k φ
  simp only [TemperedDistribution.lineDerivOp_apply_apply, Vdist_apply, Wdist_apply]
  have hint1 := integrable_schwartz_mul_top hv b (-∂_{eVec a} φ)
  have hint2 := integrable_schwartz_mul_top hv a (-∂_{eVec b} φ)
  have hsub12 : (∫ x, (-∂_{eVec a} φ) x * (v x b : ℂ)) - (∫ x, (-∂_{eVec b} φ) x * (v x a : ℂ)) =
      ∫ x, ((-∂_{eVec a} φ) x * (v x b : ℂ) - (-∂_{eVec b} φ) x * (v x a : ℂ)) :=
    (integral_sub hint1 hint2).symm
  rw [hsub12]
  have hlhs : (fun x ↦ (-∂_{eVec a} φ) x * (v x b : ℂ) - (-∂_{eVec b} φ) x * (v x a : ℂ)) =
      fun x ↦ (v x a : ℂ) * ∂_{eVec b} φ x - (v x b : ℂ) * ∂_{eVec a} φ x := by
    ext x
    simp only [neg_apply]
    ring
  rw [hlhs]
  have hintL : Integrable (fun x ↦ (v x a : ℂ) * ∂_{eVec b} φ x - (v x b : ℂ) * ∂_{eVec a} φ x)
      volume := by
    refine Integrable.sub ?_ ?_
    · simpa [mul_comm] using integrable_schwartz_mul_top hv a (∂_{eVec b} φ)
    · simpa [mul_comm] using integrable_schwartz_mul_top hv b (∂_{eVec a} φ)
  have hintR : Integrable (fun x ↦ φ x * (ω x k : ℂ)) volume :=
    integrable_schwartz_mul_two hω k φ
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintL,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintR]
    simp only [Complex.reCLM_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
    have hL : (fun x ↦ v x a * (∂_{eVec b} φ x).re - v x b * (∂_{eVec a} φ x).re) =
        fun x ↦ v x a * ∂_{eVec b} (φ.postcompCLM Complex.reCLM) x -
          v x b * ∂_{eVec a} (φ.postcompCLM Complex.reCLM) x := by
      ext x; rw [lineDerivOp_postcompCLM, lineDerivOp_postcompCLM]; rfl
    have hR : (fun x ↦ (φ x).re * ω x k) =
        fun x ↦ ω x k * (φ.postcompCLM Complex.reCLM x) := by
      ext x; simp [mul_comm]
    rw [hL, hR]
    exact hreal (φ.postcompCLM Complex.reCLM)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hintL,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hintR]
    simp only [Complex.imCLM_apply, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, mul_zero, zero_add]
    have hL : (fun x ↦ v x a * (∂_{eVec b} φ x).im - v x b * (∂_{eVec a} φ x).im) =
        fun x ↦ v x a * ∂_{eVec b} (φ.postcompCLM Complex.imCLM) x -
          v x b * ∂_{eVec a} (φ.postcompCLM Complex.imCLM) x := by
      ext x; rw [lineDerivOp_postcompCLM, lineDerivOp_postcompCLM]; rfl
    have hR : (fun x ↦ (φ x).im * ω x k) =
        fun x ↦ ω x k * (φ.postcompCLM Complex.imCLM x) := by
      ext x; simp [mul_comm]
    rw [hL, hR]
    exact hreal (φ.postcompCLM Complex.imCLM)

lemma hcurl_dists {v ω : E3 → E3} (hv : MemLp v ⊤ volume) (hω : MemLp ω 2 volume)
    (hcurl : ∀ Φ : Fin 3 → 𝓢(E3, ℝ),
      ∫ x, (v x 0 * (∂_{eVec 1} (Φ 2) x - ∂_{eVec 2} (Φ 1) x) +
        v x 1 * (∂_{eVec 2} (Φ 0) x - ∂_{eVec 0} (Φ 2) x) +
        v x 2 * (∂_{eVec 0} (Φ 1) x - ∂_{eVec 1} (Φ 0) x)) =
      ∫ x, ∑ j : Fin 3, ω x j * Φ j x) :
    (∂_{eVec 1} (Vdist hv 2) - ∂_{eVec 2} (Vdist hv 1) = Wdist hω 0) ∧
    (∂_{eVec 2} (Vdist hv 0) - ∂_{eVec 0} (Vdist hv 2) = Wdist hω 1) ∧
    (∂_{eVec 0} (Vdist hv 1) - ∂_{eVec 1} (Vdist hv 0) = Wdist hω 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine curl_comp_eq hv hω 1 2 0 fun ψ ↦ ?_
    simpa [Fin.sum_univ_three, sub_eq_add_neg] using hcurl ![ψ, 0, 0]
  · refine curl_comp_eq hv hω 2 0 1 fun ψ ↦ ?_
    simpa [Fin.sum_univ_three, sub_eq_add_neg, add_comm] using hcurl ![0, ψ, 0]
  · refine curl_comp_eq hv hω 0 1 2 fun ψ ↦ ?_
    simpa [Fin.sum_univ_three, sub_eq_add_neg] using hcurl ![0, 0, ψ]

def Mcoord (j : Fin 3) : 𝓢'(E3, ℂ) →L[ℂ] 𝓢'(E3, ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ (fun ξ : E3 ↦ (ξ j : ℂ))

def Msq : 𝓢'(E3, ℂ) →L[ℂ] 𝓢'(E3, ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ (fun ξ : E3 ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ))

lemma fourier_lineDerivOp_eVec (T : 𝓢'(E3, ℂ)) (j : Fin 3) :
    𝓕 (∂_{eVec j} T) = (2 * π * Complex.I : ℂ) • Mcoord j (𝓕 T) := by
  rw [TemperedDistribution.fourier_lineDerivOp_eq]
  congr 2
  ext u
  simp [Mcoord, inner_eVec]

lemma Mcoord_comm (a b : Fin 3) (T : 𝓢'(E3, ℂ)) :
    Mcoord a (Mcoord b T) = Mcoord b (Mcoord a T) := by
  simp only [Mcoord,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_coord _)
      (hasTemperateGrowth_coord _)]
  congr 1
  ext ξ
  simp [mul_comm]

lemma Mcoord_Msq_comm (j : Fin 3) (T : 𝓢'(E3, ℂ)) :
    Mcoord j (Msq T) = Msq (Mcoord j T) := by
  simp only [Mcoord, Msq,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_coord _)
      hasTemperateGrowth_norm_sq_complex,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hasTemperateGrowth_norm_sq_complex
      (hasTemperateGrowth_coord _)]
  congr 1
  ext ξ
  simp [mul_comm]

lemma Msq_eq (T : 𝓢'(E3, ℂ)) :
    Msq T = Mcoord 0 (Mcoord 0 T) + Mcoord 1 (Mcoord 1 T) + Mcoord 2 (Mcoord 2 T) := by
  ext φ
  change Msq T φ = Mcoord 0 (Mcoord 0 T) φ + Mcoord 1 (Mcoord 1 T) φ + Mcoord 2 (Mcoord 2 T) φ
  simp only [Msq, Mcoord, TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_coord _)
      (hasTemperateGrowth_coord _)]
  rw [← map_add, ← map_add]
  congr 1
  ext ξ
  simp only [add_apply,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_norm_sq_complex,
    SchwartzMap.smulLeftCLM_apply_apply ((hasTemperateGrowth_coord _).mul (hasTemperateGrowth_coord _)),
    Pi.mul_apply, smul_eq_mul]
  norm_cast
  rw [norm_sq_eq_sum_fin3]
  push_cast
  ring

def cyc1 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

def cyc2 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

lemma Msq_fourier_deriv_V {v ω : E3 → E3} (hv : MemLp v ⊤ volume)
    (hdiv : ∀ φ : 𝓢(E3, ℝ), ∫ x, ∑ j : Fin 3, v x j * ∂_{eVec j} φ x = 0)
    (hω : MemLp ω 2 volume)
    (hcurl : ∀ Φ : Fin 3 → 𝓢(E3, ℝ),
      ∫ x, (v x 0 * (∂_{eVec 1} (Φ 2) x - ∂_{eVec 2} (Φ 1) x) +
        v x 1 * (∂_{eVec 2} (Φ 0) x - ∂_{eVec 0} (Φ 2) x) +
        v x 2 * (∂_{eVec 0} (Φ 1) x - ∂_{eVec 1} (Φ 0) x)) =
      ∫ x, ∑ j : Fin 3, ω x j * Φ j x)
    (j k : Fin 3) :
    Msq (𝓕 (∂_{eVec j} (Vdist hv k))) =
      Mcoord j (Mcoord (cyc2 k) (MeasureTheory.Lp.toTemperedDistribution (What hω (cyc1 k))) -
        Mcoord (cyc1 k) (MeasureTheory.Lp.toTemperedDistribution (What hω (cyc2 k)))) := by
  have hd : ∂_{eVec 0} (Vdist hv 0) + ∂_{eVec 1} (Vdist hv 1) + ∂_{eVec 2} (Vdist hv 2) = 0 :=
    hdiv_dist hv hdiv
  obtain ⟨hc0, hc1, hc2⟩ := hcurl_dists hv hω hcurl
  have hdiv_hat : (2 * π * Complex.I : ℂ) • (Mcoord 0 (𝓕 (Vdist hv 0)) +
      Mcoord 1 (𝓕 (Vdist hv 1)) + Mcoord 2 (𝓕 (Vdist hv 2))) = 0 := by
    have := congrArg (fourierCLM ℂ 𝓢'(E3, ℂ)) hd
    simpa [map_add, fourier_lineDerivOp_eVec, smul_add] using this
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hdiv_hat' : Mcoord 0 (𝓕 (Vdist hv 0)) + Mcoord 1 (𝓕 (Vdist hv 1)) +
      Mcoord 2 (𝓕 (Vdist hv 2)) = 0 :=
    (smul_eq_zero.mp hdiv_hat).resolve_left hpi
  have hc0_hat : (2 * π * Complex.I : ℂ) • (Mcoord 1 (𝓕 (Vdist hv 2)) -
      Mcoord 2 (𝓕 (Vdist hv 1))) = MeasureTheory.Lp.toTemperedDistribution (What hω 0) := by
    have := congrArg (fourierCLM ℂ 𝓢'(E3, ℂ)) hc0
    simpa [map_sub, fourier_lineDerivOp_eVec, smul_sub, Wdist, What,
      MeasureTheory.Lp.fourier_toTemperedDistribution_eq] using this
  have hc1_hat : (2 * π * Complex.I : ℂ) • (Mcoord 2 (𝓕 (Vdist hv 0)) -
      Mcoord 0 (𝓕 (Vdist hv 2))) = MeasureTheory.Lp.toTemperedDistribution (What hω 1) := by
    have := congrArg (fourierCLM ℂ 𝓢'(E3, ℂ)) hc1
    simpa [map_sub, fourier_lineDerivOp_eVec, smul_sub, Wdist, What,
      MeasureTheory.Lp.fourier_toTemperedDistribution_eq] using this
  have hc2_hat : (2 * π * Complex.I : ℂ) • (Mcoord 0 (𝓕 (Vdist hv 1)) -
      Mcoord 1 (𝓕 (Vdist hv 0))) = MeasureTheory.Lp.toTemperedDistribution (What hω 2) := by
    have := congrArg (fourierCLM ℂ 𝓢'(E3, ℂ)) hc2
    simpa [map_sub, fourier_lineDerivOp_eVec, smul_sub, Wdist, What,
      MeasureTheory.Lp.fourier_toTemperedDistribution_eq] using this
  have hmain_k : Msq ((2 * π * Complex.I : ℂ) • 𝓕 (Vdist hv k)) =
      Mcoord (cyc2 k) (MeasureTheory.Lp.toTemperedDistribution (What hω (cyc1 k))) -
        Mcoord (cyc1 k) (MeasureTheory.Lp.toTemperedDistribution (What hω (cyc2 k))) := by
    fin_cases k
    · dsimp [cyc1, cyc2]
      rw [← hc1_hat, ← hc2_hat, Msq_eq]
      have h0 := congrArg (Mcoord 0) hdiv_hat'
      simp only [map_add, map_zero] at h0
      have hsub : Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 0))) + Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 0))) +
          Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 0))) =
          Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 0)) - Mcoord 0 (𝓕 (Vdist hv 2))) -
            Mcoord 1 (Mcoord 0 (𝓕 (Vdist hv 1)) - Mcoord 1 (𝓕 (Vdist hv 0))) := by
        simp only [map_sub]
        rw [Mcoord_comm 2 0, Mcoord_comm 1 0]
        calc Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 0))) + Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 0))) +
              Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 0)))
            = Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 0))) + Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 0))) +
              Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 0))) -
              (Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 0))) + Mcoord 0 (Mcoord 1 (𝓕 (Vdist hv 1))) +
                Mcoord 0 (Mcoord 2 (𝓕 (Vdist hv 2)))) := by rw [h0, sub_zero]
          _ = Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 0))) - Mcoord 0 (Mcoord 2 (𝓕 (Vdist hv 2))) -
              (Mcoord 0 (Mcoord 1 (𝓕 (Vdist hv 1))) - Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 0)))) := by abel
      simp_rw [ContinuousLinearMap.map_smul]
      rw [← smul_add, ← smul_add, hsub, ContinuousLinearMap.map_sub, smul_sub,
        ← ContinuousLinearMap.map_smul]
    · dsimp [cyc1, cyc2]
      rw [← hc2_hat, ← hc0_hat, Msq_eq]
      have h1 := congrArg (Mcoord 1) hdiv_hat'
      simp only [map_add, map_zero] at h1
      have hsub : Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 1))) + Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 1))) +
          Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 1))) =
          Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 1)) - Mcoord 1 (𝓕 (Vdist hv 0))) -
            Mcoord 2 (Mcoord 1 (𝓕 (Vdist hv 2)) - Mcoord 2 (𝓕 (Vdist hv 1))) := by
        simp only [map_sub]
        rw [Mcoord_comm 0 1, Mcoord_comm 2 1]
        calc Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 1))) + Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 1))) +
              Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 1)))
            = Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 1))) + Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 1))) +
              Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 1))) -
              (Mcoord 1 (Mcoord 0 (𝓕 (Vdist hv 0))) + Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 1))) +
                Mcoord 1 (Mcoord 2 (𝓕 (Vdist hv 2)))) := by rw [h1, sub_zero]
          _ = Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 1))) - Mcoord 1 (Mcoord 0 (𝓕 (Vdist hv 0))) -
              (Mcoord 1 (Mcoord 2 (𝓕 (Vdist hv 2))) - Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 1)))) := by abel
      simp_rw [ContinuousLinearMap.map_smul]
      rw [← smul_add, ← smul_add, hsub, ContinuousLinearMap.map_sub, smul_sub,
        ← ContinuousLinearMap.map_smul]
    · dsimp [cyc1, cyc2]
      rw [← hc0_hat, ← hc1_hat, Msq_eq]
      have h2 := congrArg (Mcoord 2) hdiv_hat'
      simp only [map_add, map_zero] at h2
      have hsub : Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 2))) + Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 2))) +
          Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 2))) =
          Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 2)) - Mcoord 2 (𝓕 (Vdist hv 1))) -
            Mcoord 0 (Mcoord 2 (𝓕 (Vdist hv 0)) - Mcoord 0 (𝓕 (Vdist hv 2))) := by
        simp only [map_sub]
        rw [Mcoord_comm 1 2, Mcoord_comm 0 2]
        calc Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 2))) + Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 2))) +
              Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 2)))
            = Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 2))) + Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 2))) +
              Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 2))) -
              (Mcoord 2 (Mcoord 0 (𝓕 (Vdist hv 0))) + Mcoord 2 (Mcoord 1 (𝓕 (Vdist hv 1))) +
                Mcoord 2 (Mcoord 2 (𝓕 (Vdist hv 2)))) := by rw [h2, sub_zero]
          _ = Mcoord 1 (Mcoord 1 (𝓕 (Vdist hv 2))) - Mcoord 2 (Mcoord 1 (𝓕 (Vdist hv 1))) -
              (Mcoord 2 (Mcoord 0 (𝓕 (Vdist hv 0))) - Mcoord 0 (Mcoord 0 (𝓕 (Vdist hv 2)))) := by abel
      simp_rw [ContinuousLinearMap.map_smul]
      rw [← smul_add, ← smul_add, hsub, ContinuousLinearMap.map_sub, smul_sub,
        ← ContinuousLinearMap.map_smul]
  have hfinal := congrArg (Mcoord j) hmain_k
  rw [Mcoord_Msq_comm, map_smul, ← fourier_lineDerivOp_eVec] at hfinal
  exact hfinal

def mult (j l : Fin 3) (ξ : E3) : ℂ := ((ξ j * ξ l / ‖ξ‖ ^ 2 : ℝ) : ℂ)

lemma norm_mult_le_one (j l : Fin 3) (ξ : E3) : ‖mult j l ξ‖ ≤ 1 := by
  rw [mult, Complex.norm_real, Real.norm_eq_abs]
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · have hpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    have h1 : |ξ j| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
    have h2 : |ξ l| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ l
    rw [abs_div, abs_of_pos hpos, abs_mul, div_le_one hpos]
    calc |ξ j| * |ξ l| ≤ ‖ξ‖ * ‖ξ‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      _ = ‖ξ‖ ^ 2 := (sq ‖ξ‖).symm

lemma measurable_mult (j l : Fin 3) : Measurable (mult j l) := by
  unfold mult
  fun_prop

lemma norm_sq_mul_mult (j l : Fin 3) (ξ : E3) :
    ((‖ξ‖ ^ 2 : ℝ) : ℂ) * mult j l ξ = (ξ j : ℂ) * (ξ l : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [mult]
  · have hne : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
    simp only [mult]
    norm_cast
    rw [mul_div_cancel₀ _ hne]

def gHatFun {ω : E3 → E3} (hω : MemLp ω 2 volume) (j k : Fin 3) (ξ : E3) : ℂ :=
  mult j (cyc2 k) ξ * What hω (cyc1 k) ξ -
    mult j (cyc1 k) ξ * What hω (cyc2 k) ξ

lemma memLp_gHatFun {ω : E3 → E3} (hω : MemLp ω 2 volume) (j k : Fin 3) :
    MemLp (gHatFun hω j k) 2 volume := by
  unfold gHatFun
  refine MemLp.sub ?_ ?_
  · refine (Lp.memLp (What hω (cyc1 k))).norm.mono' ?_ ?_
    · exact (measurable_mult j (cyc2 k)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    · filter_upwards with ξ
      rw [norm_mul]
      calc ‖mult j (cyc2 k) ξ‖ * ‖What hω (cyc1 k) ξ‖
          ≤ 1 * ‖What hω (cyc1 k) ξ‖ :=
            mul_le_mul_of_nonneg_right (norm_mult_le_one j (cyc2 k) ξ) (norm_nonneg _)
        _ = ‖What hω (cyc1 k) ξ‖ := one_mul _
  · refine (Lp.memLp (What hω (cyc2 k))).norm.mono' ?_ ?_
    · exact (measurable_mult j (cyc1 k)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    · filter_upwards with ξ
      rw [norm_mul]
      calc ‖mult j (cyc1 k) ξ‖ * ‖What hω (cyc2 k) ξ‖
          ≤ 1 * ‖What hω (cyc2 k) ξ‖ :=
            mul_le_mul_of_nonneg_right (norm_mult_le_one j (cyc1 k) ξ) (norm_nonneg _)
        _ = ‖What hω (cyc2 k) ξ‖ := one_mul _

def GhatLp {ω : E3 → E3} (hω : MemLp ω 2 volume) (j k : Fin 3) : Lp (α := E3) ℂ 2 volume :=
  (memLp_gHatFun hω j k).toLp (gHatFun hω j k)

def Glp {ω : E3 → E3} (hω : MemLp ω 2 volume) (j k : Fin 3) : Lp (α := E3) ℂ 2 volume :=
  𝓕⁻ (GhatLp hω j k)

lemma Msq_GhatLp_eq {ω : E3 → E3} (hω : MemLp ω 2 volume) (j k : Fin 3) :
    Msq (MeasureTheory.Lp.toTemperedDistribution (GhatLp hω j k)) =
      Mcoord j (Mcoord (cyc2 k) (MeasureTheory.Lp.toTemperedDistribution (What hω (cyc1 k))) -
        Mcoord (cyc1 k) (MeasureTheory.Lp.toTemperedDistribution (What hω (cyc2 k)))) := by
  ext u
  change (MeasureTheory.Lp.toTemperedDistribution (GhatLp hω j k))
      (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) u) =
    (Mcoord (cyc2 k) (MeasureTheory.Lp.toTemperedDistribution (What hω (cyc1 k))))
      (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ j : ℂ)) u) -
    (Mcoord (cyc1 k) (MeasureTheory.Lp.toTemperedDistribution (What hω (cyc2 k))))
      (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ j : ℂ)) u)
  simp only [Mcoord, TemperedDistribution.smulLeftCLM_apply_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply]
  have hint1 : Integrable (fun ξ : E3 ↦
      ((SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ (cyc2 k) : ℂ)))
        ((SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ j : ℂ))) u)) ξ •
        What hω (cyc1 k) ξ) volume := by
    have hψ := ((SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ (cyc2 k) : ℂ)))
      ((SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ j : ℂ))) u)).memLp 2 volume
    simpa [Pi.mul_def, mul_comm] using (Lp.memLp (What hω (cyc1 k))).integrable_mul hψ
  have hint2 : Integrable (fun ξ : E3 ↦
      ((SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ (cyc1 k) : ℂ)))
        ((SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ j : ℂ))) u)) ξ •
        What hω (cyc2 k) ξ) volume := by
    have hψ := ((SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ (cyc1 k) : ℂ)))
      ((SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (ξ j : ℂ))) u)).memLp 2 volume
    simpa [Pi.mul_def, mul_comm] using (Lp.memLp (What hω (cyc2 k))).integrable_mul hψ
  rw [← integral_sub hint1 hint2]
  apply integral_congr_ae
  filter_upwards [(memLp_gHatFun hω j k).coeFn_toLp] with ξ hξ
  change (GhatLp hω j k) ξ = gHatFun hω j k ξ at hξ
  rw [hξ, gHatFun]
  simp only [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_norm_sq_complex,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord _), smul_eq_mul]
  have e1 := norm_sq_mul_mult j (cyc2 k) ξ
  have e2 := norm_sq_mul_mult j (cyc1 k) ξ
  calc (((‖ξ‖ ^ 2 : ℝ) : ℂ) * u ξ) *
        (mult j (cyc2 k) ξ * What hω (cyc1 k) ξ -
         mult j (cyc1 k) ξ * What hω (cyc2 k) ξ)
      = u ξ * ((((‖ξ‖ ^ 2 : ℝ) : ℂ) * mult j (cyc2 k) ξ) * What hω (cyc1 k) ξ) -
        u ξ * ((((‖ξ‖ ^ 2 : ℝ) : ℂ) * mult j (cyc1 k) ξ) * What hω (cyc2 k) ξ) := by
          ring
    _ = u ξ * (((ξ j : ℂ) * (ξ (cyc2 k) : ℂ)) * What hω (cyc1 k) ξ) -
        u ξ * (((ξ j : ℂ) * (ξ (cyc1 k) : ℂ)) * What hω (cyc2 k) ξ) := by
          rw [e1, e2]
    _ = ((ξ (cyc2 k) : ℂ) * ((ξ j : ℂ) * u ξ)) * What hω (cyc1 k) ξ -
        ((ξ (cyc1 k) : ℂ) * ((ξ j : ℂ) * u ξ)) * What hω (cyc2 k) ξ := by
          ring

lemma Msq_fourier_diff_eq_zero {v ω : E3 → E3} (hv : MemLp v ⊤ volume)
    (hdiv : ∀ φ : 𝓢(E3, ℝ), ∫ x, ∑ j : Fin 3, v x j * ∂_{eVec j} φ x = 0)
    (hω : MemLp ω 2 volume)
    (hcurl : ∀ Φ : Fin 3 → 𝓢(E3, ℝ),
      ∫ x, (v x 0 * (∂_{eVec 1} (Φ 2) x - ∂_{eVec 2} (Φ 1) x) +
        v x 1 * (∂_{eVec 2} (Φ 0) x - ∂_{eVec 0} (Φ 2) x) +
        v x 2 * (∂_{eVec 0} (Φ 1) x - ∂_{eVec 1} (Φ 0) x)) =
      ∫ x, ∑ j : Fin 3, ω x j * Φ j x)
    (j k : Fin 3) :
    Msq (𝓕 (∂_{eVec j} (Vdist hv k) - MeasureTheory.Lp.toTemperedDistribution (Glp hω j k))) = 0 := by
  have hG : 𝓕 (MeasureTheory.Lp.toTemperedDistribution (Glp hω j k)) =
      MeasureTheory.Lp.toTemperedDistribution (GhatLp hω j k) := by
    rw [Glp, MeasureTheory.Lp.fourier_toTemperedDistribution_eq,
      FourierTransform.fourier_fourierInv_eq]
  rw [sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
    ← sub_eq_add_neg, map_sub, hG, Msq_GhatLp_eq, Msq_fourier_deriv_V hv hdiv hω hcurl j k,
    sub_self]

def rEps (ε : ℝ) (ξ : E3) : ℂ := (((ε + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)

def muEps (ε : ℝ) (ξ : E3) : ℂ := ((ε / (ε + ‖ξ‖ ^ 2) : ℝ) : ℂ)

lemma hasTemperateGrowth_rEps {ε : ℝ} (hε : 0 < ε) :
    Function.HasTemperateGrowth (rEps ε) := by
  let L : E3 →L[ℝ] E3 := (Real.sqrt ε)⁻¹ • ContinuousLinearMap.id ℝ E3
  have hL : Function.HasTemperateGrowth L := L.hasTemperateGrowth
  have hbase : Function.HasTemperateGrowth (fun ξ : E3 ↦ (1 + ‖L ξ‖ ^ 2) ^ (-1 : ℝ)) :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow E3 (-1)).comp hL
  have hmul : Function.HasTemperateGrowth (fun ξ : E3 ↦ ε⁻¹ * (1 + ‖L ξ‖ ^ 2) ^ (-1 : ℝ)) :=
    (Function.HasTemperateGrowth.const ε⁻¹).mul hbase
  have heq : (fun ξ : E3 ↦ ((ε + ‖ξ‖ ^ 2)⁻¹ : ℝ)) =
      fun ξ : E3 ↦ ε⁻¹ * (1 + ‖L ξ‖ ^ 2) ^ (-1 : ℝ) := by
    ext ξ
    have hLnorm : ‖L ξ‖ ^ 2 = ε⁻¹ * ‖ξ‖ ^ 2 := by
      simp only [L, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hε.le]
    rw [hLnorm, Real.rpow_neg_one]
    have h1 : ε * (1 + ε⁻¹ * ‖ξ‖ ^ 2) = ε + ‖ξ‖ ^ 2 := by
      rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    rw [← h1, mul_inv]
  have hreal : Function.HasTemperateGrowth (fun ξ : E3 ↦ ((ε + ‖ξ‖ ^ 2)⁻¹ : ℝ)) := by
    rw [heq]
    exact hmul
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hreal

lemma hasTemperateGrowth_muEps {ε : ℝ} (hε : 0 < ε) :
    Function.HasTemperateGrowth (muEps ε) := by
  have heq : muEps ε = fun ξ : E3 ↦ (ε : ℂ) * rEps ε ξ := by
    ext ξ
    simp [muEps, rEps, div_eq_mul_inv]
  rw [heq]
  exact (Function.HasTemperateGrowth.const (ε : ℂ)).mul (hasTemperateGrowth_rEps hε)

def φEps (ε : ℝ) (φ : 𝓢(E3, ℂ)) : 𝓢(E3, ℂ) :=
  𝓕 (SchwartzMap.smulLeftCLM ℂ (muEps ε) (𝓕⁻ φ))

lemma T_eq_T_φEps {T : 𝓢'(E3, ℂ)} (hT : Msq (𝓕 T) = 0) {ε : ℝ} (hε : 0 < ε) (φ : 𝓢(E3, ℂ)) :
    T φ = T (φEps ε φ) := by
  set u : 𝓢(E3, ℂ) := 𝓕⁻ φ
  have h1 : T φ = (𝓕 T) u := by
    have hu : 𝓕 u = φ := FourierTransform.fourier_fourierInv_eq φ
    rw [← hu, TemperedDistribution.fourier_apply]
  have h2 : T (φEps ε φ) = (𝓕 T) (SchwartzMap.smulLeftCLM ℂ (muEps ε) u) := by
    rw [φEps, TemperedDistribution.fourier_apply]
  have hdiff : u - SchwartzMap.smulLeftCLM ℂ (muEps ε) u =
      SchwartzMap.smulLeftCLM ℂ (fun ξ : E3 ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ))
        (SchwartzMap.smulLeftCLM ℂ (rEps ε) u) := by
    ext ξ
    simp only [sub_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_muEps hε),
      SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_norm_sq_complex,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_rEps hε),
      smul_eq_mul]
    have hpos : (ε + ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have halg : (1 : ℂ) - muEps ε ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) * rEps ε ξ := by
      simp only [muEps, rEps]
      norm_cast
      field_simp [hpos]
      ring
    calc u ξ - muEps ε ξ * u ξ = (1 - muEps ε ξ) * u ξ := by ring
      _ = (((‖ξ‖ ^ 2 : ℝ) : ℂ) * rEps ε ξ) * u ξ := by rw [halg]
      _ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (rEps ε ξ * u ξ) := by ring
  have hzero : T φ - T (φEps ε φ) = 0 := by
    rw [h1, h2, ← map_sub, hdiff]
    change Msq (𝓕 T) (SchwartzMap.smulLeftCLM ℂ (rEps ε) u) = 0
    rw [hT]
    rfl
  exact sub_eq_zero.mp hzero

lemma tendsto_integral_φEps_mul_G (G : Lp (α := E3) ℂ 2 volume) (φ : 𝓢(E3, ℂ)) :
    Tendsto (fun n : ℕ ↦ ‖∫ x, φEps ((n : ℝ) + 1)⁻¹ φ x * G x‖) atTop (𝓝 0) := by
  set u : 𝓢(E3, ℂ) := 𝓕⁻ φ
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hbound : ∀ n : ℕ, ‖∫ x, φEps (ε n) φ x * G x‖ ≤
      (∫ ξ, ‖muEps (ε n) ξ * u ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x, ‖G x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro n
    have hφ2 : MemLp (fun x ↦ φEps (ε n) φ x) (ENNReal.ofReal 2) volume := by
      simpa using (φEps (ε n) φ).memLp 2 volume
    have hG2 : MemLp (fun x ↦ G x) (ENNReal.ofReal 2) volume := by
      simpa using Lp.memLp G
    have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hφ2 hG2
    have h1 : ‖∫ x, φEps (ε n) φ x * G x‖ ≤ ∫ x, ‖φEps (ε n) φ x‖ * ‖G x‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; ext x; exact norm_mul _ _
    have h2 : ∫ x, ‖φEps (ε n) φ x‖ ^ (2 : ℝ) = ∫ ξ, ‖muEps (ε n) ξ * u ξ‖ ^ 2 := by
      simp_rw [Real.rpow_two]
      rw [φEps, SchwartzMap.integral_norm_sq_fourier]
      congr 1; ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_muEps (hε n)), smul_eq_mul]
    exact h1.trans (hcs.trans_eq (by rw [h2]))
  have hlim : Tendsto (fun n : ℕ ↦ ∫ ξ, ‖muEps (ε n) ξ * u ξ‖ ^ 2) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ (_ : E3), (0 : ℝ) := by simp
    rw [hzero]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖u ξ‖ ^ 2)
      (fun n ↦ ?_) ?_ ?_ ?_
    · have hint_n : Integrable (fun ξ ↦ ‖(SchwartzMap.smulLeftCLM ℂ (muEps (ε n)) u) ξ‖ ^ 2)
          volume := ((SchwartzMap.smulLeftCLM ℂ (muEps (ε n)) u).memLp 2 volume).norm.integrable_sq
      refine hint_n.aestronglyMeasurable.congr (ae_of_all _ fun ξ ↦ ?_)
      simp [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_muEps (hε n)), smul_eq_mul]
    · exact (u.memLp 2 volume).norm.integrable_sq
    · intro n
      refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul]
      have hmu : ‖muEps (ε n) ξ‖ ≤ 1 := by
        rw [muEps, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (hε n).le (by positivity)),
          div_le_one (by positivity)]
        exact le_add_of_nonneg_right (sq_nonneg _)
      calc (‖muEps (ε n) ξ‖ * ‖u ξ‖) ^ 2 ≤ (1 * ‖u ξ‖) ^ 2 := by
            gcongr
        _ = ‖u ξ‖ ^ 2 := by simp
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E3))] with ξ hξ
      have hξpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
      have hε_lim : Tendsto ε atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmu_lim : Tendsto (fun n ↦ muEps (ε n) ξ) atTop (𝓝 0) := by
        have hdiv : Tendsto (fun n ↦ ε n / (ε n + ‖ξ‖ ^ 2)) atTop (𝓝 (0 / (0 + ‖ξ‖ ^ 2))) :=
          hε_lim.div (hε_lim.add tendsto_const_nhds) (by positivity)
        rw [zero_div] at hdiv
        exact (Complex.continuous_ofReal.tendsto 0).comp hdiv
      have hsq : Tendsto (fun n ↦ ‖muEps (ε n) ξ * u ξ‖ ^ 2) atTop (𝓝 (‖(0 : ℂ) * u ξ‖ ^ 2)) :=
        ((hmu_lim.mul tendsto_const_nhds).norm.pow 2)
      simpa using hsq
  have hrhs : Tendsto (fun n : ℕ ↦ (∫ ξ, ‖muEps (ε n) ξ * u ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
      (∫ x, ‖G x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hr := (hlim.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).mul_const
      ((∫ x, ‖G x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun n ↦ norm_nonneg _) hbound

lemma integral_norm_schwartz_le (f : 𝓢(E3, ℂ)) :
    ∫ x : E3, ‖f x‖ ≤
      (∫ x : E3, ((1 + ‖x‖ ^ 2)⁻¹) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (2 * ((∫ x : E3, ‖f x‖ ^ 2) +
          (∫ x : E3, ‖((‖x‖ ^ 2 : ℝ) : ℂ) * f x‖ ^ 2))) ^ (1 / 2 : ℝ) := by
  let w : E3 → ℝ := fun x ↦ (1 + ‖x‖ ^ 2)⁻¹
  let g : E3 → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) * ‖f x‖
  have hw_int : Integrable (fun x : E3 ↦ (w x) ^ 2) volume := by
    have h4 := integrable_rpow_neg_one_add_norm_sq (E := E3) (μ := volume) (r := 4)
      (by norm_num [finrank_euclideanSpace_fin])
    refine h4.congr (ae_of_all _ fun x ↦ ?_)
    have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    dsimp only
    rw [show (-4 / 2 : ℝ) = -2 by norm_num, Real.rpow_neg hpos.le, Real.rpow_two]
    simp [w, inv_pow]
  have hw_mem : MemLp w (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq (by fun_prop)]
    exact hw_int
  have hf_sq1 : Integrable (fun x : E3 ↦ ‖f x‖ ^ 2) volume := (f.memLp 2 volume).norm.integrable_sq
  have hf_sq2 : Integrable (fun x : E3 ↦ ‖((‖x‖ ^ 2 : ℝ) : ℂ) * f x‖ ^ 2) volume := by
    have hf' := (SchwartzMap.smulLeftCLM ℂ (fun x : E3 ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) f).memLp 2 volume
    refine hf'.norm.integrable_sq.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_norm_sq_complex, smul_eq_mul]
  have hg_sq_le : ∀ x : E3, (g x) ^ 2 ≤ 2 * (‖f x‖ ^ 2 + ‖((‖x‖ ^ 2 : ℝ) : ℂ) * f x‖ ^ 2) := by
    intro x
    have hge : g x = ‖f x‖ + ‖((‖x‖ ^ 2 : ℝ) : ℂ) * f x‖ := by
      simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), add_mul, one_mul]
    rw [hge]
    nlinarith [sq_nonneg (‖f x‖ - ‖((‖x‖ ^ 2 : ℝ) : ℂ) * f x‖)]
  have hg_sq_int : Integrable (fun x : E3 ↦ (g x) ^ 2) volume := by
    refine ((hf_sq1.add hf_sq2).const_mul 2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hg_sq_le x
  have hg_mem : MemLp g (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq (by fun_prop)]
    exact hg_sq_int
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun x ↦ inv_nonneg.mpr (by positivity))
    (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (norm_nonneg _)) hw_mem hg_mem
  have hfg : (fun x : E3 ↦ ‖f x‖) = fun x : E3 ↦ w x * g x := by
    ext x
    have hne : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    simp [w, g, ← mul_assoc, inv_mul_cancel₀ hne]
  have hg_int_le : ∫ x : E3, (g x) ^ (2 : ℝ) ≤
      2 * ((∫ x : E3, ‖f x‖ ^ 2) + (∫ x : E3, ‖((‖x‖ ^ 2 : ℝ) : ℂ) * f x‖ ^ 2)) := by
    simp_rw [Real.rpow_two]
    have hadd := (integral_add hf_sq1 hf_sq2).symm
    change (∫ x : E3, ‖f x‖ ^ 2) + (∫ x : E3, ‖((‖x‖ ^ 2 : ℝ) : ℂ) * f x‖ ^ 2) =
      ∫ x : E3, (‖f x‖ ^ 2 + ‖((‖x‖ ^ 2 : ℝ) : ℂ) * f x‖ ^ 2) at hadd
    rw [hadd, ← integral_const_mul]
    exact integral_mono hg_sq_int ((hf_sq1.add hf_sq2).const_mul 2) hg_sq_le
  rw [hfg]
  refine hcs.trans ?_
  gcongr

def gFun (ε : ℝ) (j : Fin 3) (ξ : E3) : ℝ := ε * ξ j / (ε + ‖ξ‖ ^ 2)

lemma hasTemperateGrowth_gFun {ε : ℝ} (hε : 0 < ε) (j : Fin 3) :
    Function.HasTemperateGrowth (fun ξ : E3 ↦ (gFun ε j ξ : ℂ)) := by
  have heq : (fun ξ : E3 ↦ (gFun ε j ξ : ℂ)) = fun ξ : E3 ↦ (ξ j : ℂ) * muEps ε ξ := by
    ext ξ
    simp only [gFun, muEps]
    norm_cast
    ring
  rw [heq]
  exact (hasTemperateGrowth_coord j).mul (hasTemperateGrowth_muEps hε)

def hEps (ε : ℝ) (j : Fin 3) (u : 𝓢(E3, ℂ)) : 𝓢(E3, ℂ) :=
  -(2 * π * Complex.I : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun ξ : E3 ↦ (gFun ε j ξ : ℂ)) u

lemma fEps_eq_fourier_hEps {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (φ : 𝓢(E3, ℂ)) :
    ∂_{eVec j} (φEps ε φ) = 𝓕 (hEps ε j (𝓕⁻ φ)) := by
  set u : 𝓢(E3, ℂ) := 𝓕⁻ φ
  have hinv : 𝓕⁻ (∂_{eVec j} (φEps ε φ)) = hEps ε j u := by
    rw [φEps, SchwartzMap.fourierInv_lineDerivOp_eq, FourierTransform.fourierInv_fourier_eq]
    ext ξ
    simp only [hEps, smul_apply, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left (eVec j)),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_muEps hε),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_gFun hε j)]
    rw [inner_eVec, Complex.real_smul]
    simp only [gFun, muEps]
    push_cast
    ring
  rw [← hinv, FourierTransform.fourier_fourierInv_eq]

lemma integral_norm_sq_mul_fEps {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (φ : 𝓢(E3, ℂ)) :
    ∫ x : E3, ‖((‖x‖ ^ 2 : ℝ) : ℂ) * ∂_{eVec j} (φEps ε φ) x‖ ^ 2 =
      ((2 * π) ^ 4)⁻¹ * ∫ ξ : E3, ‖Δ (hEps ε j (𝓕⁻ φ)) ξ‖ ^ 2 := by
  set h := hEps ε j (𝓕⁻ φ)
  have hlap : 𝓕 (Δ h) = -(2 * π) ^ 2 •
      SchwartzMap.smulLeftCLM ℂ (fun x : E3 ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) (∂_{eVec j} (φEps ε φ)) := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM,
      ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ (Function.hasTemperateGrowth_norm_sq E3),
      SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_smul,
      FourierTransform.fourier_fourierInv_eq, fEps_eq_fourier_hEps hε j φ]
    rfl
  have hpl : ∫ ξ : E3, ‖Δ h ξ‖ ^ 2 = ∫ x : E3, ‖𝓕 (Δ h) x‖ ^ 2 :=
    (SchwartzMap.integral_norm_sq_fourier (Δ h)).symm
  have hnorm : ∀ x : E3, ‖𝓕 (Δ h) x‖ ^ 2 =
      (2 * π) ^ 4 * ‖((‖x‖ ^ 2 : ℝ) : ℂ) * ∂_{eVec j} (φEps ε φ) x‖ ^ 2 := by
    intro x
    rw [hlap]
    simp only [smul_apply, neg_smul, neg_apply, norm_neg,
      SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_norm_sq_complex, smul_eq_mul]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring_nf
  rw [hpl]
  simp_rw [hnorm, integral_const_mul]
  have hpi : (2 * π) ^ 4 ≠ 0 := pow_ne_zero 4 (by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

lemma lineDerivOp_eq_of_hasDerivAt (F : 𝓢(E3, ℂ)) (m ξ : E3) (w : ℂ)
    (h : HasDerivAt (fun t : ℝ ↦ F (ξ + t • m)) w 0) :
    ∂_{m} F ξ = w := by
  have hc : HasDerivAt (fun t : ℝ ↦ F (ξ + t • m)) (fderiv ℝ F ξ m) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • m) m 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const m |>.const_add ξ
    have hf : HasFDerivAt (⇑F) (fderiv ℝ F ξ) (ξ + (0 : ℝ) • m) := by
      simpa using F.hasFDerivAt ξ
    exact hf.comp_hasDerivAt 0 hline
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact hc.unique h

lemma norm_sq_add_smul_eVec (ξ : E3) (a : Fin 3) (t : ℝ) :
    ‖ξ + t • eVec a‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * ξ a * t + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, inner_eVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have he : ‖eVec a‖ = 1 := by
    simp [eVec, PiLp.norm_single]
  rw [he, one_pow, mul_one]
  ring

lemma coord_add_smul_eVec (ξ : E3) (j a : Fin 3) (t : ℝ) :
    (ξ + t • eVec a) j = ξ j + (if j = a then t else 0) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eVec, PiLp.single_apply]
  split_ifs <;> simp

def g1 (ε : ℝ) (j a : Fin 3) (ξ : E3) : ℝ :=
  ε * (if j = a then 1 else 0) / (ε + ‖ξ‖ ^ 2) -
    2 * ε * ξ j * ξ a / (ε + ‖ξ‖ ^ 2) ^ 2

def g2 (ε : ℝ) (j a : Fin 3) (ξ : E3) : ℝ :=
  -2 * ε * (2 * (if j = a then 1 else 0) * ξ a + ξ j) / (ε + ‖ξ‖ ^ 2) ^ 2 +
    8 * ε * ξ j * (ξ a) ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3

lemma hasDerivAt_gFun {ε : ℝ} (hε : 0 < ε) (j a : Fin 3) (ξ : E3) :
    HasDerivAt (fun t : ℝ ↦ gFun ε j (ξ + t • eVec a)) (g1 ε j a ξ) 0 := by
  have heq : (fun t : ℝ ↦ gFun ε j (ξ + t • eVec a)) =
      fun t : ℝ ↦ (ε * (ξ j + (if j = a then t else 0))) /
        (ε + (‖ξ‖ ^ 2 + 2 * ξ a * t + t ^ 2)) := by
    ext t
    simp only [gFun, coord_add_smul_eVec, norm_sq_add_smul_eVec]
  rw [heq]
  have hnum : HasDerivAt (fun t : ℝ ↦ ε * (ξ j + (if j = a then t else 0)))
      (ε * (if j = a then 1 else 0)) 0 := by
    by_cases hja : j = a
    · subst hja
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (ξ j)).const_mul ε
    · simp [hja, hasDerivAt_const]
  have hden : HasDerivAt (fun t : ℝ ↦ ε + (‖ξ‖ ^ 2 + 2 * ξ a * t + t ^ 2)) (2 * ξ a) 0 := by
    have ht1 : HasDerivAt (fun t : ℝ ↦ 2 * ξ a * t) (2 * ξ a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * ξ a)
    have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    simpa using (((ht1.const_add (‖ξ‖ ^ 2)).add ht2).const_add ε)
  have hne : ε + (‖ξ‖ ^ 2 + 2 * ξ a * 0 + (0 : ℝ) ^ 2) ≠ 0 := by simp; positivity
  refine (hnum.fun_div hden hne).congr_deriv ?_
  have hpos : ε + ‖ξ‖ ^ 2 ≠ 0 := by positivity
  by_cases hja : j = a
  · simp [hja, g1]; field_simp [hpos]
  · simp [hja, g1]; field_simp [hpos]

lemma hasDerivAt_g1 {ε : ℝ} (hε : 0 < ε) (j a : Fin 3) (ξ : E3) :
    HasDerivAt (fun t : ℝ ↦ g1 ε j a (ξ + t • eVec a)) (g2 ε j a ξ) 0 := by
  let d : ℝ → ℝ := fun t ↦ ε + (‖ξ‖ ^ 2 + 2 * ξ a * t + t ^ 2)
  have hd : HasDerivAt d (2 * ξ a) 0 := by
    have ht1 : HasDerivAt (fun t : ℝ ↦ 2 * ξ a * t) (2 * ξ a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * ξ a)
    have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    simpa [d] using (((ht1.const_add (‖ξ‖ ^ 2)).add ht2).const_add ε)
  have hd0 : d 0 ≠ 0 := by simp [d]; positivity
  have hd2_deriv : HasDerivAt (fun t : ℝ ↦ (d t) ^ 2) (2 * (d 0) ^ 1 * (2 * ξ a)) 0 :=
    hd.pow 2
  have hd2_ne : (d 0) ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  have ht1 : HasDerivAt (fun t : ℝ ↦ ε * (if j = a then (1 : ℝ) else 0) / d t)
      ((0 * d 0 - ε * (if j = a then (1 : ℝ) else 0) * (2 * ξ a)) / (d 0) ^ 2) 0 :=
    (hasDerivAt_const 0 _).fun_div hd hd0
  have hc_j : HasDerivAt (fun t : ℝ ↦ ξ j + (if j = a then t else 0))
      (if j = a then 1 else 0) 0 := by
    by_cases hja : j = a
    · simp [hja]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (ξ a)
    · simp [hja, hasDerivAt_const]
  have hc_a : HasDerivAt (fun t : ℝ ↦ ξ a + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (ξ a)
  have hnum2 : HasDerivAt (fun t : ℝ ↦ 2 * ε * (ξ j + (if j = a then t else 0)) * (ξ a + t))
      (2 * ε * ((if j = a then 1 else 0) * ξ a + ξ j * 1)) 0 := by
    refine ((hc_j.const_mul (2 * ε)).fun_mul hc_a).congr_deriv ?_
    by_cases hja : j = a
    · simp [hja]; ring
    · simp [hja]
  have ht2 := hnum2.fun_div hd2_deriv hd2_ne
  have heq : (fun t : ℝ ↦ g1 ε j a (ξ + t • eVec a)) =
      fun t : ℝ ↦ ε * (if j = a then (1 : ℝ) else 0) / d t -
        2 * ε * (ξ j + (if j = a then t else 0)) * (ξ a + t) / (d t) ^ 2 := by
    ext t
    simp only [g1, coord_add_smul_eVec, norm_sq_add_smul_eVec, d]
    by_cases hja : j = a
    · simp [hja]
    · simp [hja]
  rw [heq]
  refine (ht1.fun_sub ht2).congr_deriv ?_
  have hpos : ε + ‖ξ‖ ^ 2 ≠ 0 := by positivity
  by_cases hja : j = a
  · simp [hja, g2, d]; field_simp [hpos]; ring
  · simp [hja, g2, d]; field_simp [hpos]; ring

lemma laplacian_gFun_smul {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (u : 𝓢(E3, ℂ)) (ξ : E3) :
    Δ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (gFun ε j ξ : ℂ)) u) ξ =
      ∑ a : Fin 3, ((g2 ε j a ξ : ℂ) * u ξ + 2 * (g1 ε j a ξ : ℂ) * ∂_{eVec a} u ξ +
        (gFun ε j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ) := by
  set F : 𝓢(E3, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (gFun ε j ξ : ℂ)) u
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hb : EuclideanSpace.basisFun (Fin 3) ℝ a = eVec a := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [hb]
  have hF1 : ∀ η : E3, ∂_{eVec a} F η =
      (g1 ε j a η : ℂ) * u η + (gFun ε j η : ℂ) * ∂_{eVec a} u η := by
    intro η
    refine lineDerivOp_eq_of_hasDerivAt F (eVec a) η _ ?_
    have heq : (fun t : ℝ ↦ F (η + t • eVec a)) =
        fun t : ℝ ↦ (gFun ε j (η + t • eVec a) : ℂ) * u (η + t • eVec a) := by
      ext t
      simp [F, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_gFun hε j), smul_eq_mul]
    rw [heq]
    have hg : HasDerivAt (fun t : ℝ ↦ (gFun ε j (η + t • eVec a) : ℂ)) (g1 ε j a η : ℂ) 0 := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_gFun hε j a η)
    have hu : HasDerivAt (fun t : ℝ ↦ u (η + t • eVec a)) (∂_{eVec a} u η) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ η + t • eVec a) (eVec a) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (eVec a) |>.const_add η
      have hfu : HasFDerivAt (⇑u) (fderiv ℝ u η) (η + (0 : ℝ) • eVec a) := by
        simpa using u.hasFDerivAt η
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact hfu.comp_hasDerivAt 0 hline
    exact (hg.fun_mul hu).congr_deriv (by simp only [zero_smul, add_zero])
  refine lineDerivOp_eq_of_hasDerivAt (∂_{eVec a} F) (eVec a) ξ _ ?_
  have heq : (fun t : ℝ ↦ (∂_{eVec a} F) (ξ + t • eVec a)) =
      fun t : ℝ ↦ (g1 ε j a (ξ + t • eVec a) : ℂ) * u (ξ + t • eVec a) +
        (gFun ε j (ξ + t • eVec a) : ℂ) * ∂_{eVec a} u (ξ + t • eVec a) := by
    ext t
    exact hF1 (ξ + t • eVec a)
  rw [heq]
  have hg1 : HasDerivAt (fun t : ℝ ↦ (g1 ε j a (ξ + t • eVec a) : ℂ)) (g2 ε j a ξ : ℂ) 0 := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_g1 hε j a ξ)
  have hg0 : HasDerivAt (fun t : ℝ ↦ (gFun ε j (ξ + t • eVec a) : ℂ)) (g1 ε j a ξ : ℂ) 0 := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_gFun hε j a ξ)
  have hu1 : HasDerivAt (fun t : ℝ ↦ u (ξ + t • eVec a)) (∂_{eVec a} u ξ) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • eVec a) (eVec a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (eVec a) |>.const_add ξ
    have hfu : HasFDerivAt (⇑u) (fderiv ℝ u ξ) (ξ + (0 : ℝ) • eVec a) := by
      simpa using u.hasFDerivAt ξ
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact hfu.comp_hasDerivAt 0 hline
  have hu2 : HasDerivAt (fun t : ℝ ↦ ∂_{eVec a} u (ξ + t • eVec a)) (∂_{eVec a} (∂_{eVec a} u) ξ) 0 := by
    set du : 𝓢(E3, ℂ) := ∂_{eVec a} u
    have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • eVec a) (eVec a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (eVec a) |>.const_add ξ
    have hfdu : HasFDerivAt (⇑du) (fderiv ℝ du ξ) (ξ + (0 : ℝ) • eVec a) := by
      simpa using du.hasFDerivAt ξ
    change HasDerivAt (fun t : ℝ ↦ du (ξ + t • eVec a)) (∂_{eVec a} du ξ) 0
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact hfdu.comp_hasDerivAt 0 hline
  refine ((hg1.fun_mul hu1).fun_add (hg0.fun_mul hu2)).congr_deriv ?_
  simp only [zero_smul, add_zero]
  ring

lemma abs_gFun_le {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (ξ : E3) :
    |gFun ε j ξ| ≤ Real.sqrt ε / 2 := by
  have hpos : 0 < ε + ‖ξ‖ ^ 2 := by positivity
  have hcoord : |ξ j| ≤ ‖ξ‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
  have ham : 2 * Real.sqrt ε * ‖ξ‖ ≤ ε + ‖ξ‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt ε - ‖ξ‖) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hε.le]
  rw [gFun, abs_div, abs_of_pos hpos, abs_mul, abs_of_pos hε]
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  calc ε * |ξ j| * 2 ≤ ε * ‖ξ‖ * 2 := by gcongr
    _ = Real.sqrt ε * (2 * Real.sqrt ε * ‖ξ‖) := by
          rw [mul_comm 2 (Real.sqrt ε), ← mul_assoc, ← mul_assoc, Real.mul_self_sqrt hε.le]
          ring
    _ ≤ Real.sqrt ε * (ε + ‖ξ‖ ^ 2) := by gcongr

lemma abs_g1_le {ε : ℝ} (hε : 0 < ε) (j a : Fin 3) (ξ : E3) :
    |g1 ε j a ξ| ≤ 3 * ε / (ε + ‖ξ‖ ^ 2) := by
  have hpos : 0 < ε + ‖ξ‖ ^ 2 := by positivity
  have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
  have h2 : |ξ a| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ a
  have hsq : ‖ξ‖ ^ 2 ≤ ε + ‖ξ‖ ^ 2 := le_add_of_nonneg_left hε.le
  have hind : |(if j = a then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have ht1 : |ε * (if j = a then (1 : ℝ) else 0) / (ε + ‖ξ‖ ^ 2)| ≤ ε / (ε + ‖ξ‖ ^ 2) := by
    rw [abs_div, abs_of_pos hpos, abs_mul, abs_of_pos hε]
    gcongr
    simpa using mul_le_of_le_one_right hε.le hind
  have ht2 : |2 * ε * ξ j * ξ a / (ε + ‖ξ‖ ^ 2) ^ 2| ≤ 2 * ε / (ε + ‖ξ‖ ^ 2) := by
    rw [abs_div, abs_of_pos (pow_pos hpos 2), abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε]
    rw [div_le_div_iff₀ (pow_pos hpos 2) hpos]
    calc 2 * ε * |ξ j| * |ξ a| * (ε + ‖ξ‖ ^ 2)
        ≤ 2 * ε * ‖ξ‖ * ‖ξ‖ * (ε + ‖ξ‖ ^ 2) := by gcongr
      _ = 2 * ε * ‖ξ‖ ^ 2 * (ε + ‖ξ‖ ^ 2) := by ring
      _ ≤ 2 * ε * (ε + ‖ξ‖ ^ 2) * (ε + ‖ξ‖ ^ 2) := by gcongr
      _ = 2 * ε * (ε + ‖ξ‖ ^ 2) ^ 2 := by ring
  calc |g1 ε j a ξ|
      ≤ |ε * (if j = a then (1 : ℝ) else 0) / (ε + ‖ξ‖ ^ 2)| +
        |2 * ε * ξ j * ξ a / (ε + ‖ξ‖ ^ 2) ^ 2| := abs_sub _ _
    _ ≤ ε / (ε + ‖ξ‖ ^ 2) + 2 * ε / (ε + ‖ξ‖ ^ 2) := add_le_add ht1 ht2
    _ = 3 * ε / (ε + ‖ξ‖ ^ 2) := by ring

lemma sq_g2_le {ε : ℝ} (hε : 0 < ε) (j a : Fin 3) (ξ : E3) :
    (g2 ε j a ξ) ^ 2 ≤ 200 * ε ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3 := by
  have hpos : 0 < ε + ‖ξ‖ ^ 2 := by positivity
  have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
  have h2 : |ξ a| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ a
  have hsq : ‖ξ‖ ^ 2 ≤ ε + ‖ξ‖ ^ 2 := le_add_of_nonneg_left hε.le
  have hind : |(if j = a then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have ha_sq : (g2 ε j a ξ) ^ 2 ≤
      2 * ((-2 * ε * (2 * (if j = a then 1 else 0) * ξ a + ξ j) / (ε + ‖ξ‖ ^ 2) ^ 2) ^ 2 +
        (8 * ε * ξ j * (ξ a) ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3) ^ 2) := by
    rw [g2]
    nlinarith [sq_nonneg ((-2 * ε * (2 * (if j = a then 1 else 0) * ξ a + ξ j) / (ε + ‖ξ‖ ^ 2) ^ 2) -
      (8 * ε * ξ j * (ξ a) ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3))]
  have hlin : |2 * (if j = a then (1 : ℝ) else 0) * ξ a + ξ j| ≤ 3 * ‖ξ‖ := by
    calc |2 * (if j = a then (1 : ℝ) else 0) * ξ a + ξ j|
        ≤ |2 * (if j = a then (1 : ℝ) else 0) * ξ a| + |ξ j| := abs_add_le _ _
      _ = 2 * |(if j = a then (1 : ℝ) else 0)| * |ξ a| + |ξ j| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * 1 * ‖ξ‖ + ‖ξ‖ := by gcongr
      _ = 3 * ‖ξ‖ := by ring
  have ht1 : (-2 * ε * (2 * (if j = a then (1 : ℝ) else 0) * ξ a + ξ j) /
      (ε + ‖ξ‖ ^ 2) ^ 2) ^ 2 ≤ 36 * ε ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3 := by
    rw [div_pow, div_le_div_iff₀ (pow_pos (pow_pos hpos 2) 2) (pow_pos hpos 3)]
    have hnum : (-2 * ε * (2 * (if j = a then (1 : ℝ) else 0) * ξ a + ξ j)) ^ 2 ≤
        36 * ε ^ 2 * ‖ξ‖ ^ 2 := by
      calc (-2 * ε * (2 * (if j = a then (1 : ℝ) else 0) * ξ a + ξ j)) ^ 2
          = 4 * ε ^ 2 * |2 * (if j = a then (1 : ℝ) else 0) * ξ a + ξ j| ^ 2 := by
              rw [sq_abs]; ring
        _ ≤ 4 * ε ^ 2 * (3 * ‖ξ‖) ^ 2 := by gcongr
        _ = 36 * ε ^ 2 * ‖ξ‖ ^ 2 := by ring
    calc (-2 * ε * (2 * (if j = a then (1 : ℝ) else 0) * ξ a + ξ j)) ^ 2 * (ε + ‖ξ‖ ^ 2) ^ 3
        ≤ 36 * ε ^ 2 * ‖ξ‖ ^ 2 * (ε + ‖ξ‖ ^ 2) ^ 3 := by gcongr
      _ ≤ 36 * ε ^ 2 * (ε + ‖ξ‖ ^ 2) * (ε + ‖ξ‖ ^ 2) ^ 3 := by gcongr
      _ = 36 * ε ^ 2 * ((ε + ‖ξ‖ ^ 2) ^ 2) ^ 2 := by ring
  have ht2 : (8 * ε * ξ j * (ξ a) ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3) ^ 2 ≤
      64 * ε ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3 := by
    rw [div_pow, div_le_div_iff₀ (pow_pos (pow_pos hpos 3) 2) (pow_pos hpos 3)]
    have hnum : (8 * ε * ξ j * (ξ a) ^ 2) ^ 2 ≤ 64 * ε ^ 2 * (‖ξ‖ ^ 2) ^ 3 := by
      calc (8 * ε * ξ j * (ξ a) ^ 2) ^ 2
          = 64 * ε ^ 2 * (|ξ j| ^ 2 * (|ξ a| ^ 2) ^ 2) := by
              simp only [sq_abs]; ring
        _ ≤ 64 * ε ^ 2 * (‖ξ‖ ^ 2 * (‖ξ‖ ^ 2) ^ 2) := by gcongr
        _ = 64 * ε ^ 2 * (‖ξ‖ ^ 2) ^ 3 := by ring
    calc (8 * ε * ξ j * (ξ a) ^ 2) ^ 2 * (ε + ‖ξ‖ ^ 2) ^ 3
        ≤ 64 * ε ^ 2 * (‖ξ‖ ^ 2) ^ 3 * (ε + ‖ξ‖ ^ 2) ^ 3 := by gcongr
      _ ≤ 64 * ε ^ 2 * (ε + ‖ξ‖ ^ 2) ^ 3 * (ε + ‖ξ‖ ^ 2) ^ 3 := by gcongr
      _ = 64 * ε ^ 2 * ((ε + ‖ξ‖ ^ 2) ^ 3) ^ 2 := by ring
  calc (g2 ε j a ξ) ^ 2
      ≤ 2 * (36 * ε ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3 + 64 * ε ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3) :=
        ha_sq.trans (by gcongr)
    _ = 200 * ε ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3 := by ring

lemma integrable_inv_one_add_sq_pow_two :
    Integrable (fun η : E3 ↦ (1 + ‖η‖ ^ 2) ^ (-2 : ℝ)) volume := by
  have h4 := integrable_rpow_neg_one_add_norm_sq (E := E3) (μ := volume) (r := 4)
    (by norm_num [finrank_euclideanSpace_fin])
  simpa [show (-4 / 2 : ℝ) = -2 by norm_num] using h4

lemma integrable_inv_one_add_sq_pow_three :
    Integrable (fun η : E3 ↦ (1 + ‖η‖ ^ 2) ^ (-3 : ℝ)) volume := by
  have h6 := integrable_rpow_neg_one_add_norm_sq (E := E3) (μ := volume) (r := 6)
    (by norm_num [finrank_euclideanSpace_fin])
  simpa [show (-6 / 2 : ℝ) = -3 by norm_num] using h6

lemma integral_eps_sq_div_sq {ε : ℝ} (hε : 0 < ε) :
    ∫ ξ : E3, ε ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 2 =
      (Real.sqrt ε) ^ 3 * ∫ η : E3, (1 + ‖η‖ ^ 2) ^ (-2 : ℝ) := by
  have hscale := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
    (fun η : E3 ↦ (1 + ‖η‖ ^ 2) ^ (-2 : ℝ)) (Real.sqrt_nonneg ε)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hscale
  rw [← hscale]
  congr 1; ext ξ
  have hpos : 0 < 1 + ‖(Real.sqrt ε)⁻¹ • ξ‖ ^ 2 := by positivity
  have hnorm : ‖(Real.sqrt ε)⁻¹ • ξ‖ ^ 2 = ε⁻¹ * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hε.le]
  rw [Real.rpow_neg hpos.le, hnorm, show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]
  have hne : ε ≠ 0 := hε.ne'
  have hne2 : ε + ‖ξ‖ ^ 2 ≠ 0 := by positivity
  field_simp [hne, hne2]

lemma integral_eps_sq_div_cube {ε : ℝ} (hε : 0 < ε) :
    ∫ ξ : E3, ε ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3 =
      Real.sqrt ε * ∫ η : E3, (1 + ‖η‖ ^ 2) ^ (-3 : ℝ) := by
  have hscale := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
    (fun η : E3 ↦ (1 + ‖η‖ ^ 2) ^ (-3 : ℝ)) (Real.sqrt_nonneg ε)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hscale
  have hdiv : (fun ξ : E3 ↦ ε ^ 2 / (ε + ‖ξ‖ ^ 2) ^ 3) =
      fun ξ : E3 ↦ ε⁻¹ * (1 + ‖(Real.sqrt ε)⁻¹ • ξ‖ ^ 2) ^ (-3 : ℝ) := by
    ext ξ
    have hpos : 0 < 1 + ‖(Real.sqrt ε)⁻¹ • ξ‖ ^ 2 := by positivity
    have hnorm : ‖(Real.sqrt ε)⁻¹ • ξ‖ ^ 2 = ε⁻¹ * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hε.le]
    rw [Real.rpow_neg hpos.le, hnorm, show (3 : ℝ) = (3 : ℕ) by rfl, Real.rpow_natCast]
    have hne : ε ≠ 0 := hε.ne'
    have hne2 : ε + ‖ξ‖ ^ 2 ≠ 0 := by positivity
    field_simp [hne, hne2]
  rw [hdiv, integral_const_mul, hscale, ← mul_assoc]
  congr 1
  calc ε⁻¹ * (Real.sqrt ε) ^ 3
      = ε⁻¹ * ((Real.sqrt ε) ^ 2 * Real.sqrt ε) := by ring
    _ = ε⁻¹ * (ε * Real.sqrt ε) := by rw [Real.sq_sqrt hε.le]
    _ = Real.sqrt ε := by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

lemma tendsto_integral_norm_sq_hEps (j : Fin 3) (u : 𝓢(E3, ℂ)) :
    Tendsto (fun n : ℕ ↦ ∫ ξ : E3, ‖hEps ((n : ℝ) + 1)⁻¹ j u ξ‖ ^ 2) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hbound : ∀ n : ℕ, ∫ ξ : E3, ‖hEps (ε n) j u ξ‖ ^ 2 ≤
      (π ^ 2 * ε n) * ∫ ξ : E3, ‖u ξ‖ ^ 2 := by
    intro n
    have hint1 : Integrable (fun ξ : E3 ↦ ‖hEps (ε n) j u ξ‖ ^ 2) volume :=
      ((hEps (ε n) j u).memLp 2 volume).norm.integrable_sq
    have hint2 : Integrable (fun ξ : E3 ↦ (π ^ 2 * ε n) * ‖u ξ‖ ^ 2) volume :=
      (u.memLp 2 volume).norm.integrable_sq.const_mul _
    rw [← integral_const_mul]
    refine integral_mono hint1 hint2 fun ξ ↦ ?_
    simp only [hEps, smul_apply, norm_neg, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_gFun (hε n) j), norm_mul, mul_pow]
    have h2pi : ‖(2 : ℂ)‖ ^ 2 * ‖(π : ℂ)‖ ^ 2 * ‖Complex.I‖ ^ 2 = 4 * π ^ 2 := by
      rw [Complex.norm_I, one_pow, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg pi_pos.le]
      ring
    have hg : ‖(gFun (ε n) j ξ : ℂ)‖ ^ 2 ≤ ε n / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc (gFun (ε n) j ξ) ^ 2 ≤ (Real.sqrt (ε n) / 2) ^ 2 := by
            have := abs_gFun_le (hε n) j ξ
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = ε n / 4 := by rw [div_pow, Real.sq_sqrt (hε n).le]; norm_num
    rw [h2pi]
    calc 4 * π ^ 2 * (‖(gFun (ε n) j ξ : ℂ)‖ ^ 2 * ‖u ξ‖ ^ 2)
        ≤ 4 * π ^ 2 * (ε n / 4 * ‖u ξ‖ ^ 2) := by gcongr
      _ = π ^ 2 * ε n * ‖u ξ‖ ^ 2 := by ring
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrhs : Tendsto (fun n : ℕ ↦ (π ^ 2 * ε n) * ∫ ξ : E3, ‖u ξ‖ ^ 2) atTop (𝓝 0) := by
    have h1 := (hε_lim.const_mul (π ^ 2)).mul_const (∫ ξ : E3, ‖u ξ‖ ^ 2)
    simpa using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun n ↦ integral_nonneg fun ξ ↦ sq_nonneg _) hbound

lemma tendsto_integral_norm_sq_laplacian_hEps (j : Fin 3) (u : 𝓢(E3, ℂ)) :
    Tendsto (fun n : ℕ ↦ ∫ ξ : E3, ‖Δ (hEps ((n : ℝ) + 1)⁻¹ j u) ξ‖ ^ 2) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  let C0 : ℝ := SchwartzMap.seminorm ℝ 0 0 u
  let C1 : Fin 3 → ℝ := fun a ↦ SchwartzMap.seminorm ℝ 0 0 (∂_{eVec a} u)
  let I2 : ℝ := ∫ η : E3, (1 + ‖η‖ ^ 2) ^ (-2 : ℝ)
  let I3 : ℝ := ∫ η : E3, (1 + ‖η‖ ^ 2) ^ (-3 : ℝ)
  let Iu : Fin 3 → ℝ := fun a ↦ ∫ ξ : E3, ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2
  have hbound : ∀ n : ℕ, ∫ ξ : E3, ‖Δ (hEps (ε n) j u) ξ‖ ^ 2 ≤
      12 * π ^ 2 * ∑ a : Fin 3, (2400 * C0 ^ 2 * (Real.sqrt (ε n) * I3) +
        432 * (C1 a) ^ 2 * ((Real.sqrt (ε n)) ^ 3 * I2) + 3 * ε n / 4 * Iu a) := by
    intro n
    have hintL : Integrable (fun ξ : E3 ↦ ‖Δ (hEps (ε n) j u) ξ‖ ^ 2) volume :=
      ((Δ (hEps (ε n) j u)).memLp 2 volume).norm.integrable_sq
    have h2pi : ‖(2 : ℂ)‖ ^ 2 * ‖(π : ℂ)‖ ^ 2 * ‖Complex.I‖ ^ 2 = 4 * π ^ 2 := by
      rw [Complex.norm_I, one_pow, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg pi_pos.le]
      ring
    have hterm : ∀ (a : Fin 3) (ξ : E3),
        ‖(g2 (ε n) j a ξ : ℂ) * u ξ + 2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ +
          (gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2 ≤
          2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
            432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) +
            3 * ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2 := by
      intro a ξ
      have htri : ‖(g2 (ε n) j a ξ : ℂ) * u ξ + 2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ +
          (gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖ ≤
          ‖(g2 (ε n) j a ξ : ℂ) * u ξ‖ + ‖2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ‖ +
          ‖(gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖ := by
        calc ‖(g2 (ε n) j a ξ : ℂ) * u ξ + 2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ +
              (gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖
            ≤ ‖(g2 (ε n) j a ξ : ℂ) * u ξ + 2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ‖ +
              ‖(gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖ := norm_add_le _ _
          _ ≤ (‖(g2 (ε n) j a ξ : ℂ) * u ξ‖ + ‖2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ‖) +
              ‖(gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖ := by
              gcongr
              exact norm_add_le _ _
      have hsq3 : ‖(g2 (ε n) j a ξ : ℂ) * u ξ + 2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ +
          (gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2 ≤
          3 * (‖(g2 (ε n) j a ξ : ℂ) * u ξ‖ ^ 2 + ‖2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ‖ ^ 2 +
            ‖(gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖(g2 (ε n) j a ξ : ℂ) * u ξ‖ - ‖2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ‖),
          sq_nonneg (‖(g2 (ε n) j a ξ : ℂ) * u ξ‖ - ‖(gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖),
          sq_nonneg (‖2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ‖ - ‖(gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖)]
      have hc0 : ‖u ξ‖ ≤ C0 := u.norm_le_seminorm ℝ ξ
      have hc1 : ‖∂_{eVec a} u ξ‖ ≤ C1 a := (∂_{eVec a} u).norm_le_seminorm ℝ ξ
      have hp1 : ‖(g2 (ε n) j a ξ : ℂ) * u ξ‖ ^ 2 ≤
          200 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hg2 := sq_g2_le (hε n) j a ξ
        have hc0sq : ‖u ξ‖ ^ 2 ≤ C0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc0 2
        calc (g2 (ε n) j a ξ) ^ 2 * ‖u ξ‖ ^ 2
            ≤ (200 * (ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) * C0 ^ 2 :=
              mul_le_mul hg2 hc0sq (sq_nonneg _) (by positivity)
          _ = 200 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) := by ring
      have hp2 : ‖2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ‖ ^ 2 ≤
          36 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) := by
        rw [norm_mul, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow]
        have hg1 : |g1 (ε n) j a ξ| ^ 2 ≤ (3 * ε n / (ε n + ‖ξ‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_g1_le (hε n) j a ξ) 2
        have hc1sq : ‖∂_{eVec a} u ξ‖ ^ 2 ≤ (C1 a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc1 2
        calc (2 ^ 2 * |g1 (ε n) j a ξ| ^ 2) * ‖∂_{eVec a} u ξ‖ ^ 2
            ≤ (2 ^ 2 * (3 * ε n / (ε n + ‖ξ‖ ^ 2)) ^ 2) * (C1 a) ^ 2 := by gcongr
          _ = 36 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) := by rw [div_pow]; ring
      have hp3 : ‖(gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2 ≤
          ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hg0 : (gFun (ε n) j ξ) ^ 2 ≤ ε n / 4 := by
          rw [← sq_abs]
          calc |gFun (ε n) j ξ| ^ 2 ≤ (Real.sqrt (ε n) / 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_gFun_le (hε n) j ξ) 2
            _ = ε n / 4 := by rw [div_pow, Real.sq_sqrt (hε n).le]; norm_num
        gcongr
      calc ‖(g2 (ε n) j a ξ : ℂ) * u ξ + 2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ +
            (gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2
          ≤ 3 * (200 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
              36 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) +
              ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2) :=
            hsq3.trans (by gcongr)
        _ = 600 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
              108 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) +
              3 * ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2 := by ring
        _ ≤ 2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
              432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) +
              3 * ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2 := by
            have hC0pos : 0 ≤ C0 ^ 2 := sq_nonneg _
            have hC1pos : 0 ≤ (C1 a) ^ 2 := sq_nonneg _
            have hd2 : 0 ≤ (ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2 := by positivity
            have hd3 : 0 ≤ (ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3 := by positivity
            nlinarith
    have hint_d2 : Integrable (fun ξ : E3 ↦ (ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) volume := by
      have hm : 0 < min 1 (ε n) := lt_min zero_lt_one (hε n)
      refine (integrable_inv_one_add_sq_pow_two.const_mul (((ε n) / min 1 (ε n)) ^ 2)).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ ↦ ?_)
      have hpos1 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
      have hpos2 : 0 < ε n + ‖ξ‖ ^ 2 := by positivity
      have hle : min 1 (ε n) * (1 + ‖ξ‖ ^ 2) ≤ ε n + ‖ξ‖ ^ 2 := by
        calc min 1 (ε n) * (1 + ‖ξ‖ ^ 2)
            = min 1 (ε n) * 1 + min 1 (ε n) * ‖ξ‖ ^ 2 := by ring
          _ ≤ ε n * 1 + 1 * ‖ξ‖ ^ 2 := by
                gcongr
                · exact min_le_right _ _
                · exact min_le_left _ _
          _ = ε n + ‖ξ‖ ^ 2 := by ring
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hpos1.le,
        show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast, ← div_eq_mul_inv, div_pow,
        div_div, div_le_div_iff₀ (pow_pos hpos2 2) (mul_pos (pow_pos hm 2) (pow_pos hpos1 2))]
      have hle2 : (min 1 (ε n) * (1 + ‖ξ‖ ^ 2)) ^ 2 ≤ (ε n + ‖ξ‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      calc (ε n) ^ 2 * ((min 1 (ε n)) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 2)
          = (ε n) ^ 2 * (min 1 (ε n) * (1 + ‖ξ‖ ^ 2)) ^ 2 := by ring
        _ ≤ (ε n) ^ 2 * (ε n + ‖ξ‖ ^ 2) ^ 2 := by gcongr
    have hint_d3 : Integrable (fun ξ : E3 ↦ (ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) volume := by
      have hm : 0 < min 1 (ε n) := lt_min zero_lt_one (hε n)
      refine (integrable_inv_one_add_sq_pow_three.const_mul
        ((ε n) ^ 2 / (min 1 (ε n)) ^ 3)).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ ↦ ?_)
      have hpos1 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
      have hpos2 : 0 < ε n + ‖ξ‖ ^ 2 := by positivity
      have hle : min 1 (ε n) * (1 + ‖ξ‖ ^ 2) ≤ ε n + ‖ξ‖ ^ 2 := by
        calc min 1 (ε n) * (1 + ‖ξ‖ ^ 2)
            = min 1 (ε n) * 1 + min 1 (ε n) * ‖ξ‖ ^ 2 := by ring
          _ ≤ ε n * 1 + 1 * ‖ξ‖ ^ 2 := by
                gcongr
                · exact min_le_right _ _
                · exact min_le_left _ _
          _ = ε n + ‖ξ‖ ^ 2 := by ring
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hpos1.le,
        show (3 : ℝ) = (3 : ℕ) by rfl, Real.rpow_natCast, ← div_eq_mul_inv,
        div_div, div_le_div_iff₀ (pow_pos hpos2 3) (mul_pos (pow_pos hm 3) (pow_pos hpos1 3))]
      have hle3 : (min 1 (ε n) * (1 + ‖ξ‖ ^ 2)) ^ 3 ≤ (ε n + ‖ξ‖ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hle 3
      calc (ε n) ^ 2 * ((min 1 (ε n)) ^ 3 * (1 + ‖ξ‖ ^ 2) ^ 3)
          = (ε n) ^ 2 * (min 1 (ε n) * (1 + ‖ξ‖ ^ 2)) ^ 3 := by ring
        _ ≤ (ε n) ^ 2 * (ε n + ‖ξ‖ ^ 2) ^ 3 := by gcongr
    have hint_u : ∀ a : Fin 3, Integrable (fun ξ : E3 ↦ ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2) volume :=
      fun a ↦ ((∂_{eVec a} (∂_{eVec a} u)).memLp 2 volume).norm.integrable_sq
    have hint_term : ∀ a : Fin 3, Integrable (fun ξ : E3 ↦
        2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
          432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) +
          3 * ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2) volume := fun a ↦
      ((hint_d3.const_mul _).add (hint_d2.const_mul _)).add ((hint_u a).const_mul _)
    have hsum_int : Integrable (fun ξ : E3 ↦ 12 * π ^ 2 * ∑ a : Fin 3,
        (2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
          432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) +
          3 * ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2)) volume :=
      (integrable_finsetSum _ fun a _ ↦ hint_term a).const_mul _
    have hpt : ∀ ξ : E3, ‖Δ (hEps (ε n) j u) ξ‖ ^ 2 ≤
        12 * π ^ 2 * ∑ a : Fin 3,
          (2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
            432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) +
            3 * ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2) := by
      intro ξ
      have hlap_eq : Δ (hEps (ε n) j u) ξ = -(2 * π * Complex.I : ℂ) *
          ∑ a : Fin 3, ((g2 (ε n) j a ξ : ℂ) * u ξ + 2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ +
            (gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ) := by
        have h1 : hEps (ε n) j u = -(2 * π * Complex.I : ℂ) •
            SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (gFun (ε n) j ξ : ℂ)) u := rfl
        rw [h1, ← SchwartzMap.laplacianCLM_eq ℂ, map_smul, SchwartzMap.laplacianCLM_eq ℂ,
          smul_apply, smul_eq_mul, laplacian_gFun_smul (hε n) j u ξ]
      rw [hlap_eq, norm_mul, norm_neg, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, h2pi]
      have hsum_norm : ‖∑ a : Fin 3, ((g2 (ε n) j a ξ : ℂ) * u ξ +
          2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ +
          (gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ)‖ ^ 2 ≤
          3 * ∑ a : Fin 3, ‖(g2 (ε n) j a ξ : ℂ) * u ξ +
            2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ +
            (gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2 := by
        have htri : ‖∑ a : Fin 3, ((g2 (ε n) j a ξ : ℂ) * u ξ +
            2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ +
            (gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ)‖ ≤
            ∑ a : Fin 3, ‖(g2 (ε n) j a ξ : ℂ) * u ξ +
              2 * (g1 (ε n) j a ξ : ℂ) * ∂_{eVec a} u ξ +
              (gFun (ε n) j ξ : ℂ) * ∂_{eVec a} (∂_{eVec a} u) ξ‖ :=
          norm_sum_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        refine hsq.trans ?_
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (‖(g2 (ε n) j 0 ξ : ℂ) * u ξ + 2 * (g1 (ε n) j 0 ξ : ℂ) * ∂_{eVec 0} u ξ +
            (gFun (ε n) j ξ : ℂ) * ∂_{eVec 0} (∂_{eVec 0} u) ξ‖ -
            ‖(g2 (ε n) j 1 ξ : ℂ) * u ξ + 2 * (g1 (ε n) j 1 ξ : ℂ) * ∂_{eVec 1} u ξ +
            (gFun (ε n) j ξ : ℂ) * ∂_{eVec 1} (∂_{eVec 1} u) ξ‖),
          sq_nonneg (‖(g2 (ε n) j 0 ξ : ℂ) * u ξ + 2 * (g1 (ε n) j 0 ξ : ℂ) * ∂_{eVec 0} u ξ +
            (gFun (ε n) j ξ : ℂ) * ∂_{eVec 0} (∂_{eVec 0} u) ξ‖ -
            ‖(g2 (ε n) j 2 ξ : ℂ) * u ξ + 2 * (g1 (ε n) j 2 ξ : ℂ) * ∂_{eVec 2} u ξ +
            (gFun (ε n) j ξ : ℂ) * ∂_{eVec 2} (∂_{eVec 2} u) ξ‖),
          sq_nonneg (‖(g2 (ε n) j 1 ξ : ℂ) * u ξ + 2 * (g1 (ε n) j 1 ξ : ℂ) * ∂_{eVec 1} u ξ +
            (gFun (ε n) j ξ : ℂ) * ∂_{eVec 1} (∂_{eVec 1} u) ξ‖ -
            ‖(g2 (ε n) j 2 ξ : ℂ) * u ξ + 2 * (g1 (ε n) j 2 ξ : ℂ) * ∂_{eVec 2} u ξ +
            (gFun (ε n) j ξ : ℂ) * ∂_{eVec 2} (∂_{eVec 2} u) ξ‖)]
      calc 4 * π ^ 2 * ‖∑ a : Fin 3, _‖ ^ 2
          ≤ 4 * π ^ 2 * (3 * ∑ a : Fin 3, _) := by gcongr
        _ = 12 * π ^ 2 * ∑ a : Fin 3, _ := by ring
        _ ≤ 12 * π ^ 2 * ∑ a : Fin 3,
              (2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
                432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) +
                3 * ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2) := by
              gcongr with a
              exact hterm a ξ
    refine (integral_mono hintL hsum_int hpt).trans_eq ?_
    rw [integral_const_mul]
    have hsum_eq : (∫ ξ : E3, ∑ a : Fin 3,
        (2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
          432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) +
          3 * ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2)) =
        ∑ a : Fin 3, ∫ ξ : E3,
          (2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
            432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) +
            3 * ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2) :=
      integral_finsetSum _ fun a _ ↦ hint_term a
    rw [hsum_eq]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h12 : (∫ ξ : E3,
        (2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
          432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2) +
          3 * ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2)) =
        (∫ ξ : E3, (2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
          432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2))) +
        (∫ ξ : E3, 3 * ε n / 4 * ‖∂_{eVec a} (∂_{eVec a} u) ξ‖ ^ 2) :=
      integral_add ((hint_d3.const_mul _).add (hint_d2.const_mul _)) ((hint_u a).const_mul _)
    have h1 : (∫ ξ : E3, (2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3) +
          432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2))) =
        (∫ ξ : E3, 2400 * C0 ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 3)) +
        (∫ ξ : E3, 432 * (C1 a) ^ 2 * ((ε n) ^ 2 / (ε n + ‖ξ‖ ^ 2) ^ 2)) :=
      integral_add (hint_d3.const_mul _) (hint_d2.const_mul _)
    rw [h12, h1, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_eps_sq_div_cube (hε n), integral_eps_sq_div_sq (hε n)]
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hε_lim
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  have hrhs : Tendsto (fun n : ℕ ↦ 12 * π ^ 2 * ∑ a : Fin 3,
      (2400 * C0 ^ 2 * (Real.sqrt (ε n) * I3) +
        432 * (C1 a) ^ 2 * ((Real.sqrt (ε n)) ^ 3 * I2) + 3 * ε n / 4 * Iu a))
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦ ∑ a : Fin 3,
        (2400 * C0 ^ 2 * (Real.sqrt (ε n) * I3) +
          432 * (C1 a) ^ 2 * ((Real.sqrt (ε n)) ^ 3 * I2) + 3 * ε n / 4 * Iu a))
        atTop (𝓝 (∑ _ : Fin 3, 0)) := by
      refine tendsto_finsetSum _ fun a _ ↦ ?_
      have h1 : Tendsto (fun n : ℕ ↦ 2400 * C0 ^ 2 * (Real.sqrt (ε n) * I3)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul (hsqrt_lim.mul_const I3))
      have h2 : Tendsto (fun n : ℕ ↦ 432 * (C1 a) ^ 2 * ((Real.sqrt (ε n)) ^ 3 * I2))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul (((hsqrt_lim.pow 3).mul_const I2)))
      have h3 : Tendsto (fun n : ℕ ↦ 3 * ε n / 4 * Iu a) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds.mul hε_lim).div_const 4).mul_const (Iu a))
      simpa using (h1.add h2).add h3
    simpa using tendsto_const_nhds.mul hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun n ↦ integral_nonneg fun ξ ↦ sq_nonneg _) hbound

lemma tendsto_integral_norm_fEps (j : Fin 3) (φ : 𝓢(E3, ℂ)) :
    Tendsto (fun n : ℕ ↦ ∫ x : E3, ‖∂_{eVec j} (φEps ((n : ℝ) + 1)⁻¹ φ) x‖) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  set Cw : ℝ := (∫ x : E3, ((1 + ‖x‖ ^ 2)⁻¹) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hbound : ∀ n : ℕ, ∫ x : E3, ‖∂_{eVec j} (φEps (ε n) φ) x‖ ≤
      Cw * (2 * ((∫ ξ : E3, ‖hEps (ε n) j (𝓕⁻ φ) ξ‖ ^ 2) +
        ((2 * π) ^ 4)⁻¹ * (∫ ξ : E3, ‖Δ (hEps (ε n) j (𝓕⁻ φ)) ξ‖ ^ 2))) ^ (1 / 2 : ℝ) := by
    intro n
    have hcs := integral_norm_schwartz_le (∂_{eVec j} (φEps (ε n) φ))
    have hf_pl : ∫ x : E3, ‖∂_{eVec j} (φEps (ε n) φ) x‖ ^ 2 =
        ∫ ξ : E3, ‖hEps (ε n) j (𝓕⁻ φ) ξ‖ ^ 2 := by
      rw [fEps_eq_fourier_hEps (hε n) j φ, SchwartzMap.integral_norm_sq_fourier]
    have hlap_pl := integral_norm_sq_mul_fEps (hε n) j φ
    rw [hf_pl, hlap_pl] at hcs
    exact hcs
  have hlim1 := tendsto_integral_norm_sq_hEps j (𝓕⁻ φ)
  have hlim2 := (tendsto_integral_norm_sq_laplacian_hEps j (𝓕⁻ φ)).const_mul ((2 * π) ^ 4)⁻¹
  have hrhs : Tendsto (fun n : ℕ ↦ Cw * (2 * ((∫ ξ : E3, ‖hEps (ε n) j (𝓕⁻ φ) ξ‖ ^ 2) +
      ((2 * π) ^ 4)⁻¹ * (∫ ξ : E3, ‖Δ (hEps (ε n) j (𝓕⁻ φ)) ξ‖ ^ 2))) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦ 2 * ((∫ ξ : E3, ‖hEps (ε n) j (𝓕⁻ φ) ξ‖ ^ 2) +
        ((2 * π) ^ 4)⁻¹ * (∫ ξ : E3, ‖Δ (hEps (ε n) j (𝓕⁻ φ)) ξ‖ ^ 2))) atTop (𝓝 0) := by
      have h := (hlim1.add hlim2).const_mul 2
      simpa using h
    have hr := (hsum.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).const_mul Cw
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun n ↦ integral_nonneg fun x ↦ norm_nonneg _) hbound

lemma diff_apply_eq_zero {v ω : E3 → E3} (hv : MemLp v ⊤ volume)
    (hdiv : ∀ φ : 𝓢(E3, ℝ), ∫ x, ∑ j : Fin 3, v x j * ∂_{eVec j} φ x = 0)
    (hω : MemLp ω 2 volume)
    (hcurl : ∀ Φ : Fin 3 → 𝓢(E3, ℝ),
      ∫ x, (v x 0 * (∂_{eVec 1} (Φ 2) x - ∂_{eVec 2} (Φ 1) x) +
        v x 1 * (∂_{eVec 2} (Φ 0) x - ∂_{eVec 0} (Φ 2) x) +
        v x 2 * (∂_{eVec 0} (Φ 1) x - ∂_{eVec 1} (Φ 0) x)) =
      ∫ x, ∑ j : Fin 3, ω x j * Φ j x)
    (j k : Fin 3) (φ : 𝓢(E3, ℂ)) :
    (∂_{eVec j} (Vdist hv k) - MeasureTheory.Lp.toTemperedDistribution (Glp hω j k)) φ = 0 := by
  set T : 𝓢'(E3, ℂ) := ∂_{eVec j} (Vdist hv k) - MeasureTheory.Lp.toTemperedDistribution (Glp hω j k)
  have hT : Msq (𝓕 T) = 0 := Msq_fourier_diff_eq_zero hv hdiv hω hcurl j k
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hvk : MemLp (fun x : E3 ↦ (v x k : ℂ)) ⊤ volume := memLp_comp_complex_top hv k
  have hMne : eLpNormEssSup (fun x : E3 ↦ (v x k : ℂ)) volume ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]
    exact hvk.eLpNorm_lt_top.ne
  let Mv : ℝ := (eLpNormEssSup (fun x : E3 ↦ (v x k : ℂ)) volume).toReal
  have hae_v : ∀ᵐ x : E3 ∂volume, ‖(v x k : ℂ)‖ ≤ Mv := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun x : E3 ↦ (v x k : ℂ)) (μ := volume)] with x hx
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hMne hx
  have hMv : 0 ≤ Mv := ENNReal.toReal_nonneg
  have hT_formula : ∀ ψ : 𝓢(E3, ℂ),
      T ψ = (- ∫ x : E3, ∂_{eVec j} ψ x * (v x k : ℂ)) - ∫ x : E3, ψ x * Glp hω j k x := by
    intro ψ
    change (∂_{eVec j} (Vdist hv k)) ψ - (MeasureTheory.Lp.toTemperedDistribution (Glp hω j k)) ψ = _
    rw [TemperedDistribution.lineDerivOp_apply_apply, Vdist_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    have hneg : (∫ x : E3, (-∂_{eVec j} ψ) x * (v x k : ℂ)) =
        - ∫ x : E3, ∂_{eVec j} ψ x * (v x k : ℂ) := by
      rw [← integral_neg]
      congr 1; ext x
      simp [neg_apply]
    rw [hneg]
    simp [smul_eq_mul]
  have hbound : ∀ n : ℕ, ‖T (φEps (ε n) φ)‖ ≤
      (Mv * ∫ x : E3, ‖∂_{eVec j} (φEps (ε n) φ) x‖) +
        ‖∫ x : E3, φEps (ε n) φ x * Glp hω j k x‖ := by
    intro n
    rw [hT_formula (φEps (ε n) φ)]
    have hint1 : Integrable (fun x : E3 ↦ ∂_{eVec j} (φEps (ε n) φ) x * (v x k : ℂ)) volume :=
      integrable_schwartz_mul_top hv k (∂_{eVec j} (φEps (ε n) φ))
    have hint2 : Integrable (fun x : E3 ↦ Mv * ‖∂_{eVec j} (φEps (ε n) φ) x‖) volume :=
      (∂_{eVec j} (φEps (ε n) φ)).integrable.norm.const_mul Mv
    have hle : ∀ᵐ x : E3 ∂volume,
        ‖∂_{eVec j} (φEps (ε n) φ) x * (v x k : ℂ)‖ ≤ Mv * ‖∂_{eVec j} (φEps (ε n) φ) x‖ := by
      filter_upwards [hae_v] with x hx
      rw [norm_mul, mul_comm Mv]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    have h1 : ‖-∫ x : E3, ∂_{eVec j} (φEps (ε n) φ) x * (v x k : ℂ)‖ ≤
        Mv * ∫ x : E3, ‖∂_{eVec j} (φEps (ε n) φ) x‖ := by
      rw [norm_neg]
      calc ‖∫ x : E3, ∂_{eVec j} (φEps (ε n) φ) x * (v x k : ℂ)‖
          ≤ ∫ x : E3, ‖∂_{eVec j} (φEps (ε n) φ) x * (v x k : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : E3, Mv * ‖∂_{eVec j} (φEps (ε n) φ) x‖ :=
            integral_mono_ae hint1.norm hint2 hle
        _ = Mv * ∫ x : E3, ‖∂_{eVec j} (φEps (ε n) φ) x‖ := integral_const_mul _ _
    exact (norm_sub_le _ _).trans (add_le_add_left h1 _)
  have hlim_v : Tendsto (fun n : ℕ ↦ Mv * ∫ x : E3, ‖∂_{eVec j} (φEps (ε n) φ) x‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_integral_norm_fEps j φ)
  have hlim_G : Tendsto (fun n : ℕ ↦ ‖∫ x : E3, φEps (ε n) φ x * Glp hω j k x‖) atTop (𝓝 0) :=
    tendsto_integral_φEps_mul_G (Glp hω j k) φ
  have hlim_T : Tendsto (fun n : ℕ ↦ ‖T (φEps (ε n) φ)‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦ Mv * (∫ x : E3, ‖∂_{eVec j} (φEps (ε n) φ) x‖) +
        ‖∫ x : E3, φEps (ε n) φ x * Glp hω j k x‖) atTop (𝓝 0) := by
      simpa using hlim_v.add hlim_G
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n ↦ norm_nonneg _) hbound
  have hconst : (fun n : ℕ ↦ ‖T (φEps (ε n) φ)‖) = fun _ : ℕ ↦ ‖T φ‖ := by
    ext n
    rw [T_eq_T_φEps hT (hε n) φ]
  rw [hconst] at hlim_T
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim_T)

end

end OMA.S_mo_487762.Proof

section Solution

open MeasureTheory Filter
open scoped LineDeriv SchwartzMap

theorem OMA.solution : type_of% @OMA.S_mo_487762.main := by
  intro v hv _hvan hdiv ⟨ω, hω, hcurl⟩ j k
  refine ⟨fun x ↦ (OMA.S_mo_487762.Proof.Glp hω j k x).re,
    Complex.reCLM.comp_memLp (OMA.S_mo_487762.Proof.Glp hω j k), fun φ ↦ ?_⟩
  let φC : 𝓢(OMA.S_mo_487762.Proof.E3, ℂ) := φ.postcompCLM Complex.ofRealCLM
  have hzero := OMA.S_mo_487762.Proof.diff_apply_eq_zero hv hdiv hω hcurl j k φC
  have hT : (∂_{OMA.S_mo_487762.Proof.eVec j} (OMA.S_mo_487762.Proof.Vdist hv k) -
      MeasureTheory.Lp.toTemperedDistribution (OMA.S_mo_487762.Proof.Glp hω j k)) φC =
      (- ∫ x, ∂_{OMA.S_mo_487762.Proof.eVec j} φC x * (v x k : ℂ)) -
        ∫ x, φC x * OMA.S_mo_487762.Proof.Glp hω j k x := by
    change (∂_{OMA.S_mo_487762.Proof.eVec j} (OMA.S_mo_487762.Proof.Vdist hv k)) φC -
      (MeasureTheory.Lp.toTemperedDistribution (OMA.S_mo_487762.Proof.Glp hω j k)) φC = _
    rw [TemperedDistribution.lineDerivOp_apply_apply, OMA.S_mo_487762.Proof.Vdist_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    have hneg : (∫ x, (-∂_{OMA.S_mo_487762.Proof.eVec j} φC) x * (v x k : ℂ)) =
        - ∫ x, ∂_{OMA.S_mo_487762.Proof.eVec j} φC x * (v x k : ℂ) := by
      rw [← integral_neg]
      congr 1; ext x
      simp [neg_apply]
    rw [hneg]
    simp [smul_eq_mul]
  rw [hT, sub_eq_zero] at hzero
  have heq : ∫ x, φC x * OMA.S_mo_487762.Proof.Glp hω j k x =
      - ∫ x, ∂_{OMA.S_mo_487762.Proof.eVec j} φC x * (v x k : ℂ) := hzero.symm
  have hre := congrArg Complex.re heq
  have hintL : Integrable (fun x ↦ φC x * OMA.S_mo_487762.Proof.Glp hω j k x) volume := by
    have h1 := φC.memLp 2 volume
    have h2 := Lp.memLp (OMA.S_mo_487762.Proof.Glp hω j k)
    simpa [Pi.mul_def, mul_comm] using h2.integrable_mul h1
  have hintR : Integrable (fun x ↦ ∂_{OMA.S_mo_487762.Proof.eVec j} φC x * (v x k : ℂ)) volume :=
    OMA.S_mo_487762.Proof.integrable_schwartz_mul_top hv k (∂_{OMA.S_mo_487762.Proof.eVec j} φC)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintL] at hre
  rw [Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintR] at hre
  have hL : (fun x ↦ Complex.reCLM (φC x * OMA.S_mo_487762.Proof.Glp hω j k x)) =
      fun x ↦ (OMA.S_mo_487762.Proof.Glp hω j k x).re * φ x := by
    ext x
    simp [φC, mul_comm]
  have hR : (fun x ↦ Complex.reCLM (∂_{OMA.S_mo_487762.Proof.eVec j} φC x * (v x k : ℂ))) =
      fun x ↦ v x k * ∂_{EuclideanSpace.single j (1 : ℝ)} φ x := by
    ext x
    have hd : ∂_{OMA.S_mo_487762.Proof.eVec j} φC x =
        ((∂_{OMA.S_mo_487762.Proof.eVec j} φ x : ℝ) : ℂ) :=
      OMA.S_mo_487762.Proof.lineDerivOp_postcompCLM Complex.ofRealCLM φ _ x
    rw [hd]
    simp [OMA.S_mo_487762.Proof.eVec, mul_comm]
  rw [hL, hR] at hre
  exact hre

end Solution
