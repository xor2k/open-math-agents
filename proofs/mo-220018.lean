import OMAStatements.S_mo_220018
import Mathlib

namespace OMA.Help_mo_220018
open OMA.S_mo_220018 Matrix
open scoped BigOperators

theorem counter : ¬ SpectralDetermination := by
  intro h
  let e : Fin 1 × Fin 2 ≃ Fin 2 := (Equiv.uniqueProd (Fin 2) (Fin 1))
  let R : Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
    Matrix.reindexAlgEquiv ℝ ℝ e.symm
  have hD : blockD (1:ℝ) (fun _ => ![2, 0]) = R !![1, 0; 0, 1/2] := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
      simp [blockD, blockNorm, R, e, Matrix.coe_reindexAlgEquiv, Fin.sum_univ_two] <;> norm_num
  have psd2 : ∀ (a b d : ℝ), 0 ≤ a → 0 ≤ d → b^2 ≤ a*d → (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    intro a b d ha hd hb
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · intro x
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rcases ha.eq_or_lt with h0 | h0
      · subst h0
        have : b = 0 := by nlinarith [sq_nonneg b]
        subst this
        nlinarith [mul_nonneg hd (sq_nonneg (x 1))]
      · have key : 0 ≤ a * (x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + d * x 1)) := by
          nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_nonneg (sub_nonneg.2 hb) (sq_nonneg (x 1))]
        exact nonneg_of_mul_nonneg_right key h0
  have hR : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosSemidef → (R M).PosSemidef := by
    intro M hM
    have : R M = M.submatrix e e := by
      simp [R, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
    rw [this]; exact hM.submatrix e
  have hc : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (R M).charpoly = M.charpoly := by
    intro M
    simp only [R, Matrix.coe_reindexAlgEquiv]
    exact Matrix.charpoly_reindex _ _
  have hG1 : (R !![1, 0; 0, 0]).PosSemidef := hR _ (psd2 1 0 0 (by norm_num) (by norm_num) (by norm_num))
  have hG2 : (1 - R !![1, 0; 0, 0]).PosSemidef := by
    rw [← map_one R, ← map_sub]
    apply hR
    have : (1 - !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this]; exact psd2 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have hH1 : (R !![1/2, 1/2; 1/2, 1/2]).PosSemidef :=
    hR _ (psd2 _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have hH2 : (1 - R !![1/2, 1/2; 1/2, 1/2]).PosSemidef := by
    rw [← map_one R, ← map_sub]
    apply hR
    have : (1 - !![1/2, 1/2; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℝ) = !![1/2, -1/2; -1/2, 1/2] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [this]; exact psd2 _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have hGH : (R !![1, 0; 0, 0]).charpoly = (R !![1/2, 1/2; 1/2, 1/2]).charpoly := by
    rw [hc, hc, Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
    simp [Matrix.trace, Matrix.det_fin_two]
    rw [← Polynomial.C_add]; norm_num
  have key := h 1 2 one_pos two_pos 1 one_pos (fun _ => ![2, 0]) (by
      intro j; simp [blockNorm, Fin.sum_univ_two])
    (R !![1, 0; 0, 0]) (R !![1/2, 1/2; 1/2, 1/2]) hG1 hG2 hH1 hH2 hGH
  have hP : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, productAB 1 (fun _ => ![2, 0]) (R M) =
      R (M * !![1, 0; 0, 1/2] + (1 - M) * (1 - !![1, 0; 0, 1/2])) := by
    intro M
    simp [productAB, hD]
  rw [hP, hP, hc, hc, Matrix.charpoly_fin_two, Matrix.charpoly_fin_two] at key
  have := congrArg (Polynomial.eval 1) key
  simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

lemma blk_alg {c : ℕ} (t N : ℝ) (v u : Fin c → ℝ) :
    ∑ a, u a * ∑ b, ((if a = b then (1:ℝ) else 0) - t * ((if a = b then (1:ℝ) else 0) - v a * v b / N^2)) * u b
      = (∑ a, (u a)^2) - t * ((∑ a, (u a)^2) - (∑ a, v a * u a)^2 / N^2) := by
  have inner : ∀ a, ∑ b, ((if a = b then (1:ℝ) else 0) - t * ((if a = b then (1:ℝ) else 0) - v a * v b / N^2)) * u b
      = (1 - t) * u a + (t * v a / N^2) * (∑ b, v b * u b) := by
    intro a
    have : ∀ b, ((if a = b then (1:ℝ) else 0) - t * ((if a = b then (1:ℝ) else 0) - v a * v b / N^2)) * u b
        = (1 - t) * (if a = b then u b else 0) + (t * v a / N^2) * (v b * u b) := by
      intro b; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp
  simp_rw [inner]
  have : ∀ a, u a * ((1 - t) * u a + (t * v a / N^2) * (∑ b, v b * u b))
      = (1 - t) * (u a)^2 + (t / N^2 * (∑ b, v b * u b)) * (v a * u a) := by
    intro a; ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma quadD {d c : ℕ} (κ : ℝ) (x : Fin d → Fin c → ℝ) (w : Fin d × Fin c → ℝ) :
    w ⬝ᵥ (blockD κ x *ᵥ w) = ∑ j, if κ < blockNorm x j then
      ((∑ a, (w (j, a))^2) - κ / blockNorm x j * ((∑ a, (w (j, a))^2) -
        (∑ a, x j a * w (j, a))^2 / (blockNorm x j)^2)) else 0 := by
  simp only [dotProduct, Matrix.mulVec, blockD, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : κ < blockNorm x j
  · simp only [hj, if_true, ite_and]
    refine Eq.trans (Finset.sum_congr rfl fun x1 _ => ?_)
      (blk_alg (κ / blockNorm x j) (blockNorm x j) (x j) (fun a => w (j, a)))
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp [hj]

section bound
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma norm_aff (M : Matrix n n ℂ) (hM : IsSelfAdjoint M) (R : ℝ) (hR0 : 0 ≤ R)
    (h : ∀ l ∈ spectrum ℂ M, ‖2 * l - 1‖ ≤ R) : ‖(2 : ℂ) • M - 1‖ ≤ R := by
  have hA : IsSelfAdjoint ((2 : ℂ) • M - 1) := by
    have h2 : IsSelfAdjoint ((2 : ℝ) • M) := IsSelfAdjoint.smul (show star (2:ℝ) = 2 from star_trivial _) hM
    have h3 : (2 : ℝ) • M = (2 : ℂ) • M := by
      rw [← Complex.coe_smul]; norm_num
    rw [h3] at h2
    exact h2.sub (IsSelfAdjoint.one _)
  have h1 := hA.spectralRadius_eq_nnnorm
  have h2 : spectralRadius ℂ ((2 : ℂ) • M - 1) ≤ ENNReal.ofReal R := by
    refine iSup₂_le fun μ hμ => ?_
    have : (μ + 1) / 2 ∈ spectrum ℂ M := by
      rw [spectrum.mem_iff] at hμ ⊢
      intro hu
      apply hμ
      have : algebraMap ℂ (Matrix n n ℂ) μ - ((2 : ℂ) • M - 1) =
          (2 : ℂ) • (algebraMap ℂ (Matrix n n ℂ) ((μ + 1) / 2) - M) := by
        ext i j
        by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, hij] <;> ring
      rw [this]
      rw [Algebra.smul_def]
      exact IsUnit.mul (IsUnit.map (algebraMap ℂ (Matrix n n ℂ)) (isUnit_iff_ne_zero.mpr two_ne_zero)) hu
    have := h _ this
    have e : 2 * ((μ + 1) / 2) - 1 = μ := by ring
    rw [e] at this
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal this
  rw [h1, ← ENNReal.ofReal_coe_nnreal] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hR0).1 h2

open scoped ComplexOrder in
lemma prod_bound [Nonempty n] (Gc Dc : Matrix n n ℂ) (hG : 0 ≤ Gc) (hD : 0 ≤ Dc) (hD' : 0 ≤ 1 - Dc)
    (R : ℝ) (hR0 : 0 ≤ R) (h : ∀ l ∈ spectrum ℂ Gc, ‖2 * l - 1‖ ≤ R) :
    ∀ z ∈ spectrum ℂ (Gc * Dc + (1 - Gc) * (1 - Dc)), ‖2 * z - 1‖ ≤ R := by
  intro z hz
  have hGs : IsSelfAdjoint Gc := IsSelfAdjoint.of_nonneg hG
  have hDs : IsSelfAdjoint Dc := IsSelfAdjoint.of_nonneg hD
  have hA := norm_aff Gc hGs R hR0 h
  have hB := norm_aff Dc hDs 1 zero_le_one (fun l hl => by
    have hl0 : 0 ≤ l := spectrum_nonneg_of_nonneg hD hl
    have hl1 : 0 ≤ 1 - l := by
      apply spectrum_nonneg_of_nonneg hD'
      rw [spectrum.mem_iff] at hl ⊢
      intro hu
      apply hl
      have : algebraMap ℂ (Matrix n n ℂ) (1 - l) - (1 - Dc) = -(algebraMap ℂ (Matrix n n ℂ) l - Dc) := by
        simp [map_sub]
      rw [this] at hu
      simpa using hu.neg
    have hre : l = (l.re : ℂ) := hDs.mem_spectrum_eq_re hl
    rw [hre] at hl0 hl1 ⊢
    rw [Complex.zero_le_real] at hl0
    have : (0:ℂ) ≤ 1 - (l.re : ℂ) := hl1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.zero_le_real] at this
    have e : 2 * (l.re : ℂ) - 1 = ((2 * l.re - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith)
  have hmem : 2 * z - 1 ∈ spectrum ℂ ((2 : ℂ) • (Gc * Dc + (1 - Gc) * (1 - Dc)) - 1) := by
    rw [spectrum.mem_iff] at hz ⊢
    intro hu
    apply hz
    have : algebraMap ℂ (Matrix n n ℂ) (2 * z - 1) - ((2 : ℂ) • (Gc * Dc + (1 - Gc) * (1 - Dc)) - 1) =
        algebraMap ℂ (Matrix n n ℂ) 2 * (algebraMap ℂ (Matrix n n ℂ) z - (Gc * Dc + (1 - Gc) * (1 - Dc))) := by
      rw [Algebra.smul_def, map_sub, map_mul, map_one]
      noncomm_ring
    rw [this] at hu
    exact (IsUnit.map (algebraMap ℂ (Matrix n n ℂ)) (isUnit_iff_ne_zero.mpr two_ne_zero)).mul_left_iff.mp hu
  have e : (2 : ℂ) • (Gc * Dc + (1 - Gc) * (1 - Dc)) - 1 = ((2 : ℂ) • Gc - 1) * ((2 : ℂ) • Dc - 1) := by
    simp only [two_smul]
    noncomm_ring
  calc ‖2 * z - 1‖ ≤ ‖(2 : ℂ) • (Gc * Dc + (1 - Gc) * (1 - Dc)) - 1‖ :=
        spectrum.norm_le_norm_of_mem hmem
    _ = ‖((2 : ℂ) • Gc - 1) * ((2 : ℂ) • Dc - 1)‖ := by rw [e]
    _ ≤ ‖(2 : ℂ) • Gc - 1‖ * ‖(2 : ℂ) • Dc - 1‖ := norm_mul_le _ _
    _ ≤ R * 1 := mul_le_mul hA hB (norm_nonneg _) hR0
    _ = R := mul_one R
end bound

lemma blockD_herm {d c : ℕ} (κ : ℝ) (x : Fin d → Fin c → ℝ) : (blockD κ x).IsHermitian := by
  ext ⟨i1, a⟩ ⟨j1, b⟩
  by_cases h : i1 = j1
  · subst h
    simp [blockD, Matrix.conjTranspose_apply, eq_comm, mul_comm]
  · simp [blockD, Matrix.conjTranspose_apply, h, Ne.symm h]

lemma blockD_psd {d c : ℕ} (κ : ℝ) (hκ : 0 < κ) (x : Fin d → Fin c → ℝ) :
    (blockD κ x).PosSemidef ∧ (1 - blockD κ x).PosSemidef := by
  have hN : ∀ j, 0 ≤ blockNorm x j := fun j => Real.sqrt_nonneg _
  have hN2 : ∀ j, (blockNorm x j)^2 = ∑ a, (x j a)^2 := fun j =>
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have hww : ∀ w : Fin d × Fin c → ℝ, w ⬝ᵥ w = ∑ j, ∑ a, (w (j, a))^2 := by
    intro w; simp [dotProduct, Fintype.sum_prod_type, sq]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨blockD_herm κ x, fun w => ?_⟩
    simp only [star_trivial]
    rw [quadD]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs with hj
    · have hNp : 0 < blockNorm x j := hκ.trans hj
      have ht : κ / blockNorm x j ≤ 1 := (div_le_one hNp).2 hj.le
      have ht0 : 0 ≤ κ / blockNorm x j := by positivity
      have hq : 0 ≤ ∑ a, (w (j, a))^2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      have hs : 0 ≤ (∑ a, x j a * w (j, a))^2 / (blockNorm x j)^2 := by positivity
      nlinarith [mul_nonneg ht0 hs, mul_nonneg (sub_nonneg.2 ht) hq]
    · exact le_rfl
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.sub Matrix.isHermitian_one (blockD_herm κ x), fun w => ?_⟩
    simp only [star_trivial]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, quadD, hww, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs with hj
    · have hNp : 0 < blockNorm x j := hκ.trans hj
      have ht0 : 0 ≤ κ / blockNorm x j := by positivity
      have hcs : (∑ a, x j a * w (j, a))^2 ≤ (∑ a, (x j a)^2) * ∑ a, (w (j, a))^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have : (∑ a, x j a * w (j, a))^2 / (blockNorm x j)^2 ≤ ∑ a, (w (j, a))^2 := by
        rw [div_le_iff₀ (by positivity), hN2]; nlinarith
      nlinarith [mul_nonneg ht0 (sub_nonneg.2 this)]
    · simp only [sub_zero, le_refl]
      exact Finset.sum_nonneg fun a _ => sq_nonneg _

open scoped ComplexOrder in
lemma psd_map {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℝ) (h : D.PosSemidef) :
    (D.map (Complex.ofRealHom)).PosSemidef := by
  have hH : D.IsHermitian := h.1
  have hsym : ∀ i j, D i j = D j i := fun i j => by
    have := congrFun (congrFun hH.eq j) i
    simpa [Matrix.conjTranspose_apply] using this
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym j i]
  · have hh := (Matrix.posSemidef_iff_dotProduct_mulVec.1 h).2
    have hq := hh (fun i => (w i).re)
    have hq2 := hh (fun i => (w i).im)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at hq hq2
    rw [Complex.nonneg_iff]
    have e : star w ⬝ᵥ (D.map Complex.ofRealHom *ᵥ w) =
        ∑ i, ∑ j, star (w i) * ((D i j : ℂ) * w j) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [e]
    have pr : ∀ i j, (star (w i) * ((D i j : ℂ) * w j)).re =
        (w i).re * (D i j * (w j).re) + (w i).im * (D i j * (w j).im) := by
      intro i j
      simp [Complex.mul_re, Complex.mul_im]
      all_goals ring
    have pi : ∀ i j, (star (w i) * ((D i j : ℂ) * w j)).im =
        (w i).re * (D i j * (w j).im) - (w j).re * (D j i * (w i).im) := by
      intro i j
      rw [hsym j i]
      simp [Complex.mul_re, Complex.mul_im]
      all_goals ring
    constructor
    · simp only [Complex.re_sum, pr, Finset.sum_add_distrib]
      exact add_nonneg hq hq2
    · simp only [Complex.im_sum, pi, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i j => (w j).re * (D j i * (w i).im))]
      simp

section part2
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

lemma part2 : ∀ (d c : ℕ), 0 < d → 0 < c →
      ∀ (κ : ℝ), 0 < κ → ∀ x : Fin d → Fin c → ℝ,
      (∀ j, blockNorm x j ≠ κ) →
      ∀ G : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ,
      G.PosSemidef → (1-G).PosSemidef →
      ∀ R : ℝ, 0 ≤ R →
      (∀ l ∈ spectrum ℝ (G.map Complex.ofRealHom), |2*l-1| ≤ R) →
      ∀ z ∈ spectrum ℂ ((productAB κ x G).map Complex.ofRealHom), ‖2*z-1‖ ≤ R := by
  intro d c hd hc κ hκ x _ G hG _ R hR0 hspec z hz
  haveI : Nonempty (Fin d × Fin c) := ⟨(⟨0, hd⟩, ⟨0, hc⟩)⟩
  obtain ⟨hD1, hD2⟩ := blockD_psd κ hκ x
  have hGc : 0 ≤ G.map Complex.ofRealHom := Matrix.nonneg_iff_posSemidef.2 (psd_map G hG)
  have hDc : 0 ≤ (blockD κ x).map Complex.ofRealHom := Matrix.nonneg_iff_posSemidef.2 (psd_map _ hD1)
  have hDc' : 0 ≤ 1 - (blockD κ x).map Complex.ofRealHom := by
    have := psd_map _ hD2
    have e : (1 - blockD κ x).map Complex.ofRealHom = 1 - (blockD κ x).map Complex.ofRealHom := by
      have := map_sub (Complex.ofRealHom.mapMatrix (m := Fin d × Fin c)) 1 (blockD κ x)
      simpa [RingHom.mapMatrix_apply] using this
    rw [e] at this
    exact Matrix.nonneg_iff_posSemidef.2 this
  have hP : (productAB κ x G).map Complex.ofRealHom =
      G.map Complex.ofRealHom * (blockD κ x).map Complex.ofRealHom +
      (1 - G.map Complex.ofRealHom) * (1 - (blockD κ x).map Complex.ofRealHom) := by
    have := congrArg (Complex.ofRealHom.mapMatrix (m := Fin d × Fin c)) (rfl : productAB κ x G = productAB κ x G)
    unfold productAB
    have h := map_add (Complex.ofRealHom.mapMatrix (m := Fin d × Fin c))
      (G * blockD κ x) ((1 - G) * (1 - blockD κ x))
    simpa [RingHom.mapMatrix_apply, map_mul, map_sub] using h
  rw [hP] at hz
  refine prod_bound _ _ hGc hDc hDc' R hR0 ?_ z hz
  intro l hl
  have hGs : IsSelfAdjoint (G.map Complex.ofRealHom) := IsSelfAdjoint.of_nonneg hGc
  have hre : l = (l.re : ℂ) := hGs.mem_spectrum_eq_re hl
  have h1 : l.re ∈ spectrum ℝ (G.map Complex.ofRealHom) := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    rw [hre] at hl
    simpa using hl
  have := hspec _ h1
  have e : 2 * l - 1 = ((2 * l.re - 1 : ℝ) : ℂ) := by
    conv_lhs => rw [hre]
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact this
end part2

end OMA.Help_mo_220018

theorem OMA.solution : type_of% @OMA.S_mo_220018.main := ⟨OMA.Help_mo_220018.counter, OMA.Help_mo_220018.part2⟩
