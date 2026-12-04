import OMAStatements.S_mo_359363
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Dual

open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise MatrixOrder InnerProductSpace
open Matrix

noncomputable section

namespace OMA_mo_359363

open OMA.S_mo_359363

private theorem decode_encode {n : ℕ} (X : Mat n) : decode (encode X) = X := by
  ext i j
  exact Complex.ext rfl rfl

private theorem encode_decode {n : ℕ} (x : HSpace n) : encode (decode x) = x := by
  ext ⟨i,j,k⟩
  cases k <;> rfl

private def coord (n : ℕ) : Mat n ≃ₗ[ℝ] HSpace n where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode
  map_add' X Z := by
    ext ⟨i,j,k⟩
    cases k <;> rfl
  map_smul' c X := by
    ext ⟨i,j,k⟩
    cases k
    · exact Complex.smul_re c (X i j)
    · exact Complex.smul_im c (X i j)

private theorem pair_inner {n : ℕ} (X Z : Mat n) : pair X Z = ⟪coord n X, coord n Z⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  unfold pair
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Finset.univ = ({false, true} : Finset Bool) by decide, Finset.sum_pair (by decide)]
  change (star (X i j) * Z i j).re =
    ⟪(X i j).re, (Z i j).re⟫_ℝ + ⟪(X i j).im, (Z i j).im⟫_ℝ
  simp [Complex.mul_re, mul_comm]

private theorem pair_sub_right {n : ℕ} (X Y Z : Mat n) :
    pair X (Y-Z) = pair X Y - pair X Z := by
  simp only [pair_inner, map_sub, inner_sub_right]

private theorem pair_add_left {n : ℕ} (X Y Z : Mat n) :
    pair (X+Y) Z = pair X Z + pair Y Z := by
  simp only [pair_inner, map_add, inner_add_left]

private theorem pair_smul_left {n : ℕ} (c : ℝ) (X Z : Mat n) :
    pair (c • X) Z = c * pair X Z := by
  simp only [pair_inner, map_smul, real_inner_smul_left]

private theorem pair_trace {n : ℕ} (Y X : Mat n) :
    pair Y X = (Yᴴ * X).trace.re := by
  simp only [pair, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]

private theorem pair_transpose {n : ℕ} (Y X : Mat n) : pair Yᴴ X = pair Y Xᴴ := by
  unfold pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply, Complex.mul_re, mul_comm]

private theorem pair_psd_nonneg {n : ℕ} {Y X : Mat n}
    (hY : Y.PosSemidef) (hX : X.PosSemidef) : 0 ≤ pair Y X := by
  rw [pair_trace, hY.isHermitian.eq]
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  rw [hB, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm Bᴴ]
  exact (Complex.nonneg_iff.mp (hX.mul_mul_conjTranspose_same B).trace_nonneg).1

private theorem psd_of_pair {n : ℕ} {Y : Mat n} (hY : Y.IsHermitian)
    (h : ∀ X : Mat n, X.PosSemidef → 0 ≤ pair Y X) : Y.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hY
  intro v
  refine Complex.nonneg_iff.mpr ⟨?_, (hY.im_star_dotProduct_mulVec_self v).symm⟩
  have hh := h _ (Matrix.posSemidef_vecMulVec_self_star v)
  rw [pair_trace, hY.eq] at hh
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum,
    Complex.re_sum] at hh ⊢
  convert hh using 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

private theorem entry_pair_le (y x : ℂ) : (star y * x).re ≤ ‖y‖ * ‖x‖ := by
  simpa only [norm_mul, norm_star] using Complex.re_le_norm (star y * x)

private theorem pair_le {n : ℕ} (Y X : Mat n) : pair Y X ≤ entrySum Y * ‖X‖ := by
  simp only [pair, entrySum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (entry_pair_le _ _).trans (mul_le_mul_of_nonneg_left
      (Matrix.norm_entry_le_entrywise_sup_norm X) (norm_nonneg _))

private theorem entrySum_nonneg {n : ℕ} (Y : Mat n) : 0 ≤ entrySum Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem entrySum_le {n : ℕ} (Y : Mat n) : entrySum Y ≤ (n : ℝ)^2 * ‖Y‖ := by
  calc
    entrySum Y ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖Y‖ :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        Matrix.norm_entry_le_entrywise_sup_norm Y
    _ = _ := by simp [pow_two, mul_assoc]

private theorem coord_norm_le {n : ℕ} (X : Mat n) : ‖coord n X‖ ≤ n * ‖X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq, ← pair_inner, mul_pow]
  exact (pair_le X X).trans (by simpa [pow_two, mul_assoc] using
      mul_le_mul_of_nonneg_right (entrySum_le X) (norm_nonneg X))

private theorem hermPart_hermitian {n : ℕ} (X : Mat n) : (hermPart X).IsHermitian := by
  change (hermPart X)ᴴ = _
  rw [hermPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, star_trivial, add_comm]

private theorem hermPart_eq {n : ℕ} {X : Mat n} (hX : X.IsHermitian) : hermPart X = X := by
  rw [hermPart, hX.eq, ← two_smul ℝ X, smul_smul]
  norm_num

private theorem hermPart_sub {n : ℕ} (X Z : Mat n) : hermPart (X-Z) = hermPart X-hermPart Z := by
  simp only [hermPart, Matrix.conjTranspose_sub, ← smul_sub]
  congr 1
  abel

private theorem hermPart_norm_le {n : ℕ} (X : Mat n) : ‖hermPart X‖ ≤ ‖X‖ := by
  rw [hermPart, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hh := norm_add_le X Xᴴ
  rw [Matrix.norm_conjTranspose] at hh
  linarith

private theorem pair_comm {n : ℕ} (X Y : Mat n) : pair X Y = pair Y X := by
  simp only [pair_inner, real_inner_comm]

private theorem hermPart_pair {n : ℕ} (Y X : Mat n) : pair (hermPart Y) X = pair Y (hermPart X) := by
  rw [pair_comm Y (hermPart X)]
  simp only [hermPart, pair_smul_left, pair_add_left, pair_transpose]
  rw [pair_comm X Y, pair_comm X Yᴴ, pair_transpose]

private theorem phase_norm_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, phase]
  · rw [phase, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private theorem phase_pair (z : ℂ) : (star z * phase z).re = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [phase, mul_smul_comm, Complex.smul_re, Complex.star_def, Complex.conj_mul']
    rw [← Complex.ofReal_pow, Complex.ofReal_re, smul_eq_mul, pow_two]
    rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]

private theorem phase_pair_self (z : ℂ) : (star (phase z) * z).re = ‖z‖ := by
  rw [← phase_pair z]
  simp [Complex.mul_re, mul_comm]

private theorem weak_duality {n : ℕ} (A : Mat n) {Y X : Mat n}
    (hY : dualFeasible Y) (hX : X.PosSemidef) : -pair Y A ≤ ‖A-X‖ := by
  have h := pair_le Y (X-A)
  rw [pair_sub_right, norm_sub_rev] at h
  have h₀ := pair_psd_nonneg hY.1 hX
  have h₁ := mul_le_mul_of_nonneg_right hY.2 (norm_nonneg (A-X))
  linarith

private theorem clip_psd {n : ℕ} (x : HSpace n) : (decode (clipStep x)).PosSemidef := by
  rw [clipStep, decode_encode, spectralClip]
  exact (CFC.posPart_nonneg _).posSemidef

/-- The skew-Hermitian component is orthogonal to Hermitian matrices, and the negative
spectral part is orthogonal to the positive part. -/
private theorem clip_distance {n : ℕ} (x : HSpace n) {Z : Mat n} (hZ : Z.PosSemidef) :
    ‖clipStep x - coord n Z‖ ^ 2 ≤ ‖x - coord n Z‖ ^ 2 := by
  let B := decode x
  let H := hermPart B
  let P : Mat n := H⁺
  let N : Mat n := H⁻
  have hP : P.PosSemidef := (CFC.posPart_nonneg H).posSemidef
  have hN : N.PosSemidef := (CFC.negPart_nonneg H).posSemidef
  have hsplit : H - P = -N := by
    have hh := CFC.posPart_sub_negPart H (Matrix.isHermitian_iff_isSelfAdjoint.mp (hermPart_hermitian B))
    change P - N = H at hh
    rw [← hh]
    abel
  have horth : pair N P = 0 := by
    rw [pair_trace, hN.isHermitian.eq]
    change (H⁻ * H⁺).trace.re = 0
    rw [CFC.negPart_mul_posPart, Matrix.trace_zero, Complex.zero_re]
  have hnormal : pair (B-P) (Z-P) ≤ 0 := by
    rw [← hermPart_eq (hZ.isHermitian.sub hP.isHermitian), ← hermPart_pair, hermPart_sub,
      hermPart_eq hP.isHermitian]
    change pair (H-P) (Z-P) ≤ 0
    rw [hsplit, ← neg_one_smul ℝ N, pair_smul_left, pair_sub_right, horth]
    linarith [pair_psd_nonneg hN hZ]
  have hx : coord n B = x := encode_decode x
  have hp : coord n P = clipStep x := rfl
  rw [show x - coord n Z = (x - clipStep x) - (coord n Z - clipStep x) by abel,
    norm_sub_sq_real (x - clipStep x) (coord n Z - clipStep x),
    norm_sub_rev (clipStep x) (coord n Z)]
  rw [pair_inner, map_sub, map_sub, hx, hp] at hnormal
  linarith [sq_nonneg ‖x - clipStep x‖]

private theorem phase_max {n : ℕ} (B : Mat (n+1)) :
    ‖B (largest B).1 (largest B).2‖ = ‖B‖ := by
  let f := fun ij : Fin (n+1) × Fin (n+1) => ‖B ij.1 ij.2‖
  have hmem (ij : Fin (n+1) × Fin (n+1)) : ij ∈ indices (n+1) := by
    rcases ij with ⟨i,j⟩
    exact List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩
  have hl : largest B ∈ (indices (n+1)).argmax f := by
    cases h : (indices (n+1)).argmax f with
    | none =>
      rw [List.argmax_eq_none] at h
      simpa [h] using hmem (0,0)
    | some ij =>
      have he : largest B = ij := by simp [largest, f, h]
      simp [he]
  refine le_antisymm (Matrix.norm_entry_le_entrywise_sup_norm B) ?_
  exact (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => List.le_of_mem_argmax (f := f) (hmem (i,j)) hl

private theorem entryGradient_inner {n : ℕ} (i j : Fin n) (z : ℂ) (x : HSpace n) :
    ⟪entryGradient i j z, x⟫_ℝ = (star z * decode x i j).re := by
  rw [entryGradient, inner_add_left]
  change ⟪EuclideanSpace.single (i,j,false) z.re, x⟫_ℝ +
    ⟪EuclideanSpace.single (i,j,true) z.im, x⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp [decode, Complex.mul_re]

private theorem decode_entryGradient {n : ℕ} (i j : Fin n) (z : ℂ) :
    decode (entryGradient i j z) i j = z := by
  apply Complex.ext <;> simp [decode, entryGradient]

private theorem gradient_norm_sq {n : ℕ} (A : Mat (n+1)) (x : HSpace (n+1)) :
    ‖gradient A x‖ ^ 2 ≤ 1 := by
  unfold gradient
  dsimp only
  generalize largest (decode x - A) = ij
  let w := phase ((decode x - A) ij.1 ij.2)
  change ‖entryGradient ij.1 ij.2 w‖ ^ 2 ≤ 1
  rw [← real_inner_self_eq_norm_sq, entryGradient_inner, decode_entryGradient]
  have hw : ‖w‖ ≤ 1 := phase_norm_le _
  have hh := mul_le_mul hw hw (norm_nonneg w) zero_le_one
  exact (entry_pair_le w w).trans (by simpa only [one_mul] using hh)

private theorem gradient_objective {n : ℕ} (A : Mat (n+1)) (x y : HSpace (n+1)) :
    objective A x - objective A y ≤ ⟪gradient A x, x-y⟫_ℝ := by
  let ij := largest (decode x - A)
  let d := (decode x - A) ij.1 ij.2
  let e := (decode y - A) ij.1 ij.2
  have hx : objective A x = ‖d‖ := (phase_max (decode x - A)).symm
  have hy : ‖e‖ ≤ objective A y := Matrix.norm_entry_le_entrywise_sup_norm (decode y - A)
  change _ ≤ ⟪entryGradient ij.1 ij.2 (phase d), x-y⟫_ℝ
  rw [entryGradient_inner]
  have he : decode (x-y) ij.1 ij.2 = d-e := by
    have hdec : decode (x-y) = decode x - decode y := (coord (n+1)).symm.map_sub x y
    rw [hdec]
    change decode x ij.1 ij.2 - decode y ij.1 ij.2 =
      (decode x ij.1 ij.2 - A ij.1 ij.2) - (decode y ij.1 ij.2 - A ij.1 ij.2)
    abel
  rw [he, mul_sub, Complex.sub_re, phase_pair_self, hx]
  have hh := (entry_pair_le (phase d) e).trans
    (by simpa using mul_le_mul_of_nonneg_right (phase_norm_le d) (norm_nonneg e))
  linarith

open scoped Matrix.Norms.L2Operator in
private theorem psd_closed (n : ℕ) : IsClosed {X : Mat n | X.PosSemidef} := by
  simp only [← Matrix.nonneg_iff_posSemidef]
  exact CStarAlgebra.isClosed_nonneg

private theorem nearest_exists {n : ℕ} (A : Mat n) :
    ∃ P : Mat n, P.PosSemidef ∧ ∀ X : Mat n, X.PosSemidef → ‖A-P‖ ≤ ‖A-X‖ := by
  obtain ⟨P, hP, hp⟩ := (psd_closed n).exists_infDist_eq_dist
    ⟨0, Matrix.PosSemidef.zero⟩ A
  refine ⟨P, hP, fun X hX => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← hp]
  exact Metric.infDist_le_dist_of_mem hX

private theorem pair_add_right {n : ℕ} (X Y Z : Mat n) :
    pair X (Y+Z) = pair X Y + pair X Z := by
  simp only [pair_inner, map_add, inner_add_right]

private theorem pair_smul_right {n : ℕ} (c : ℝ) (X Y : Mat n) :
    pair X (c • Y) = c * pair X Y := by
  simp only [pair_inner, map_smul, real_inner_smul_right]

/-- A separator for the open ball at the primal distance is nonnegative on the cone.
Its Hermitian representative attains its support on the unit ball entry by entry. -/
private theorem dual_attained {n : ℕ} (A : Mat n) (hA : A.IsHermitian) :
    ∃ P Y : Mat n, P.PosSemidef ∧ dualFeasible Y ∧ -pair Y A = ‖A-P‖ ∧
      (∀ Z : Mat n, dualFeasible Z → -pair Z A ≤ -pair Y A) ∧
      ∀ X : Mat n, X.PosSemidef →
        ((∀ Q : Mat n, Q.PosSemidef → ‖A-X‖ ≤ ‖A-Q‖) ↔ ‖A-X‖ = -pair Y A) := by
  obtain ⟨P, hP, hmin⟩ := nearest_exists A
  suffices ∃ Y, dualFeasible Y ∧ -pair Y A = ‖A-P‖ by
    obtain ⟨Y, hY, he⟩ := this
    refine ⟨P, Y, hP, hY, he, fun Z hZ => he ▸ weak_duality A hZ hP, ?_⟩
    intro X hX
    constructor
    · intro h
      rw [he]
      exact le_antisymm (h P hP) (hmin X hX)
    · intro h
      rw [h, he]
      exact hmin
  let d := ‖A-P‖
  by_cases hd : d = 0
  · refine ⟨0, ⟨Matrix.PosSemidef.zero, by simp [entrySum]⟩, ?_⟩
    change -pair 0 A = d
    simp [pair, hd]
  have hdpos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
  let K : Set (Mat n) := {X | X.PosSemidef}
  have hK : Convex ℝ K := by
    intro X hX Z hZ a b ha hb _
    exact (Matrix.PosSemidef.smul hX ha).add (Matrix.PosSemidef.smul hZ hb)
  have hdis : Disjoint (Metric.ball A d) K := by
    refine Set.disjoint_left.mpr fun X hx hX => ?_
    have h := hmin X hX
    apply (not_lt_of_ge h)
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
  obtain ⟨f, u, hfball, hfcone⟩ :=
    geometric_hahn_banach_open (convex_ball A d) Metric.isOpen_ball hK hdis
  have hu : u ≤ 0 := by simpa using hfcone 0 Matrix.PosSemidef.zero
  have hfnonneg (X : Mat n) (hX : X.PosSemidef) : 0 ≤ f X := by
    by_contra! h
    let c := (1-u)/(-f X)
    have hc : 0 ≤ c := div_nonneg (by linarith) (by linarith)
    have hh := hfcone (c • X) (hX.smul hc)
    rw [map_smul, smul_eq_mul] at hh
    have hc' : c * (-f X) = 1-u := div_mul_cancel₀ _ (by linarith)
    linarith
  let g : StrongDual ℝ (HSpace n) :=
    f.comp (coord n).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let y := (InnerProductSpace.toDual ℝ (HSpace n)).symm g
  let Y := hermPart (decode y)
  have hy (X : Mat n) : pair (decode y) X = f X := by
    rw [pair_inner]
    change ⟪encode (decode y), coord n X⟫_ℝ = f X
    rw [encode_decode, InnerProductSpace.toDual_symm_apply]
    change f (decode (encode X)) = _
    rw [decode_encode]
  have hY (X : Mat n) : pair Y X = f (hermPart X) :=
    (hermPart_pair _ _).trans (hy _)
  have hYpsd : Y.PosSemidef :=
    psd_of_pair (hermPart_hermitian _) fun X hX => by
      rw [hY, hermPart_eq hX.isHermitian]
      exact hfnonneg X hX
  have hYball (X : Mat n) (hx : ‖X-A‖ < d) : pair Y X < 0 := by
    rw [hY]
    refine (hfball _ ?_).trans_le hu
    rw [Metric.mem_ball, dist_eq_norm, show hermPart X - A = hermPart (X-A) by
      rw [hermPart_sub, hermPart_eq hA]]
    exact (hermPart_norm_le (X-A)).trans_lt hx
  have hYA : pair Y A < 0 := hYball A (by simpa using hdpos)
  let s := entrySum Y
  have hs : 0 < s := by
    have h := pair_le Y (0-A)
    rw [pair_sub_right] at h
    have hzero : pair Y 0 = 0 := by simp [pair]
    rw [hzero] at h
    by_contra! hh
    have he : s = 0 := le_antisymm hh (entrySum_nonneg Y)
    change 0 - pair Y A ≤ s * _ at h
    rw [he, zero_mul] at h
    linarith
  let W : Mat n := fun i j => phase (Y i j)
  have hW : ‖W‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).2 fun i j => phase_norm_le (Y i j)
  have hWs : pair Y W = s := by simp only [pair, W, s, entrySum, phase_pair]
  have hsup : d * s ≤ -pair Y A := by
    by_contra! hh
    have hlt : (-pair Y A) / s < d := (div_lt_iff₀ hs).2 hh
    let t := ((-pair Y A) / s + d) / 2
    have ht : 0 ≤ t := by
      exact div_nonneg (add_nonneg (div_nonneg (neg_nonneg.mpr hYA.le) hs.le) hdpos.le) (by norm_num)
    have htd : t < d := by dsimp [t]; linarith
    have he : ‖A + t • W - A‖ < d := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]
      exact (mul_le_of_le_one_right ht hW).trans_lt htd
    have hb := hYball _ he
    rw [pair_add_right, pair_smul_right, hWs] at hb
    have hcontra : -pair Y A < t*s :=
      (div_lt_iff₀ hs).1 (by dsimp [t]; linarith)
    linarith
  let Z := s⁻¹ • Y
  have hZ : dualFeasible Z := by
    refine ⟨hYpsd.smul (inv_nonneg.mpr hs.le), ?_⟩
    change entrySum (s⁻¹ • Y) ≤ 1
    simp only [entrySum, Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      ← Finset.mul_sum]
    change s⁻¹ * s ≤ 1
    rw [inv_mul_cancel₀ hs.ne']
  refine ⟨Z, hZ, le_antisymm (weak_duality A hZ hP) ?_⟩
  change d ≤ -pair (s⁻¹ • Y) A
  rw [pair_smul_left, ← mul_neg, ← div_eq_inv_mul]
  exact (le_div_iff₀ hs).2 hsup

private theorem projected_step {n : ℕ} (A : Mat (n+1)) (x : HSpace (n+1))
    {Z : Mat (n+1)} (hZ : Z.PosSemidef) {η : ℝ} (hη : 0 ≤ η) :
    ‖clipStep (x-η • gradient A x) - coord (n+1) Z‖^2 ≤
      ‖x - coord (n+1) Z‖^2 - 2*η*(objective A x - objective A (coord (n+1) Z)) + η^2 := by
  apply (clip_distance _ hZ).trans
  rw [show x - η • gradient A x - coord (n+1) Z =
    (x - coord (n+1) Z) - η • gradient A x by abel,
    norm_sub_sq_real, real_inner_smul_right, real_inner_comm (gradient A x) (x - coord (n+1) Z),
    norm_smul, Real.norm_of_nonneg hη, mul_pow]
  have hg := mul_le_mul_of_nonneg_left (gradient_objective A x (coord (n+1) Z)) hη
  have hn := mul_le_mul_of_nonneg_left (gradient_norm_sq A x) (sq_nonneg η)
  linarith

private theorem stream_succ {n : ℕ} (A : Mat (n+1)) (η : ℝ) (T : ℕ) :
    streamState A η (T+1) =
      let s := streamState A η T
      (clipStep (s.1 - η • gradient A s.1),
        if objective A s.1 < objective A s.2 then s.1 else s.2) := by
  simp only [streamState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- The current squared distance and the accumulated best objective gap are bounded
by the initial squared distance plus the sum of squared step sizes. -/
private theorem stream_invariant {n : ℕ} (A : Mat (n+1)) {η : ℝ} (hη : 0 ≤ η)
    {Z : Mat (n+1)} (hZ : Z.PosSemidef) (T : ℕ) :
    (decode (streamState A η T).1).PosSemidef ∧
    (decode (streamState A η T).2).PosSemidef ∧
    objective A (streamState A η T).2 ≤ objective A 0 ∧
    ‖(streamState A η T).1 - coord (n+1) Z‖^2 +
      (2*η*T)*(objective A (streamState A η T).2 - objective A (coord (n+1) Z)) ≤
      ‖coord (n+1) Z‖^2 + T*η^2 := by
  induction T with
  | zero =>
    have hzero : decode (0 : HSpace (n+1)) = 0 := (coord (n+1)).symm.map_zero
    simp [streamState, hzero, Matrix.PosSemidef.zero]
  | succ T ih =>
    let s := streamState A η T
    let x := s.1
    let b := s.2
    let x' := clipStep (x-η • gradient A x)
    let b' := if objective A x < objective A b then x else b
    change (decode x).PosSemidef ∧ (decode b).PosSemidef ∧
      objective A b ≤ objective A 0 ∧ _ at ih
    obtain ⟨hx, hb, hb0, ih⟩ := ih
    have hbest : (decode b').PosSemidef ∧ objective A b' ≤ objective A b ∧
        objective A b' ≤ objective A x := by
      dsimp [b']
      split_ifs with h
      · exact ⟨hx, h.le, le_rfl⟩
      · exact ⟨hb, le_rfl, le_of_not_gt h⟩
    rw [stream_succ]
    change (decode x').PosSemidef ∧ (decode b').PosSemidef ∧
      objective A b' ≤ objective A 0 ∧ _
    refine ⟨clip_psd _, hbest.1, hbest.2.1.trans hb0, ?_⟩
    let f := objective A
    let p := coord (n+1) Z
    change ‖x - p‖^2 + (2*η*T)*(f b-f p) ≤ ‖p‖^2 + ↑T*η^2 at ih
    change ‖x' - p‖^2 + (2*η*(↑(T+1) : ℝ))*(f b'-f p) ≤
      ‖p‖^2 + ↑(T+1)*η^2
    have hstep : ‖x' - p‖^2 ≤ ‖x-p‖^2 - 2*η*(f x-f p) + η^2 :=
      projected_step A x hZ hη
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hbest.2.1 (f p))
      (show 0 ≤ 2*η*(T:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hbest.2.2 (f p))
      (show 0 ≤ 2*η by positivity)
    push_cast
    dsimp only [f] at *
    linarith only [ih, hstep, h1, h2]

private theorem objective_coord {n : ℕ} (A X : Mat n) :
    objective A (coord n X) = ‖A-X‖ := by
  unfold objective
  change ‖decode (encode X) - A‖ = _
  rw [decode_encode, norm_sub_rev]

private theorem objective_zero {n : ℕ} (A : Mat n) : objective A 0 = ‖A‖ := by
  simpa only [map_zero, sub_zero] using objective_coord A 0

private theorem stream_bound {n : ℕ} (A : Mat (n+1)) (_hA : A.IsHermitian) (T : ℕ) (hT : 0<T) :
    (streamApprox A T).PosSemidef ∧ ∀ Z : Mat (n+1), Z.PosSemidef →
      ‖A-streamApprox A T‖ ≤ ‖A-Z‖ + descentRadius A / Real.sqrt T := by
  obtain ⟨P, hP, hmin⟩ := nearest_exists A
  let R := descentRadius A
  let t := Real.sqrt T
  let η := R/t
  have hR : 0 ≤ R := by unfold R descentRadius; positivity
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have ht2 : t^2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hη : 0 ≤ η := div_nonneg hR ht.le
  let s := streamState A η T
  obtain ⟨_, hb, hb0, hsum⟩ := stream_invariant A hη hP T
  change (decode s.2).PosSemidef at hb
  change objective A s.2 ≤ objective A 0 at hb0
  change ‖s.1 - coord (n+1) P‖^2 +
      (2*η*T)*(objective A s.2-objective A (coord (n+1) P)) ≤
    ‖coord (n+1) P‖^2 + T*η^2 at hsum
  change (decode s.2).PosSemidef ∧ ∀ Z : Mat (n+1), Z.PosSemidef →
      ‖A-decode s.2‖ ≤ ‖A-Z‖+η
  refine ⟨hb, fun Z hZ => ?_⟩
  have hobj : objective A s.2 = ‖A-decode s.2‖ := norm_sub_rev _ _
  rw [← hobj]
  by_cases hr : R = 0
  · have hA0 : ‖A‖ = 0 := by
      have hn : (0 : ℝ) < 2 * ((n+1 : ℕ) : ℝ) := by positivity
      exact (mul_eq_zero.mp hr).resolve_left hn.ne'
    rw [objective_zero, hA0] at hb0
    exact hb0.trans (by positivity)
  have hηpos : 0 < η := div_pos (lt_of_le_of_ne hR (Ne.symm hr)) ht
  have hPN : ‖P‖ ≤ 2*‖A‖ := by
    have hp := hmin 0 Matrix.PosSemidef.zero
    rw [sub_zero] at hp
    rw [norm_sub_rev] at hp
    have hh := norm_add_le (P-A) A
    rw [sub_add_cancel] at hh
    linarith
  have hc : ‖coord (n+1) P‖ ≤ R := by
    exact (coord_norm_le P).trans (by
      unfold R descentRadius
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hPN (show 0 ≤ (n:ℝ)+1 by positivity)])
  have hcs := (sq_le_sq₀ (norm_nonneg _) hR).2 hc
  have hRη : R = η*t := (div_mul_cancel₀ _ ht.ne').symm
  have hR2 : R^2 = T*η^2 := by rw [hRη, mul_pow, ht2, mul_comm]
  have hscale : 0 < (2*η*T : ℝ) := by positivity
  have hgap : objective A s.2 - objective A (coord (n+1) P) ≤ η := by
    apply (mul_le_mul_iff_right₀ hscale).mp
    linarith only [hsum, hcs, hR2, sq_nonneg ‖s.1 - coord (n+1) P‖]
  rw [objective_coord] at hgap
  linarith [hmin Z hZ]

private theorem stream_tolerance {n : ℕ} (A : Mat (n+1)) (hA : A.IsHermitian)
    (ε : ℝ) (hε : 0<ε) :
    (streamApprox A (stepsFor A ε)).PosSemidef ∧ ∀ Z : Mat (n+1), Z.PosSemidef →
      ‖A-streamApprox A (stepsFor A ε)‖ ≤ ‖A-Z‖+ε := by
  let T := stepsFor A ε
  have hT : 0<T := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  obtain ⟨hP, h⟩ := stream_bound A hA T hT
  have hR : 0 ≤ descentRadius A := by unfold descentRadius; positivity
  have hS : 0 < Real.sqrt T := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have hceil : ⌈(descentRadius A / ε)^(2 : ℕ)⌉₊ ≤ T := le_max_right _ _
  have hsq : (descentRadius A / ε)^2 ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hs : descentRadius A / ε ≤ Real.sqrt T := by
    apply (sq_le_sq₀ (div_nonneg hR hε.le) hS.le).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hsq
  have he : descentRadius A / Real.sqrt T ≤ ε := by
    apply (div_le_iff₀ hS).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hs
  exact ⟨hP, fun Z hZ => (h Z hZ).trans (add_le_add_right he _)⟩

private theorem double_hermitian (a b : ℝ) (z : ℂ) : (doubleHerm a b z).IsHermitian := by
  change (doubleHerm a b z)ᴴ = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubleHerm, Matrix.conjTranspose_apply]

private theorem double_psd (a b : ℝ) (z : ℂ) :
    (doubleHerm a b z).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ b ∧ ‖z‖ ^ 2 ≤ a * b := by
  have hd : (doubleHerm a b z).det.re = a * b - ‖z‖ ^ 2 := by
    rw [doubleHerm, Matrix.det_fin_two_of]
    change (((a : ℂ) * (b : ℂ)) - z * star z).re = _
    rw [mul_comm z, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact (Complex.nonneg_iff.mp (h.diag_nonneg (i := 0))).1
    · exact (Complex.nonneg_iff.mp (h.diag_nonneg (i := 1))).1
    · have hdet := (Complex.nonneg_iff.mp h.det_nonneg).1
      linarith
  · rintro ⟨ha, hb, hz⟩
    let h := double_hermitian a b z
    let e := h.eigenvalues
    have hs : 0 ≤ e 0 + e 1 := by
      have hh := congrArg Complex.re h.trace_eq_sum_eigenvalues
      rw [Matrix.trace_fin_two, Fin.sum_univ_two] at hh
      change ((a : ℂ) + (b : ℂ)).re = ((e 0 : ℂ) + (e 1 : ℂ)).re at hh
      simp only [Complex.add_re, Complex.ofReal_re] at hh
      linarith
    have hp : 0 ≤ e 0 * e 1 := by
      have hh := congrArg Complex.re h.det_eq_prod_eigenvalues
      rw [Fin.prod_univ_two] at hh
      change (doubleHerm a b z).det.re = ((e 0 : ℂ) * (e 1 : ℂ)).re at hh
      rw [← Complex.ofReal_mul, Complex.ofReal_re, hd] at hh
      linarith
    have nonneg_of_sum_prod (x y : ℝ) (hs : 0 ≤ x+y) (hp : 0 ≤ x*y) : 0 ≤ x := by
      by_contra! hx
      exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos hx (by linarith))
    rw [h.posSemidef_iff_eigenvalues_nonneg]
    intro i
    fin_cases i
    · exact nonneg_of_sum_prod _ _ hs hp
    · exact nonneg_of_sum_prod _ _ (by rwa [add_comm]) (by rwa [mul_comm])

private theorem psd_as_double {X : Mat 2} (h : X.PosSemidef) :
    X = doubleHerm (X 0 0).re (X 1 1).re (X 0 1) := by
  have him (i : Fin 2) := (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).2
  have hoff : X 1 0 = star (X 0 1) := by
    exact (congrArg (fun M : Mat 2 => M 1 0) h.isHermitian.eq).symm
  ext i j
  fin_cases i <;> fin_cases j
  · exact Complex.ext rfl (him 0).symm
  · rfl
  · exact hoff
  · exact Complex.ext rfl (him 1).symm

/-- At fixed radius the largest admissible diagonal entries and the smallest admissible
off-diagonal modulus give the least restrictive determinant inequality. -/
private theorem double_ball (a b : ℝ) (z : ℂ) (r : ℝ) :
    (∃ X : Mat 2, X.PosSemidef ∧ ‖X - doubleHerm a b z‖ ≤ r) ↔
      0 ≤ r ∧ 0 ≤ a+r ∧ 0 ≤ b+r ∧ (max 0 (‖z‖-r))^2 ≤ (a+r)*(b+r) := by
  constructor
  · rintro ⟨X, hX, hr⟩
    rw [psd_as_double hX] at hr hX
    generalize (X 0 0).re = x, (X 1 1).re = y, X 0 1 = w at hr hX
    obtain ⟨hx, hy, hw⟩ := (double_psd x y w).mp hX
    have hr0 := (norm_nonneg _).trans hr
    have he := (Matrix.norm_le_iff hr0).mp hr
    have hxa : x ≤ a+r := by
      have h := he 0 0
      change ‖(x : ℂ) - (a : ℂ)‖ ≤ r at h
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
      linarith [(abs_le.mp h).2]
    have hyb : y ≤ b+r := by
      have h := he 1 1
      change ‖(y : ℂ) - (b : ℂ)‖ ≤ r at h
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
      linarith [(abs_le.mp h).2]
    have hwz : ‖w-z‖ ≤ r := he 0 1
    have hzw : ‖z‖ - r ≤ ‖w‖ := by
      linarith [norm_sub_norm_le z w, norm_sub_rev z w]
    have hmax := max_le (norm_nonneg w) hzw
    exact ⟨hr0, hx.trans hxa, hy.trans hyb,
      ((sq_le_sq₀ (le_max_left _ _) (norm_nonneg w)).2 hmax).trans
        (hw.trans (mul_le_mul hxa hyb hy (hx.trans hxa)))⟩
  · rintro ⟨hr, ha, hb, h⟩
    have aux (w : ℂ) (hn : ‖w‖ = max 0 (‖z‖-r)) (hd : ‖w-z‖ ≤ r) :
        ∃ X : Mat 2, X.PosSemidef ∧ ‖X - doubleHerm a b z‖ ≤ r := by
      refine ⟨doubleHerm (a+r) (b+r) w, (double_psd _ _ _).mpr ⟨ha, hb, hn ▸ h⟩,
        (Matrix.norm_le_iff hr).mpr ?_⟩
      intro i j
      fin_cases i <;> fin_cases j
      · change ‖((a+r : ℝ) : ℂ) - (a : ℂ)‖ ≤ r
        rw [← Complex.ofReal_sub, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      · exact hd
      · change ‖star w - star z‖ ≤ r
        rw [← star_sub, norm_star]
        exact hd
      · change ‖((b+r : ℝ) : ℂ) - (b : ℂ)‖ ≤ r
        rw [← Complex.ofReal_sub, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    by_cases hz : ‖z‖ ≤ r
    · exact aux 0 (by rw [max_eq_left (sub_nonpos.mpr hz), norm_zero]) (by simpa using hz)
    · have hsz : 0 < ‖z‖ := lt_of_le_of_lt hr (lt_of_not_ge hz)
      let c := (‖z‖-r)/‖z‖
      have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hz))) hsz.le
      have hc' : c-1 = -r/‖z‖ := by
        dsimp [c]
        field_simp
        ring
      refine aux (c • z) ?_ ?_
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, max_eq_right (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hz)))]
        exact div_mul_cancel₀ _ hsz.ne'
      · rw [show c • z - z = (c-1) • z by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
        rw [hc', abs_div, abs_neg, abs_of_nonneg hr, abs_of_pos hsz, div_mul_cancel₀ _ hsz.ne']

private theorem radius_iff (a b s r : ℝ) :
    radiusTwo a b s ≤ r ↔
      0 ≤ r ∧ 0 ≤ a+r ∧ 0 ≤ b+r ∧ (max 0 (s-r))^2 ≤ (a+r)*(b+r) := by
  let d := max 0 (max (-a) (-b))
  have hd : d ≤ r ↔ 0 ≤ r ∧ 0 ≤ a+r ∧ 0 ≤ b+r := by
    simp only [d, max_le_iff]
    constructor <;> rintro ⟨h0, ha, hb⟩ <;> exact ⟨h0, by linarith, by linarith⟩
  have had : -a ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hbd : -b ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  change (if s ≤ d then d else max d ((s^2-a*b)/(a+b+2*s))) ≤ r ↔ _
  split_ifs with h
  · constructor
    · intro hr
      obtain ⟨h0, ha, hb⟩ := hd.mp hr
      refine ⟨h0, ha, hb, ?_⟩
      rw [max_eq_left (sub_nonpos.mpr (h.trans hr)), zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_nonneg ha hb
    · rintro ⟨h0, ha, hb, _⟩
      exact hd.mpr ⟨h0, ha, hb⟩
  · have hds := lt_of_not_ge h
    have hden : 0 < a+b+2*s := by linarith
    rw [max_le_iff, div_le_iff₀ hden]
    have hpoly : s^2-a*b ≤ r*(a+b+2*s) ↔ (s-r)^2 ≤ (a+r)*(b+r) := by
      constructor <;> intro hh <;> nlinarith only [hh]
    rw [hpoly]
    constructor
    · rintro ⟨hr, hp⟩
      obtain ⟨h0, ha, hb⟩ := hd.mp hr
      refine ⟨h0, ha, hb, ?_⟩
      rcases le_total (s-r) 0 with hsr | hsr
      · simpa [max_eq_left hsr] using mul_nonneg ha hb
      · simpa [max_eq_right hsr] using hp
    · rintro ⟨h0, ha, hb, hp⟩
      refine ⟨hd.mpr ⟨h0, ha, hb⟩, ?_⟩
      rcases le_total r s with hrs | hrs
      · simpa [max_eq_right (sub_nonneg.mpr hrs)] using hp
      · have ham : s-r ≤ 0 := sub_nonpos.mpr hrs
        have h1 : r-s ≤ a+r := by linarith
        have h2 : r-s ≤ b+r := by linarith
        rw [← neg_sq, neg_sub, pow_two]
        exact mul_le_mul h1 h2 (sub_nonneg.mpr hrs) ha

private theorem dimension_two (a b : ℝ) (z : ℂ) (r : ℝ) :
    (∃ X : Mat 2, X.PosSemidef ∧ ‖X - doubleHerm a b z‖ ≤ r) ↔
      radiusTwo a b ‖z‖ ≤ r :=
  (double_ball a b z r).trans (radius_iff a b ‖z‖ r).symm

end OMA_mo_359363

open OMA_mo_359363

theorem OMA.solution : type_of% @OMA.S_mo_359363.main :=
  ⟨@dual_attained, @stream_bound, @stream_tolerance, dimension_two⟩
