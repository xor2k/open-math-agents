import OMAStatements.S_mo_116279
import Mathlib

/-!
The squared length of a pseudoinverse column is the corresponding diagonal entry of the
inverse Gram matrix. Permuting coordinates divides its expected squared length equally
among entries, as in Daniel Zdeblick's MathOverflow answer.
Conditioning on the other rows expresses that squared length as the reciprocal of the
squared norm of a standard Gaussian in their orthogonal complement.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal RealInnerProductSpace

section Helpers

open OMA.S_mo_116279

private lemma measurable_matrix_det {m : Type*} [Fintype m] [DecidableEq m]
    {α : Type*} [MeasurableSpace α] (A : α → Matrix m m ℝ)
    (hA : ∀ i j, Measurable (fun x => A x i j)) :
    Measurable (fun x => (A x).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum _ fun σ _ => ?_
  exact (Finset.measurable_prod _ fun i _ => hA (σ i) i).const_smul _

private lemma measurable_matrix_adjugate {m : Type*} [Fintype m] [DecidableEq m]
    {α : Type*} [MeasurableSpace α] (A : α → Matrix m m ℝ)
    (hA : ∀ i j, Measurable (fun x => A x i j)) (i j : m) :
    Measurable (fun x => (A x).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  refine measurable_matrix_det _ fun r s => ?_
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self]
  · simp [Matrix.updateRow_ne hr, hA r s]

private lemma measurable_pseudoEntry {k d : ℕ} (i : Fin d) (j : Fin k) :
    Measurable (pseudoEntry (k := k) (d := d) i j) := by
  unfold pseudoEntry
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.measurable_sum _ fun a _ => Measurable.mul (by fun_prop) ?_
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  refine Measurable.mul ?_ ?_
  · have hdet : Measurable (fun x : Fin k → Fin d → ℝ =>
        (Matrix.of x * (Matrix.of x).transpose).det) := by
      refine measurable_matrix_det _ fun r s => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.measurable_sum _ fun b _ => (by fun_prop)
    have hinv : (fun x : Fin k → Fin d → ℝ =>
        Ring.inverse (Matrix.of x * (Matrix.of x).transpose).det) =
        fun x => ((Matrix.of x * (Matrix.of x).transpose).det)⁻¹ := by
      ext x
      by_cases hx : (Matrix.of x * (Matrix.of x).transpose).det = 0 <;>
        simp [hx, Ring.inverse]
    rw [hinv]
    exact hdet.inv
  · refine measurable_matrix_adjugate _ (fun r s => ?_) a j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.measurable_sum _ fun b _ => (by fun_prop)

private noncomputable abbrev rowLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private instance matrixLaw_isProbability (k d : ℕ) : IsProbabilityMeasure (matrixLaw k d) := by
  unfold matrixLaw
  infer_instance

private lemma rowLaw_absolutelyContinuous (d : ℕ) : rowLaw d ≪ volume := by
  induction d with
  | zero =>
    rw [rowLaw, Measure.pi_of_empty, Measure.volume_pi_eq_dirac]
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hg : MeasurePreserving e (rowLaw (d + 1)) ((gaussianReal 0 1).prod (rowLaw d)) :=
      measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) 0
    have hv : MeasurePreserving e volume
        ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hac := (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih
    intro s hs
    have hpre : (volume : Measure (ℝ × (Fin d → ℝ))) (e.symm ⁻¹' s) = 0 := by
      change ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) (e.symm ⁻¹' s) = 0
      rwa [← e.symm.map_apply, hv.symm.map_eq]
    rw [← hg.symm.map_eq, e.symm.map_apply]
    exact hac hpre

private lemma gram_det_ne_zero_iff_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (v : ι → Fin d → ℝ) :
    (Matrix.of v * (Matrix.of v).transpose).det ≠ 0 ↔ LinearIndependent ℝ v := by
  let A := Matrix.of v
  have hker : LinearMap.ker (A * A.transpose).mulVecLin = LinearMap.ker A.transpose.mulVecLin := by
    simpa only [Matrix.transpose_transpose] using Matrix.ker_mulVecLin_transpose_mul_self A.transpose
  change (A * A.transpose).det ≠ 0 ↔ LinearIndependent ℝ A.transpose.col
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff]
  simp_rw [← Matrix.mulVec_injective_iff]
  change Function.Injective (A * A.transpose).mulVecLin ↔ Function.Injective A.transpose.mulVecLin
  simp only [← LinearMap.ker_eq_bot, hker]

private lemma measurableSet_gram_ne_zero {k d : ℕ} :
    MeasurableSet {x : Fin k → Fin d → ℝ |
      (Matrix.of x * (Matrix.of x).transpose).det ≠ 0} := by
  have hm : Measurable (fun x : Fin k → Fin d → ℝ =>
      (Matrix.of x * (Matrix.of x).transpose).det) := by
    refine measurable_matrix_det _ fun r s => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.measurable_sum _ fun b _ => (by fun_prop)
  exact ((measurableSet_singleton 0).preimage hm).compl

private lemma ae_rows_independent (k d : ℕ) (hkd : k ≤ d) :
    ∀ᵐ x ∂matrixLaw k d, LinearIndependent ℝ x := by
  induction k with
  | zero => exact ae_of_all _ fun _ => linearIndependent_empty_type
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin d → ℝ) 0
    have hmp : MeasurePreserving e (matrixLaw (k + 1) d) ((rowLaw d).prod (matrixLaw k d)) :=
      measurePreserving_piFinSuccAbove (fun _ => rowLaw d) 0
    have hmeas : MeasurableSet {p | LinearIndependent ℝ (e.symm p)} := by
      simp_rw [← gram_det_ne_zero_iff_linearIndependent]
      exact measurableSet_gram_ne_zero.preimage e.symm.measurable
    have hm : MeasurableSet {x : Fin (k + 1) → Fin d → ℝ | LinearIndependent ℝ x} := by
      simpa only [← gram_det_ne_zero_iff_linearIndependent] using
        (measurableSet_gram_ne_zero (k := k + 1) (d := d))
    rw [← hmp.symm.map_eq, ae_map_iff e.symm.measurable.aemeasurable hm]
    apply (Measure.ae_prod_iff_ae_ae hmeas).2
    apply (Measure.ae_ae_comm (p := fun r rest => LinearIndependent ℝ (e.symm (r, rest))) hmeas).2
    filter_upwards [ih (by omega)] with rest hrest
    let W := Submodule.span ℝ (Set.range rest)
    have hW : W ≠ ⊤ := by
      intro heq
      have h := finrank_range_le_card (R := ℝ) rest
      change Module.finrank ℝ W ≤ _ at h
      rw [heq, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h
      omega
    have hr : ∀ᵐ r ∂rowLaw d, r ∉ W := by
      rw [ae_iff]
      rw [show {a | ¬ a ∉ W} = (W : Set (Fin d → ℝ)) by ext a; simp]
      exact rowLaw_absolutelyContinuous d (Measure.addHaar_submodule volume W hW)
    filter_upwards [hr] with r hr'
    rw [linearIndependent_finSucc]
    let y := Fin.cons (α := fun _ : Fin (k + 1) => Fin d → ℝ) r rest
    change LinearIndependent ℝ (Fin.tail y) ∧ y 0 ∉ Submodule.span ℝ (Set.range (Fin.tail y))
    simpa [y, W] using And.intro hrest hr'

private lemma ae_det_ne_zero (k d : ℕ) (hkd : k ≤ d) :
    ∀ᵐ x ∂matrixLaw k d, (Matrix.of x * (Matrix.of x).transpose).det ≠ 0 := by
  simpa only [gram_det_ne_zero_iff_linearIndependent] using ae_rows_independent k d hkd

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable abbrev euc {d : ℕ} (x : Fin d → ℝ) : Euc d := WithLp.toLp 2 x

private lemma measurable_euc {d : ℕ} : Measurable (euc (d := d)) := by
  change Measurable (WithLp.toLp 2)
  fun_prop

private lemma euc_rowLaw (d : ℕ) : (rowLaw d).map euc = stdGaussian (Euc d) :=
  map_pi_eq_stdGaussian

private lemma projected_gaussian {d : ℕ} (W : Submodule ℝ (Euc d)) :
    (stdGaussian (Euc d)).map W.orthogonalProjectionOnto = stdGaussian W := by
  have hm : Measurable W.orthogonalProjectionOnto := W.orthogonalProjectionOnto.continuous.measurable
  let _ : IsProbabilityMeasure ((stdGaussian (Euc d)).map W.orthogonalProjectionOnto) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_charFun
  ext1 t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  change (∫ x, Complex.exp (↑(⟪W.orthogonalProjectionOnto x, t⟫) * Complex.I)
    ∂stdGaussian (Euc d)) = _
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  change charFun (stdGaussian (Euc d)) (t : Euc d) = _
  rw [charFun_stdGaussian, charFun_stdGaussian]
  rfl

private noncomputable def squareLength {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i, (x i) ^ 2

private lemma measurable_squareLength {d : ℕ} : Measurable (squareLength (d := d)) := by
  unfold squareLength
  fun_prop

private lemma measurable_column_squareLength {k d : ℕ} (j : Fin k) :
    Measurable (fun x : Fin k → Fin d → ℝ => squareLength (fun i => pseudoEntry i j x)) :=
  measurable_squareLength.comp (measurable_pi_lambda _ fun i => measurable_pseudoEntry i j)

private lemma norm_euc_sq {d : ℕ} (x : Fin d → ℝ) : ‖euc x‖ ^ 2 = squareLength x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private lemma projected_radial_lintegral {d n : ℕ} (W : Submodule ℝ (Euc d))
    (hW : Module.finrank ℝ W = n) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r, F ((‖W.orthogonalProjectionOnto (euc r)‖ ^ 2)⁻¹) ∂rowLaw d) =
      ∫⁻ z, F (squareLength z)⁻¹ ∂rowLaw n := by
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  have he : (rowLaw n).map (fun r => ∑ i, r i • b i) = stdGaussian W :=
    (stdGaussian_eq_map_pi_orthonormalBasis b).symm
  have hnorm (r : Fin n → ℝ) : ‖∑ i, r i • b i‖ ^ 2 = squareLength r := by
    rw [← b.equiv_apply_euclideanSpace (euc r)]
    let L := (EuclideanSpace.basisFun (Fin n) ℝ).equiv b (Equiv.refl _)
    exact (congrArg (fun y : ℝ => y ^ 2) (L.norm_map (euc r))).trans (norm_euc_sq r)
  calc
    _ = ∫⁻ w, F ((‖w‖ ^ 2)⁻¹) ∂stdGaussian W := by
      rw [← projected_gaussian W, ← euc_rowLaw, Measure.map_map
        W.orthogonalProjectionOnto.continuous.measurable measurable_euc,
        lintegral_map (by fun_prop)
          (W.orthogonalProjectionOnto.continuous.measurable.comp measurable_euc)]
      rfl
    _ = _ := by
      rw [← he, lintegral_map (by fun_prop) (by fun_prop)]
      simp_rw [hnorm]

private lemma column_square_of_projection {k d : ℕ} (x : Fin (k + 1) → Fin d → ℝ)
    (j : Fin (k + 1)) (hdet : (Matrix.of x * (Matrix.of x).transpose).det ≠ 0) :
    squareLength (fun i => pseudoEntry i j x) =
      (‖(Submodule.span ℝ (Set.range (fun a => euc (x (j.succAbove a)))))ᗮ.orthogonalProjectionOnto
        (euc (x j))‖ ^ 2)⁻¹ := by
  let R := Matrix.of x
  let G := R * R.transpose
  let c : Fin (k + 1) → ℝ := fun a => G⁻¹ a j
  let v : Fin (k + 1) → Euc d := fun a => euc (x a)
  let W := Submodule.span ℝ (Set.range (v ∘ j.succAbove))
  let P := Wᗮ.orthogonalProjectionOnto
  let u := euc (fun i => pseudoEntry i j x)
  have hu : u = ∑ a, c a • v a := by
    change WithLp.toLp 2 (fun i => pseudoEntry i j x) = _
    rw [← WithLp.toLp_sum]
    congr 1
    ext i
    simp [pseudoEntry, R, G, c, v, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  have hright : R * (R.transpose * G⁻¹) = 1 := by
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdet)
  have hinner (a : Fin (k + 1)) : ⟪v a, u⟫ = (1 : Matrix _ _ ℝ) a j := by
    rw [← hright, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
    simp [dotProduct, u, v, R, G, pseudoEntry, mul_comm]
  have huW : u ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, rfl⟩ := hw
      change ⟪v (j.succAbove a), u⟫ = 0
      rw [hinner, Matrix.one_apply_ne (Fin.succAbove_ne _ _)]
    | zero => simp
    | add _ _ _ _ hy hz => simp [inner_add_left, hy, hz]
    | smul a y _ hy => simp [inner_smul_left, hy]
  have hPu : P u = c j • P (v j) := by
    rw [hu, map_sum]
    simp only [map_smul]
    apply Finset.sum_eq_single j
    · intro a _ ha
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      have hm : v (j.succAbove b) ∈ W := Submodule.subset_span ⟨b, rfl⟩
      change c (j.succAbove b) • Wᗮ.orthogonalProjectionOnto (v (j.succAbove b)) = 0
      rw [Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hm, smul_zero]
    · simp
  have hnorm : c j * ‖P (v j)‖ ^ 2 = 1 := by
    calc
      _ = ⟪P (v j), P u⟫ := by rw [hPu, real_inner_smul_right, real_inner_self_eq_norm_sq]
      _ = ⟪v j, u⟫ := by
        change ⟪Wᗮ.orthogonalProjectionOnto (v j), Wᗮ.orthogonalProjectionOnto u⟫ = _
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
        congr 1
        exact congrArg Subtype.val (Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, huW⟩)
      _ = 1 := by simpa using hinner j
  have hc : c j = (‖P (v j)‖ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hnorm
  have hnormu : ‖u‖ = ‖P u‖ := by
    change ‖u‖ = ‖Wᗮ.orthogonalProjectionOnto u‖
    rw [Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, huW⟩]
    rfl
  change squareLength (fun i => pseudoEntry i j x) = (‖P (v j)‖ ^ 2)⁻¹
  rw [← norm_euc_sq, show euc (fun i => pseudoEntry i j x) = u from rfl, hnormu, hPu,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc
    _ = c j * (c j * ‖P (v j)‖ ^ 2) := by ring
    _ = _ := by rw [hnorm, mul_one, hc]


set_option maxHeartbeats 800000 in
private lemma column_radial_lintegral {k d : ℕ} (hkd : k + 1 ≤ d) (j : Fin (k + 1))
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (squareLength (fun i => pseudoEntry i j x)) ∂matrixLaw (k + 1) d) =
      ∫⁻ z, F (squareLength z)⁻¹ ∂rowLaw (d - k) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin d → ℝ) j
  have hmp : MeasurePreserving e (matrixLaw (k + 1) d) ((rowLaw d).prod (matrixLaw k d)) :=
    measurePreserving_piFinSuccAbove (fun _ => rowLaw d) j
  have hgood : ∀ᵐ p ∂(rowLaw d).prod (matrixLaw k d),
      (Matrix.of (e.symm p) * (Matrix.of (e.symm p)).transpose).det ≠ 0 :=
    hmp.symm.quasiMeasurePreserving.ae (ae_det_ne_zero (k + 1) d hkd)
  have hgood' : ∀ᵐ rest ∂matrixLaw k d, ∀ᵐ r ∂rowLaw d,
      (Matrix.of (e.symm (r, rest)) * (Matrix.of (e.symm (r, rest))).transpose).det ≠ 0 :=
    Measure.ae_ae_of_ae_prod (p := fun p =>
      (Matrix.of (e.symm p.swap) * (Matrix.of (e.symm p.swap)).transpose).det ≠ 0)
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hgood)
  let f := fun x : Fin (k + 1) → Fin d → ℝ => F (squareLength (fun i => pseudoEntry i j x))
  have hf : Measurable f := hF.comp (measurable_column_squareLength j)
  change (∫⁻ x, f x ∂matrixLaw (k + 1) d) = _
  calc
    _ = ∫⁻ p, f (e.symm p) ∂(rowLaw d).prod (matrixLaw k d) := by
      rw [← hmp.symm.map_eq, lintegral_map hf e.symm.measurable]
    _ = ∫⁻ rest, ∫⁻ r, f (e.symm (r, rest)) ∂rowLaw d ∂matrixLaw k d :=
      lintegral_prod_symm' _ (hf.comp e.symm.measurable)
    _ = _ := by
      trans ∫⁻ (rest : Fin k → Fin d → ℝ), (∫⁻ z, F (squareLength z)⁻¹ ∂rowLaw (d - k))
        ∂matrixLaw k d
      · apply lintegral_congr_ae
        filter_upwards [hgood', ae_rows_independent k d (by omega)] with rest hrest hli
        let W := Submodule.span ℝ (Set.range (fun a => euc (rest a)))
        have hW : Module.finrank ℝ W = k := by
          let L := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
          have h : LinearIndependent ℝ (fun a : Fin k => euc (rest a)) := by
            change LinearIndependent ℝ (L.toLinearMap ∘ rest)
            exact hli.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
          calc Module.finrank ℝ W = Fintype.card (Fin k) := finrank_span_eq_card h
            _ = k := Fintype.card_fin k
        have hW' : Module.finrank ℝ Wᗮ = d - k := by
          have h := W.finrank_add_finrank_orthogonal
          rw [hW, finrank_euclideanSpace_fin] at h
          omega
        rw [← projected_radial_lintegral Wᗮ hW' F hF]
        apply lintegral_congr_ae
        filter_upwards [hrest] with r hr
        change F (squareLength (fun i => pseudoEntry i j (e.symm (r, rest)))) = _
        rw [column_square_of_projection _ j hr]
        have hrow : e.symm (r, rest) j = r :=
          Fin.insertNth_apply_same (α := fun _ => Fin d → ℝ) j r rest
        have hrows : (fun a => euc (e.symm (r, rest) (j.succAbove a))) =
            fun a => euc (rest a) := by
          funext a
          exact congrArg euc (Fin.insertNth_apply_succAbove (α := fun _ => Fin d → ℝ) j r rest a)
        rw [hrows, hrow]
      · simp


private lemma squareLength_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ squareLength x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma ae_squareLength_pos (n : ℕ) (hn : 0 < n) :
    ∀ᵐ x ∂rowLaw n, 0 < squareLength x := by
  let i : Fin n := ⟨0, hn⟩
  have hm : MeasurePreserving (fun x : Fin n → ℝ => x i) (rowLaw n) (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  have h : ∀ᵐ y ∂gaussianReal 0 1, y ≠ 0 := by
    rw [ae_iff]
    rw [show {a : ℝ | ¬ a ≠ 0} = {0} by ext a; simp]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero
      (measure_singleton (0 : ℝ) : volume {(0 : ℝ)} = 0)
  filter_upwards [hm.quasiMeasurePreserving.ae h] with x hx
  exact (sq_pos_of_ne_zero hx).trans_le
    (Finset.single_le_sum (f := fun a => x a ^ 2) (fun a _ => sq_nonneg (x a)) (Finset.mem_univ i))

private lemma integrable_exp_neg_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {S : α → ℝ} (hS : Measurable S) (hS₀ : ∀ x, 0 ≤ S x)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x => Real.exp (-t * S x)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hS₀ x))

-- The one-dimensional squared Gaussian transform uses the Gaussian integral as in
-- `proofs/itp-gaussian-interference-channel.R1.H1.lean` (carterleffen).
private lemma gaussian_square_laplace {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, Real.exp (-t * x ^ 2) ∂gaussianReal 0 1) = (1 + 2 * t) ^ (-(1 / 2 : ℝ)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfun : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (-t * x ^ 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t + 1 / 2) * x ^ 2) := by
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  have hpos : 0 < 1 + 2 * t := by positivity
  have hdiv : Real.pi / (t + 1 / 2) = 2 * Real.pi / (1 + 2 * t) := by
    field_simp
    ring
  rw [hfun, integral_const_mul, integral_gaussian, hdiv, Real.sqrt_div (by positivity),
    Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  have hπ : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp

private lemma row_square_laplace (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-t * squareLength x)) ∂rowLaw n) =
      ENNReal.ofReal ((1 + 2 * t) ^ (-(n : ℝ) / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_mul measurable_squareLength squareLength_nonneg ht)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  congr 1
  simp_rw [squareLength, Finset.mul_sum, Real.exp_sum,
    integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (x : ℝ) => Real.exp (-t * x ^ 2)),
    gaussian_square_laplace ht, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + 2 * t)]
  congr 1
  ring

private lemma gamma_lintegral_scale {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-s * t))) =
      ENNReal.ofReal (Real.Gamma a * (s⁻¹ ^ a)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-s * t)) (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < a - 1) zero_lt_one hs
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    have H := integral_rpow_mul_exp_neg_mul_rpow (p := 1) zero_lt_one
      (by linarith : -1 < a - 1) hs
    simpa [sub_add_cancel, Real.rpow_neg_eq_inv_rpow, mul_comm] using H
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le

-- The negative moments of a squared Gaussian radius follow by the Gamma integral and Tonelli.
private lemma radial_negative_moment (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (Real.Gamma a) * (∫⁻ x, ENNReal.ofReal ((squareLength x)⁻¹ ^ a) ∂rowLaw n) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * (1 + 2 * t) ^ (-(n : ℝ) / 2)) := by
  let f (z : Fin n → ℝ) (t : ℝ) :=
    ENNReal.ofReal (t ^ (a - 1)) * ENNReal.ofReal (Real.exp (-t * squareLength z))
  calc
    _ = ∫⁻ z, (∫⁻ t in Set.Ioi (0 : ℝ), f z t) ∂rowLaw n := by
      have hm : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal ((squareLength z)⁻¹ ^ a)) :=
        ENNReal.measurable_ofReal.comp (measurable_squareLength.inv.pow_const a)
      rw [← lintegral_const_mul _ hm]
      apply lintegral_congr_ae
      filter_upwards [ae_squareLength_pos n hn] with z hz
      rw [← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos ha).le, ← gamma_lintegral_scale ha hz]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only [f]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
      congr 3
      ring
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), (∫⁻ z, f z t ∂rowLaw n) := by
      apply lintegral_lintegral_swap
      show AEMeasurable (fun p : (Fin n → ℝ) × ℝ => f p.1 p.2) _
      exact ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const (a - 1))).mul
        (ENNReal.measurable_ofReal.comp
          (measurable_snd.neg.mul (measurable_squareLength.comp measurable_fst)).exp)).aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 ≤ t := ht.le
      simp only [f]
      have hm : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (Real.exp (-t * squareLength z))) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_squareLength).exp)
      rw [lintegral_const_mul _ hm, row_square_laplace n ht',
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht' _)]

private lemma radial_kernel_integrable_iff (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 + 2 * t) ^ (-(n : ℝ) / 2))
      (Set.Ioi 0) ↔ a < (n : ℝ) / 2 := by
  let b : ℝ := -(n : ℝ) / 2
  let f (t : ℝ) := t ^ (a - 1) * (1 + 2 * t) ^ b
  let g (t : ℝ) := t ^ (a - 1 + b)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hb : b ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num)
  have hf₀ (t : ℝ) (ht : 0 < t) : 0 ≤ f t := by unfold f; positivity
  have hcompare (t : ℝ) (ht : 1 < t) :
      (3 : ℝ) ^ b * g t ≤ f t ∧ f t ≤ g t := by
    have ht₀ : 0 < t := by linarith
    have h₁ : 0 < 1 + 2 * t := by positivity
    have h₂ : (1 + 2 * t) ^ b ≤ t ^ b :=
      Real.rpow_le_rpow_of_nonpos ht₀ (by linarith) hb
    have h₃ : (3 * t) ^ b ≤ (1 + 2 * t) ^ b :=
      Real.rpow_le_rpow_of_nonpos h₁ (by linarith) hb
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) ht₀.le] at h₃
    unfold f g
    rw [Real.rpow_add ht₀, mul_left_comm ((3 : ℝ) ^ b)]
    exact ⟨mul_le_mul_of_nonneg_left h₃ (by positivity),
      mul_le_mul_of_nonneg_left h₂ (by positivity)⟩
  have hnear : IntegrableOn f (Set.Ioc 0 1) := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (a - 1)) (Set.Ioc 0 1) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr <|
        (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine hi.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht₀ : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ t ht₀)]
    have hle : (1 + 2 * t) ^ b ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
        (show 1 ≤ 1 + 2 * t by linarith) hb
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht₀.le _) hle
  have htail : IntegrableOn f (Set.Ioi 1) ↔ IntegrableOn g (Set.Ioi 1) := by
    constructor
    · intro hi
      have h3 : 0 < (3 : ℝ) ^ b := by positivity
      have hi' : IntegrableOn (fun t => (3 : ℝ) ^ b * g t) (Set.Ioi 1) := by
        refine hi.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht₀ : 0 < t := lt_trans zero_lt_one ht
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3.le (Real.rpow_nonneg ht₀.le _))]
        exact (hcompare t ht).1
      change Integrable (fun t => g t) (volume.restrict (Set.Ioi 1))
      simpa only [← mul_assoc, inv_mul_cancel₀ h3.ne', one_mul] using hi'.const_mul ((3 : ℝ) ^ b)⁻¹
    · intro hi
      refine hi.mono' hf.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ t (lt_trans zero_lt_one ht))]
      exact (hcompare t ht).2
  change IntegrableOn f (Set.Ioi 0) ↔ _
  have hsplit : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor <;> intro h
    · exact h.elim And.left (lt_trans zero_lt_one)
    · rcases le_or_gt t 1 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr h'
  rw [← hsplit, integrableOn_union, and_iff_right hnear, htail]
  change IntegrableOn (fun t : ℝ => t ^ (a - 1 + b)) (Set.Ioi 1) ↔ _
  rw [integrableOn_Ioi_rpow_iff zero_lt_one]
  dsimp [b]
  constructor <;> intro h <;> linarith

private lemma radial_moment_finite_iff (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    (∫⁻ z, ENNReal.ofReal ((squareLength z)⁻¹ ^ a) ∂rowLaw n) ≠ ⊤ ↔ a < (n : ℝ) / 2 := by
  have h₀ : ENNReal.ofReal (Real.Gamma a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos ha)).ne'
  rw [← radial_kernel_integrable_iff n ha]
  unfold IntegrableOn
  rw [← lintegral_ofReal_ne_top_iff_integrable,
    ← radial_negative_moment n hn ha]
  · simp [ne_eq, ENNReal.mul_eq_top, h₀, ENNReal.ofReal_ne_top]
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0 < t := ht
    positivity

private lemma radial_second_moment (n : ℕ) (hn : 2 ≤ n) :
    (∫⁻ z, ENNReal.ofReal (squareLength z)⁻¹ ∂rowLaw n) =
      if n = 2 then ⊤ else ENNReal.ofReal ((n : ℝ) - 2)⁻¹ := by
  by_cases hn' : n = 2
  · rw [if_pos hn']
    by_contra h
    have H := (radial_moment_finite_iff n (by omega) zero_lt_one).mp (by simpa using h)
    norm_num [hn'] at H
  rw [if_neg hn']
  let b : ℝ := -(n : ℝ) / 2
  have hb : b < -1 := by
    have H : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    dsimp [b]
    linarith
  have heq : (∫⁻ z, ENNReal.ofReal (squareLength z)⁻¹ ∂rowLaw n) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 2 * t) ^ b) := by
    simpa [b] using radial_negative_moment n (by omega) zero_lt_one
  rw [heq]
  have himage : (fun t : ℝ => 1 + 2 * t) '' Set.Ioi 0 = Set.Ioi 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      change 0 < t at ht
      change 1 < 1 + 2 * t
      linarith
    · intro hx
      change 1 < x at hx
      exact ⟨(x - 1) / 2, by show 0 < (x - 1) / 2; linarith, by ring⟩
  have hder (t : ℝ) (_ : t ∈ Set.Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun t : ℝ => 1 + 2 * t) 2 (Set.Ioi 0) t := by
    simpa using ((hasDerivAt_id t).const_mul 2 |>.const_add 1).hasDerivWithinAt
  have hp := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder
    (fun x _ y _ hxy => by dsimp at hxy; linarith) (fun u => ENNReal.ofReal (u ^ b))
  rw [himage] at hp
  simp only [abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat] at hp
  rw [lintegral_const_mul _ (by fun_prop)] at hp
  have hpos : (0 : ℝ≥0∞) < 2 := by norm_num
  have hh : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 2 * t) ^ b)) =
      (2 : ℝ≥0∞)⁻¹ * (∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ b)) := by
    rw [hp, ← mul_assoc, ENNReal.inv_mul_cancel hpos.ne' (by norm_num), one_mul]
  rw [hh, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hb zero_lt_one),
    integral_Ioi_rpow_of_lt hb zero_lt_one, Real.one_rpow]
  · rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hb' : b + 1 ≠ 0 := by linarith
    have hn'' : (n : ℝ) - 2 ≠ 0 := by dsimp [b] at hb; linarith
    field_simp [hb', hn'']
    dsimp [b]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact Real.rpow_nonneg (le_trans zero_le_one hu.le) _

private lemma columnPerm_preserving {k d : ℕ} (e : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun (x : Fin k → Fin d → ℝ) a i => x a (e i))
      (matrixLaw k d) (matrixLaw k d) := by
  have h : MeasurePreserving (fun (r : Fin d → ℝ) i => r (e i)) (rowLaw d) (rowLaw d) := by
    have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e.symm) =
        (fun (r : Fin d → ℝ) i => r (e i)) := by
      funext r i
      simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm]
      rfl
    rw [← he]
    exact measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) e.symm
  exact measurePreserving_pi (fun _ : Fin k => rowLaw d) (fun _ => rowLaw d) fun _ => h

private lemma pseudoEntry_columnPerm {k d : ℕ} (e : Equiv.Perm (Fin d))
    (x : Fin k → Fin d → ℝ) (i : Fin d) (j : Fin k) :
    pseudoEntry i j (fun a l => x a (e l)) = pseudoEntry (e i) j x := by
  let R := Matrix.of x
  let T := Matrix.of (fun a l => x a (e l))
  have hGram : T * T.transpose = R * R.transpose := by
    ext a b
    change (∑ l, x a (e l) * x b (e l)) = ∑ l, x a l * x b l
    exact Equiv.sum_comp e (fun l => x a l * x b l)
  change (T.transpose * (T * T.transpose)⁻¹) i j = (R.transpose * (R * R.transpose)⁻¹) (e i) j
  rw [hGram]
  rfl

private lemma entry_maps_eq {k d : ℕ} (i l : Fin d) (j : Fin k) :
    (matrixLaw k d).map (pseudoEntry i j) = (matrixLaw k d).map (pseudoEntry l j) := by
  let e := Equiv.swap i l
  let T := fun (x : Fin k → Fin d → ℝ) a b => x a (e b)
  have hT : MeasurePreserving T (matrixLaw k d) (matrixLaw k d) := columnPerm_preserving e
  calc
    _ = ((matrixLaw k d).map T).map (pseudoEntry i j) := by rw [hT.map_eq]
    _ = _ := by
      rw [Measure.map_map (measurable_pseudoEntry i j) hT.measurable]
      congr 1
      funext x
      simp only [T, Function.comp_apply, pseudoEntry_columnPerm, e, Equiv.swap_apply_left]

private lemma entry_mean_zero {k d : ℕ} (i : Fin d) (j : Fin k) :
    (∫ x, pseudoEntry i j x ∂matrixLaw k d) = 0 := by
  have hone : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa using (gaussianReal_map_neg (μ := 0) (v := 1))⟩
  have hrow : MeasurePreserving (fun r : Fin d → ℝ => -r) (rowLaw d) (rowLaw d) :=
    measurePreserving_pi _ _ fun _ => hone
  have hmat : MeasurePreserving (fun x : Fin k → Fin d → ℝ => -x) (matrixLaw k d) (matrixLaw k d) :=
    measurePreserving_pi (fun _ : Fin k => rowLaw d) (fun _ => rowLaw d) fun _ => hrow
  have hodd (x : Fin k → Fin d → ℝ) : pseudoEntry i j (-x) = -pseudoEntry i j x := by
    have hx : Matrix.of (-x) = -(Matrix.of x) := rfl
    unfold pseudoEntry
    dsimp only
    simp only [hx, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_apply]
  have H := integral_map (μ := matrixLaw k d) hmat.measurable.aemeasurable
    (measurable_pseudoEntry i j).aestronglyMeasurable
  rw [hmat.map_eq] at H
  simp_rw [hodd, integral_neg] at H
  linarith

private lemma entry_integrable {k d : ℕ} (hkd : k + 1 < d) (i : Fin d) (j : Fin (k + 1)) :
    Integrable (pseudoEntry i j) (matrixLaw (k + 1) d) := by
  let f (x : Fin (k + 1) → Fin d → ℝ) := Real.sqrt (squareLength (fun l => pseudoEntry l j x))
  have hf : Measurable f := (measurable_column_squareLength j).sqrt
  have hi : Integrable f (matrixLaw (k + 1) d) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
      (ae_of_all _ fun _ => Real.sqrt_nonneg _)).mp
    unfold f
    rw [column_radial_lintegral hkd.le j (fun s => ENNReal.ofReal (Real.sqrt s)) (by fun_prop)]
    simp_rw [Real.sqrt_eq_rpow]
    apply (radial_moment_finite_iff (d - k) (by omega) (by norm_num : (0 : ℝ) < 1 / 2)).mpr
    have H : (2 : ℝ) ≤ (d - k : ℕ) := by exact_mod_cast (show 2 ≤ d - k by omega)
    linarith
  refine hi.mono' (measurable_pseudoEntry i j).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun l => pseudoEntry l j x ^ 2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ i))

private lemma squareLength_pow_le {d n : ℕ} (hn : 0 < n) (x : Fin d → ℝ) :
    squareLength x ^ n ≤ (d : ℝ) ^ (n - 1) * ∑ i, x i ^ (2 * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa [squareLength, pow_mul] using
    pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun i => x i ^ 2)
      (fun i _ => sq_nonneg (x i)) m

private lemma entry_not_gaussian {k d : ℕ} (hkd : k + 1 < d) (i : Fin d) (j : Fin (k + 1)) :
    ∀ (m : ℝ) (v : ℝ≥0), (matrixLaw (k + 1) d).map (pseudoEntry i j) ≠ gaussianReal m v := by
  intro m v h
  let n := d - k
  have hn : 0 < n := by dsimp [n]; omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hgauss : Integrable (fun y : ℝ => y ^ (2 * n)) (gaussianReal m v) := by
    apply integrable_pow_of_mem_interior_integrableExpSet (X := fun y : ℝ => y)
    rw [integrableExpSet_fun_id_gaussianReal, interior_univ]
    trivial
  have hl (l : Fin d) : Integrable (fun x => pseudoEntry l j x ^ (2 * n)) (matrixLaw (k + 1) d) := by
    have he := (entry_maps_eq l i j).trans h
    exact (he ▸ hgauss).comp_measurable (measurable_pseudoEntry l j)
  have hsum : Integrable (fun x : Fin (k + 1) → Fin d → ℝ =>
      ∑ l : Fin d, pseudoEntry l j x ^ (2 * n)) (matrixLaw (k + 1) d) :=
    integrable_finsetSum _ (fun l _ => hl l)
  have hfin : Integrable (fun x : Fin (k + 1) → Fin d → ℝ =>
      squareLength (fun l => pseudoEntry l j x) ^ n) (matrixLaw (k + 1) d) := by
    have hm : Measurable (fun x : Fin (k + 1) → Fin d → ℝ =>
        squareLength (fun l => pseudoEntry l j x) ^ n) :=
      (measurable_column_squareLength j).pow_const n
    refine (hsum.const_mul ((d : ℝ) ^ (n - 1))).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (squareLength_nonneg _) _)]
    exact squareLength_pow_le hn _
  have H := (lintegral_ofReal_ne_top_iff_integrable hfin.aestronglyMeasurable
    (ae_of_all _ fun _ => pow_nonneg (squareLength_nonneg _) n)).mpr hfin
  rw [column_radial_lintegral hkd.le j (fun s => ENNReal.ofReal (s ^ n)) (by fun_prop)] at H
  have hlt := (radial_moment_finite_iff n hn hn').mp (by simpa only [Real.rpow_natCast] using H)
  linarith

private lemma entry_lintegral_eq {k d : ℕ} (i l : Fin d) (j : Fin k)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (pseudoEntry i j x) ∂matrixLaw k d) =
      ∫⁻ x, f (pseudoEntry l j x) ∂matrixLaw k d := by
  calc
    _ = ∫⁻ t, f t ∂(matrixLaw k d).map (pseudoEntry i j) :=
      (lintegral_map hf (measurable_pseudoEntry i j)).symm
    _ = ∫⁻ t, f t ∂(matrixLaw k d).map (pseudoEntry l j) := by rw [entry_maps_eq i l j]
    _ = _ := lintegral_map hf (measurable_pseudoEntry l j)

private lemma entry_evariance {k d : ℕ} (hkd : k + 1 < d) (i : Fin d) (j : Fin (k + 1)) :
    evariance (pseudoEntry i j) (matrixLaw (k + 1) d) =
      if d = (k + 1) + 1 then ⊤ else ENNReal.ofReal (1 / ((d : ℝ) * (d - (k + 1 : ℕ) - 1))) := by
  rw [evariance_eq_lintegral_ofReal, entry_mean_zero]
  simp only [sub_zero]
  have hs := column_radial_lintegral hkd.le j ENNReal.ofReal ENNReal.measurable_ofReal
  have hsum (x : Fin (k + 1) → Fin d → ℝ) :
      ENNReal.ofReal (squareLength (fun l => pseudoEntry l j x)) =
        ∑ l : Fin d, ENNReal.ofReal (pseudoEntry l j x ^ 2) :=
    ENNReal.ofReal_sum_of_nonneg fun l _ => sq_nonneg _
  simp_rw [hsum] at hs
  have hm (l : Fin d) : Measurable (fun x : Fin (k + 1) → Fin d → ℝ =>
      ENNReal.ofReal (pseudoEntry l j x ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_pseudoEntry l j).pow_const 2)
  rw [lintegral_finsetSum _ (fun l _ => hm l)] at hs
  simp_rw [entry_lintegral_eq _ i j (fun t => ENNReal.ofReal (t ^ 2)) (by fun_prop)] at hs
  have hmul : (d : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal (pseudoEntry i j x ^ 2) ∂matrixLaw (k + 1) d) =
      ∫⁻ z, ENNReal.ofReal (squareLength z)⁻¹ ∂rowLaw (d - k) := by
    simpa [nsmul_eq_mul] using hs
  have hdpos : 0 < d := by omega
  have hd₀ : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hdpos.ne'
  calc
    _ = (d : ℝ≥0∞)⁻¹ * (∫⁻ z, ENNReal.ofReal (squareLength z)⁻¹ ∂rowLaw (d - k)) := by
      rw [← hmul, ENNReal.inv_mul_cancel_left hd₀ (ENNReal.natCast_ne_top d)]
    _ = _ := by
      rw [radial_second_moment _ (by omega)]
      by_cases h : d = k + 1 + 1
      · rw [if_pos h, if_pos (by omega), ENNReal.mul_top]
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d)
      · rw [if_neg h, if_neg (by omega)]
        have hd : (0 : ℝ) < d := by exact_mod_cast hdpos
        rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_inv_of_pos hd,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Nat.cast_sub (show k ≤ d by omega), Nat.cast_add, Nat.cast_one, one_div, mul_inv]
        ring_nf

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_116279.main := by
  intro k d hk hkd
  cases k with
  | zero => omega
  | succ k =>
    exact ⟨ae_det_ne_zero (k + 1) d hkd.le, fun i j =>
      ⟨measurable_pseudoEntry i j, entry_not_gaussian hkd i j, entry_integrable hkd i j,
        entry_mean_zero i j, entry_evariance hkd i j⟩⟩
