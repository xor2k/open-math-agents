import OMAStatements.S_mo_269642

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace OMA_mo_269642

open OMA.S_mo_269642

noncomputable section

local instance (m n : ℕ) : MeasurableSpace (Block m n) :=
  inferInstanceAs (MeasurableSpace (Fin m → Fin n → ℝ))

private def flatten {m n : ℕ} (X : Block m n) (p : Fin m × Fin n) : ℝ :=
  X p.1 p.2

private def unvectorize {m n : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin n)) : Block m n :=
  fun i j => x (i,j)

private lemma measurable_flatten {m n : ℕ} : Measurable (flatten (m := m) (n := n)) := by
  apply measurable_pi_lambda
  intro p
  exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

private lemma measurable_vectorize {m n : ℕ} : Measurable (vectorize (m := m) (n := n)) :=
  (WithLp.measurable_toLp 2 _).comp measurable_flatten

private lemma measurable_unvectorize {m n : ℕ} : Measurable (unvectorize (m := m) (n := n)) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (measurable_pi_apply (i,j)).comp (WithLp.measurable_ofLp 2 _)

private lemma flatten_independent (m n : ℕ) (v : ℝ) :
    (independentLaw m n v).map flatten =
      Measure.pi (fun _ : Fin m × Fin n => gaussianReal 0 v.toNNReal) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (μ := independentLaw m n v) measurable_flatten
    (MeasurableSet.pi Set.countable_univ fun p _ => hs p)]
  have he : flatten ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin m => Set.univ.pi (fun j : Fin n => s (i,j))) := by
    ext X
    change (∀ p : Fin m × Fin n, p ∈ Set.univ → X p.1 p.2 ∈ s p) ↔
      (∀ i : Fin m, i ∈ Set.univ → ∀ j : Fin n, j ∈ Set.univ → X i j ∈ s (i,j))
    exact ⟨fun h i _ j _ => h (i,j) (Set.mem_univ _),
      fun h p _ => h p.1 (Set.mem_univ _) p.2 (Set.mem_univ _)⟩
  rw [he]
  change Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin n => gaussianReal 0 v.toNNReal))
    (Set.univ.pi fun i => Set.univ.pi fun j => s (i,j)) = _
  simp_rw [Measure.pi_pi, Fintype.prod_prod_type]

private lemma iid_gaussian (m n : ℕ) (v : ℝ) :
    IsGaussian ((independentLaw m n v).map vectorize) := by
  let c : ℝ := Real.sqrt v.toNNReal
  let E := EuclideanSpace ℝ (Fin m × Fin n)
  have hc : NNReal.mk (c ^ 2) (sq_nonneg c) = v.toNNReal := by
    apply NNReal.eq
    exact Real.sq_sqrt (NNReal.coe_nonneg _)
  have hmap : (Measure.pi (fun _ : Fin m × Fin n => gaussianReal 0 1)).map
      (fun x p => c * x p) = Measure.pi (fun _ : Fin m × Fin n => gaussianReal 0 v.toNNReal) := by
    have he : (gaussianReal 0 1).map (fun x => c * x) =
        gaussianReal 0 v.toNNReal := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one, hc]
    let hSF : SigmaFinite ((gaussianReal 0 1).map (fun x => c * x)) :=
      he.symm ▸ inferInstance
    have H := Measure.pi_map_pi (μ := fun _ : Fin m × Fin n => gaussianReal 0 1)
      (f := fun _ x => c * x) (hμ := fun _ => hSF)
      (fun _ => (measurable_const.mul measurable_id).aemeasurable)
    simpa only [he] using H
  have he : (independentLaw m n v).map vectorize =
      (stdGaussian E).map (c • ContinuousLinearMap.id ℝ E) := by
    let L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
    let f : (Fin m × Fin n → ℝ) → (Fin m × Fin n → ℝ) := fun x p => c * x p
    have hf : Measurable f := measurable_pi_lambda _ fun p =>
      measurable_const.mul (measurable_pi_apply p)
    change (independentLaw m n v).map (WithLp.toLp 2 ∘ flatten) = (stdGaussian E).map L
    rw [← map_pi_eq_stdGaussian, Measure.map_map L.measurable (WithLp.measurable_toLp 2 _)]
    change _ = (Measure.pi (fun _ : Fin m × Fin n => gaussianReal 0 1)).map (WithLp.toLp 2 ∘ f)
    rw [← Measure.map_map (μ := independentLaw m n v) (WithLp.measurable_toLp 2 _) measurable_flatten,
      ← Measure.map_map (WithLp.measurable_toLp 2 _) hf, flatten_independent, hmap]
  rw [he]
  infer_instance

private def delta {ι : Type*} [DecidableEq ι] (i j : ι) : ℝ :=
  if i = j then 1 else 0

/-- Zero row and column sums cancel the row, column, and constant covariance contributions. -/
private lemma weighted_variance {m n : ℕ} {μ : Measure (Fin m → Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hLp : ∀ i j, MemLp (fun X : Fin m → Fin n → ℝ => X i j) 2 μ)
    (a : Fin m → Fin n → ℝ) (hr : ∀ i, ∑ j, a i j = 0) (hc : ∀ j, ∑ i, a i j = 0)
    (v r c d : ℝ)
    (hcov : ∀ i j k l, covariance (fun X : Fin m → Fin n → ℝ => X i j) (fun X => X k l) μ =
      v * (delta i k * delta j l) + r * delta i k + c * delta j l + d) :
    variance (fun X : Fin m → Fin n → ℝ => ∑ i, ∑ j, a i j * X i j) μ =
      v * ∑ i, ∑ j, (a i j)^2 := by
  have hL : ∀ i j, MemLp (fun X : Fin m → Fin n → ℝ => a i j * X i j) 2 μ :=
    fun i j => (hLp i j).const_mul _
  have hR : ∀ i, MemLp (fun X : Fin m → Fin n → ℝ => ∑ j, a i j * X i j) 2 μ := by
    intro i
    exact memLp_finsetSum _ fun j _ => hL i j
  rw [← covariance_self (memLp_finsetSum _ fun i _ => hR i).aemeasurable]
  have hcov' (i : Fin m) (j : Fin n) :
      covariance (fun X : Fin m → Fin n → ℝ => a i j * X i j)
        (fun X => ∑ k, ∑ l, a k l * X k l) μ = a i j * (v * a i j) := by
    rw [covariance_const_mul_left]
    congr 1
    rw [covariance_fun_sum_right hR (hLp i j)]
    have hs (k : Fin m) (l : Fin n) :
        covariance (fun X : Fin m → Fin n → ℝ => X i j) (fun X => a k l * X k l) μ =
          (v * (delta i k * delta j l) + r * delta i k + c * delta j l + d) * a k l := by
      rw [covariance_const_mul_right, hcov]
      ring
    have hj (k : Fin m) : ∑ l, delta j l * a k l = a k j := by
      simp [delta, ite_mul]
    have hi : ∑ k, delta i k * a k j = a i j := by
      simp [delta, ite_mul]
    have hrow (k : Fin m) :
        covariance (fun X : Fin m → Fin n → ℝ => X i j)
          (fun X => ∑ l, a k l * X k l) μ = v * (delta i k * a k j) + c * a k j := by
      rw [covariance_fun_sum_right (hL k) (hLp i j)]
      simp_rw [hs, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      simp only [hj, hr, mul_zero, add_zero]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [hi, hc, mul_zero, add_zero]
  rw [covariance_fun_sum_left hR (memLp_finsetSum _ fun i _ => hR i)]
  simp_rw [covariance_fun_sum_left (hL _) (memLp_finsetSum _ fun i _ => hR i), hcov']
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma coord_memLp {m n : ℕ} {μ : Measure (Block m n)}
    [IsGaussian (μ.map vectorize)] (i : Fin m) (j : Fin n) :
    MemLp (fun X : Block m n => X i j) 2 μ := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin m × Fin n)) := EuclideanSpace.proj (i,j)
  exact (IsGaussian.memLp_dual (μ.map vectorize) L 2 (by norm_num)).comp_of_map
    measurable_vectorize.aemeasurable

private lemma rank_add_bound {ι κ : Type*} [Fintype κ]
    (M N : Matrix ι κ ℝ) : (M + N).rank ≤ M.rank + N.rank := by
  have h := LinearMap.rank_add_le M.mulVecLin N.mulVecLin
  rw [← Matrix.mulVecLin_add] at h
  simp only [LinearMap.rank, ← Module.finrank_eq_rank] at h
  exact_mod_cast h

private def rowPart {m n : ℕ} (X : Block m n) (i : Fin m) : ℝ :=
  (∑ l, X i l) / n - (∑ k, ∑ l, X k l) / ((m : ℝ) * n)

private def colPart {m n : ℕ} (X : Block m n) (j : Fin n) : ℝ :=
  (∑ k, X k j) / m

private lemma center_diff {m n : ℕ} (X : Block m n) (i : Fin m) (j : Fin n) :
    (X - doubleCenter X) i j = rowPart X i + colPart X j := by
  simp only [Matrix.sub_apply, doubleCenter, rowPart, colPart]
  ring

private lemma center_rank {m n : ℕ} (X : Block m n) : (X - doubleCenter X).rank ≤ 2 := by
  have he : X - doubleCenter X =
      vecMulVec (rowPart X) (fun _ => 1) + vecMulVec (fun _ => 1) (colPart X) := by
    ext i j
    simpa [Matrix.sub_apply, vecMulVec_apply] using center_diff X i j
  rw [he]
  have h₁ := rank_vecMulVec_le (rowPart X) (fun _ : Fin n => (1 : ℝ))
  have h₂ := rank_vecMulVec_le (fun _ : Fin m => (1 : ℝ)) (colPart X)
  exact (rank_add_bound _ _).trans (by omega)

private lemma adjacency_rank {m n : ℕ} (C : Block m m) (D : Block n n) (X : Block m n) :
    (adjacency C D X - adjacency C D (doubleCenter X)).rank ≤ 4 := by
  let a : Fin m ⊕ Fin n → ℝ := Sum.elim (rowPart X) (fun _ => 0)
  let b : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  let c : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  let d : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => 0) (colPart X)
  have he : adjacency C D X - adjacency C D (doubleCenter X) =
      (vecMulVec a b + vecMulVec c d) + (vecMulVec b a + vecMulVec d c) := by
    ext i j
    cases i <;> cases j <;>
      simp only [a, b, c, d, adjacency, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply,
        Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, sub_self, mul_zero,
        zero_mul, mul_one, one_mul, add_zero, zero_add]
    all_goals exact center_diff X _ _
  rw [he]
  have h₁ := (rank_add_bound (vecMulVec a b) (vecMulVec c d)).trans
    (Nat.add_le_add (rank_vecMulVec_le a b) (rank_vecMulVec_le c d))
  have h₂ := (rank_add_bound (vecMulVec b a) (vecMulVec d c)).trans
    (Nat.add_le_add (rank_vecMulVec_le b a) (rank_vecMulVec_le d c))
  exact (rank_add_bound _ _).trans (by omega)

section Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev E (ι : Type*) := EuclideanSpace ℝ ι

private lemma eig_apply {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    A.toLpLin 2 2 (hA.eigenvectorBasis i) =
      hA.eigenvalues i • hA.eigenvectorBasis i := by
  ext j
  exact congrFun (hA.mulVec_eigenvectorBasis i) j

private lemma eigen_quadratic {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : E ι) (t : ℝ) :
    ⟪x, A.toLpLin 2 2 x⟫_ℝ - t * ⟪x, x⟫_ℝ =
      ∑ i, (hA.eigenvalues i - t) * (hA.eigenvectorBasis.repr x i)^2 := by
  let b := hA.eigenvectorBasis
  have h₁ : ⟪x, A.toLpLin 2 2 x⟫_ℝ =
      ∑ i, hA.eigenvalues i * (b.repr x i)^2 := by
    calc
      _ = ⟪x, A.toLpLin 2 2 (∑ i, b.repr x i • b i)⟫_ℝ := by rw [b.sum_repr]
      _ = _ := by
        simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
        apply Finset.sum_congr rfl
        intro i _
        rw [show A.toLpLin 2 2 (b i) = hA.eigenvalues i • b i from eig_apply hA i,
          real_inner_smul_right,
          show ⟪x, b i⟫_ℝ = b.repr x i from (real_inner_comm (b i) x).trans
            (b.repr_apply_apply x i).symm]
        ring
  have h₂ : ⟪x, x⟫_ℝ = ∑ i, (b.repr x i)^2 := by
    rw [real_inner_self_eq_norm_sq, ← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
  rw [h₁, h₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private abbrev low {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) :=
  {i : ι // hA.eigenvalues i ≤ t}

private noncomputable instance {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) :
    Fintype (low hA t) := by
  classical
  unfold low
  infer_instance

private def lowEmbedding {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (low hA t → ℝ) →ₗ[ℝ] E ι := by
  classical
  let extend : (low hA t → ℝ) →ₗ[ℝ] E ι := {
    toFun := fun f => WithLp.toLp 2 fun i => if h : hA.eigenvalues i ≤ t then f ⟨i,h⟩ else 0
    map_add' := fun f g => by ext i; by_cases h : hA.eigenvalues i ≤ t <;> simp [h]
    map_smul' := fun c f => by ext i; by_cases h : hA.eigenvalues i ≤ t <;> simp [h]
  }
  exact hA.eigenvectorBasis.repr.symm.toLinearEquiv.toLinearMap.comp extend

private lemma lowEmbedding_repr {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ)
    (f : low hA t → ℝ) (i : ι) :
    hA.eigenvectorBasis.repr (lowEmbedding hA t f) i =
      if h : hA.eigenvalues i ≤ t then f ⟨i,h⟩ else 0 := by
  classical
  simp [lowEmbedding]

/- The spectral subspace at or below the threshold injects into the corresponding
subspace of the other matrix together with the range of the perturbation. -/
set_option maxHeartbeats 1000000 in
private lemma low_card_le {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : Fintype.card (low hA t) ≤ Fintype.card (low hB t) + (A - B).rank := by
  classical
  let diff := (A - B).toLpLin 2 2
  let F : (low hA t → ℝ) →ₗ[ℝ] (low hB t → ℝ) × LinearMap.range diff :=
    (LinearMap.pi fun i : low hB t =>
      (EuclideanSpace.proj i.val).toLinearMap.comp
        (hB.eigenvectorBasis.repr.toLinearEquiv.toLinearMap.comp (lowEmbedding hA t))).prod
      (diff.rangeRestrict.comp (lowEmbedding hA t))
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    let x := lowEmbedding hA t f
    have hBzero (i : ι) (hi : hB.eigenvalues i ≤ t) : hB.eigenvectorBasis.repr x i = 0 := by
      exact congrFun (congrArg Prod.fst hf) (⟨i, hi⟩ : low hB t)
    have hdiff : diff x = 0 := congrArg (fun z => z.2.val) hf
    have hsame : A.toLpLin 2 2 x = B.toLpLin 2 2 x := by
      apply sub_eq_zero.mp
      simpa only [diff, map_sub, LinearMap.sub_apply] using hdiff
    have hnonpos : ⟪x, A.toLpLin 2 2 x⟫_ℝ - t * ⟪x, x⟫_ℝ ≤ 0 := by
      rw [eigen_quadratic hA]
      apply Finset.sum_nonpos
      intro i _
      rw [show x = lowEmbedding hA t f from rfl, lowEmbedding_repr]
      split_ifs with h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)
      · simp
    have hsum : ∑ i, (hB.eigenvalues i - t) * (hB.eigenvectorBasis.repr x i)^2 ≤ 0 := by
      rw [← eigen_quadratic hB, ← hsame]
      exact hnonpos
    have hn (i : ι) : 0 ≤ (hB.eigenvalues i - t) * (hB.eigenvectorBasis.repr x i)^2 := by
      by_cases hi : hB.eigenvalues i ≤ t
      · simp [hBzero i hi]
      · exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge hi)) (sq_nonneg _)
    have hx : x = 0 := by
      apply hB.eigenvectorBasis.repr.injective
      ext i
      rw [map_zero]
      change hB.eigenvectorBasis.repr x i = 0
      by_cases hi : hB.eigenvalues i ≤ t
      · exact hBzero i hi
      have hterm := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hn j)
        (Finset.mem_univ i)
      have := mul_eq_zero.mp (le_antisymm (hterm.trans hsum) (hn i))
      have hh := this.resolve_left (by linarith [lt_of_not_ge hi])
      nlinarith
    funext i
    have hh := lowEmbedding_repr hA t f i.val
    have hh' : f ⟨i.val, i.property⟩ = 0 := by
      simpa [← show x = lowEmbedding hA t f from rfl, hx, i.property] using hh.symm
    exact hh'
  have hd := LinearMap.finrank_le_finrank_of_injective hF
  have hRank : Module.finrank ℝ (LinearMap.range diff) = (A - B).rank :=
    (Matrix.rank_eq_finrank_range_toLin (A - B) (PiLp.basisFun 2 ℝ ι) (PiLp.basisFun 2 ℝ ι)).symm
  simpa [Module.finrank_prod, Module.finrank_pi_fintype, hRank] using hd

private lemma root_count {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (A.charpoly.roots.filter fun x => x ≤ t).card = Fintype.card (low hA t) := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map]
  simpa only [low, Finset.filter_val, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Finset.card] using
    (Fintype.card_subtype (fun i => hA.eigenvalues i ≤ t)).symm

end Spectrum

private def centerLin {m n : ℕ} :
    EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => vectorize (doubleCenter (unvectorize x))
    map_add' := by
      intro x y
      ext ⟨i,j⟩
      change doubleCenter (unvectorize (x + y)) i j =
        doubleCenter (unvectorize x) i j + doubleCenter (unvectorize y) i j
      simp only [doubleCenter, unvectorize, PiLp.add_apply, Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro c x
      ext ⟨i,j⟩
      change doubleCenter (unvectorize (c • x)) i j = c * doubleCenter (unvectorize x) i j
      simp only [doubleCenter, unvectorize, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
  }

private lemma centerLin_apply {m n : ℕ} (X : Block m n) :
    centerLin (vectorize X) = vectorize (doubleCenter X) := rfl

private lemma center_measurable {m n : ℕ} :
    Measurable (doubleCenter (m := m) (n := n)) := by
  change Measurable (unvectorize ∘ centerLin ∘ vectorize)
  exact measurable_unvectorize.comp (centerLin.measurable.comp measurable_vectorize)

private lemma zero_margins_weights {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (L : StrongDual ℝ (EuclideanSpace ℝ (Fin m × Fin n))) :
    ∃ a : Block m n, (∀ i, ∑ j, a i j = 0) ∧ (∀ j, ∑ i, a i j = 0) ∧
      ∀ X : Block m n, L (vectorize (doubleCenter X)) = ∑ i, ∑ j, a i j * X i j := by
  classical
  let b := EuclideanSpace.basisFun (Fin m × Fin n) ℝ
  let T := L ∘L (centerLin (m := m) (n := n))
  let a : Block m n := fun i j => T (b (i,j))
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hr (f : Fin m → ℝ) : doubleCenter (fun i (_ : Fin n) => f i) = 0 := by
    ext i j
    simp only [doubleCenter, Matrix.zero_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
    ring
  have hc (f : Fin n → ℝ) : doubleCenter (fun (_ : Fin m) j => f j) = 0 := by
    ext i j
    simp only [doubleCenter, Matrix.zero_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i
    change ∑ j, T (b (i,j)) = 0
    rw [← map_sum]
    have he : ∑ j, b (i,j) = vectorize (fun k (_ : Fin n) => delta i k) := by
      ext ⟨k,l⟩
      by_cases h : k = i
      · subst k
        simp [b, EuclideanSpace.basisFun_apply, vectorize, delta, Pi.single_apply, Prod.mk.injEq]
      · simp [b, EuclideanSpace.basisFun_apply, vectorize, delta, Prod.mk.injEq, h, Ne.symm h]
    rw [he]
    change L (centerLin (vectorize (fun k (_ : Fin n) => delta i k))) = 0
    have hh := congrArg (fun X : Block m n => L (vectorize X)) (hr (delta i))
    exact hh.trans (map_zero L)
  · intro j
    change ∑ i, T (b (i,j)) = 0
    rw [← map_sum]
    have he : ∑ i, b (i,j) = vectorize (fun (_ : Fin m) l => delta j l) := by
      ext ⟨k,l⟩
      by_cases h : l = j
      · subst l
        simp [b, EuclideanSpace.basisFun_apply, vectorize, delta, Pi.single_apply, Prod.mk.injEq]
      · simp [b, EuclideanSpace.basisFun_apply, vectorize, delta, Prod.mk.injEq, h, Ne.symm h]
    rw [he]
    change L (centerLin (vectorize (fun (_ : Fin m) l => delta j l))) = 0
    have hh := congrArg (fun X : Block m n => L (vectorize X)) (hc (delta j))
    exact hh.trans (map_zero L)
  · intro X
    rw [← centerLin_apply]
    change T (vectorize X) = _
    nth_rw 1 [← b.sum_repr (vectorize X)]
    simp only [map_sum, map_smul, b, EuclideanSpace.basisFun_repr, Fintype.sum_prod_type, a,
      smul_eq_mul, mul_comm]
    rfl

private lemma iid_prob (m n : ℕ) (v : ℝ) : IsProbabilityMeasure (independentLaw m n v) := by
  change IsProbabilityMeasure
    (Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin n => gaussianReal 0 v.toNNReal)))
  infer_instance

private lemma iid_moments (m n : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    (∀ i j, (∫ X : Block m n, X i j ∂(independentLaw m n v)) = 0) ∧
    (∀ i j k l, covariance (fun X : Block m n => X i j) (fun X => X k l)
      (independentLaw m n v) = v * (delta i k * delta j l)) := by
  classical
  let ν := independentLaw m n v
  let π := Measure.pi (fun _ : Fin m × Fin n => gaussianReal 0 v.toNNReal)
  have he (p : Fin m × Fin n) : π.map (Function.eval p) = gaussianReal 0 v.toNNReal :=
    (measurePreserving_eval _ p).map_eq
  have hp (p : Fin m × Fin n) : MemLp (Function.eval p) 2 π := by
    apply MemLp.comp_of_map (g := id) (hf := (measurable_pi_apply p).aemeasurable)
    rw [he]
    exact IsGaussian.memLp_two_id
  have hm (p : Fin m × Fin n) : Measurable (Function.eval p : (Fin m × Fin n → ℝ) → ℝ) :=
    measurable_pi_apply p
  constructor
  · intro i j
    have h₁ := integral_map (μ := ν) measurable_flatten.aemeasurable
      (hm (i,j)).aestronglyMeasurable
    have h₂ := integral_map (μ := π) (f := (id : ℝ → ℝ))
      (hm (i,j)).aemeasurable measurable_id.aestronglyMeasurable
    rw [show ν.map flatten = π from flatten_independent m n v] at h₁
    rw [he] at h₂
    exact h₁.symm.trans (h₂.symm.trans (by simp))
  · intro i j k l
    have hmap := covariance_map_fun (μ := ν) (X := Function.eval (i,j)) (Y := Function.eval (k,l))
      (hm (i,j)).aestronglyMeasurable (hm (k,l)).aestronglyMeasurable
      measurable_flatten.aemeasurable
    rw [show ν.map flatten = π from flatten_independent m n v] at hmap
    change covariance (fun X => Function.eval (i,j) (flatten X))
      (fun X => Function.eval (k,l) (flatten X)) ν = _
    rw [← hmap]
    by_cases h : (i,j) = (k,l)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hvmap := variance_map (μ := π) (Y := Function.eval (i,j)) (X := id)
        measurable_id.aemeasurable (hm (i,j)).aemeasurable
      rw [he] at hvmap
      rw [covariance_self (hp _).aemeasurable,
        ← show variance id (gaussianReal 0 v.toNNReal) = variance (Function.eval (i,j)) π from hvmap]
      simp [delta, Real.toNNReal_of_nonneg hv]
    · have hI : iIndepFun (fun p : Fin m × Fin n => Function.eval p) π :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      rw [(hI.indepFun h).covariance_eq_zero (hp _) (hp _)]
      by_cases hi : i = k <;> by_cases hj : j = l <;> simp_all [delta]

private lemma gaussian_center {m n : ℕ} (μ : Measure (Block m n)) [hμ : IsProbabilityMeasure μ]
    [IsGaussian (μ.map vectorize)] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (mean v r c d : ℝ)
    (hmean : ∀ i j, (∫ X : Block m n, X i j ∂μ) = mean)
    (hcov : ∀ i k j l, covariance (fun X : Block m n => X i j) (fun X => X k l) μ =
      if i = k then (if j = l then v else r) else (if j = l then c else d)) :
    let τ := v - r - c + d
    0 ≤ τ ∧ μ.map doubleCenter = (independentLaw m n τ).map doubleCenter := by
  classical
  let τ := v - r - c + d
  change 0 ≤ τ ∧ μ.map doubleCenter = (independentLaw m n τ).map doubleCenter
  have hc' (i : Fin m) (j : Fin n) (k : Fin m) (l : Fin n) :
      covariance (fun X : Block m n => X i j) (fun X => X k l) μ =
        τ * (delta i k * delta j l) + (r-d) * delta i k + (c-d) * delta j l + d := by
    rw [hcov]
    by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj, delta, τ]
    ring
  -- A rectangular contrast has positive squared norm and zero row and column sums.
  have hτ : 0 ≤ τ := by
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    let j₀ : Fin n := ⟨0, by omega⟩
    let j₁ : Fin n := ⟨1, by omega⟩
    have hi : i₀ ≠ i₁ := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    have hj : j₀ ≠ j₁ := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    let a : Block m n := fun i j => (delta i₀ i - delta i₁ i) * (delta j₀ j - delta j₁ j)
    have hr (i : Fin m) : ∑ j, a i j = 0 := by
      simp [a, ← Finset.mul_sum, delta, Finset.sum_sub_distrib]
    have hc (j : Fin n) : ∑ i, a i j = 0 := by
      simp [a, ← Finset.sum_mul, delta, Finset.sum_sub_distrib]
    have hv := @weighted_variance m n μ hμ coord_memLp a hr hc τ (r-d) (c-d) d hc'
    have hpos : 0 < ∑ i, ∑ j, (a i j)^2 := by
      apply lt_of_lt_of_le (b := (a i₀ j₀)^2)
      · simp [a, delta, hi.symm, hj.symm]
      · exact (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (a i₀ j))
          (Finset.mem_univ j₀)).trans (Finset.single_le_sum
            (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j _ => sq_nonneg (a i j))
            (Finset.mem_univ i₀))
    exact nonneg_of_mul_nonneg_left (hv ▸ variance_nonneg (μ := μ) _) hpos
  refine ⟨hτ, ?_⟩
  let ν := independentLaw m n τ
  have hνProb : IsProbabilityMeasure ν := iid_prob _ _ _
  have hνGaussian : IsGaussian (ν.map vectorize) := iid_gaussian _ _ _
  have hν := iid_moments m n τ hτ
  have hmap (ρ : Measure (Block m n)) :
      (ρ.map vectorize).map centerLin = (ρ.map doubleCenter).map vectorize := by
    rw [Measure.map_map centerLin.measurable measurable_vectorize,
      Measure.map_map measurable_vectorize center_measurable]
    rfl
  suffices hh : (μ.map vectorize).map centerLin = (ν.map vectorize).map centerLin by
    have hh' := (hmap μ).symm.trans (hh.trans (hmap ν))
    have h (ρ : Measure (Block m n)) : (ρ.map vectorize).map unvectorize = ρ := by
      rw [Measure.map_map measurable_unvectorize measurable_vectorize,
        show unvectorize (m := m) (n := n) ∘ vectorize = id from rfl, Measure.map_id]
    exact (h (μ.map doubleCenter)).symm.trans
      ((congrArg (Measure.map unvectorize) hh').trans (h (ν.map doubleCenter)))
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_map, IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
  let T := L ∘L (centerLin (m := m) (n := n))
  obtain ⟨a, hr, hc, ha⟩ := zero_margins_weights (by omega : 0 < m) (by omega : 0 < n) L
  have hfun : (⇑T ∘ vectorize) = fun X : Block m n => ∑ i, ∑ j, a i j * X i j :=
    funext ha
  have hmeans (ρ : Measure (Block m n)) [IsProbabilityMeasure ρ] [IsGaussian (ρ.map vectorize)] (b : ℝ)
      (hb : ∀ i j, (∫ X : Block m n, X i j ∂ρ) = b) :
      (ρ.map vectorize)[T] = 0 := by
    rw [integral_map measurable_vectorize.aemeasurable T.continuous.aestronglyMeasurable]
    change ∫ X, (T ∘ vectorize) X ∂ρ = 0
    rw [hfun, integral_finsetSum]
    · have he (i : Fin m) : (∫ X : Block m n, ∑ j, a i j * X i j ∂ρ) = 0 := by
        rw [integral_finsetSum]
        · simp [integral_const_mul, hb, ← Finset.sum_mul, hr]
        · exact fun j _ => ((coord_memLp (μ := ρ) i j).integrable (by norm_num)).const_mul _
      simp [he]
    · exact fun i _ => integrable_finsetSum _ fun j _ =>
        ((coord_memLp (μ := ρ) i j).integrable (by norm_num)).const_mul _
  have hvars (ρ : Measure (Block m n)) [hρ : IsProbabilityMeasure ρ] [IsGaussian (ρ.map vectorize)]
      (r c d : ℝ)
      (hh : ∀ i j k l, covariance (fun X : Block m n => X i j) (fun X => X k l) ρ =
        τ * (delta i k * delta j l) + r * delta i k + c * delta j l + d) :
      variance T (ρ.map vectorize) = τ * ∑ i, ∑ j, (a i j)^2 := by
    rw [variance_map T.measurable.aemeasurable measurable_vectorize.aemeasurable, hfun]
    exact @weighted_variance m n ρ hρ coord_memLp a hr hc τ r c d hh
  change Complex.exp ((μ.map vectorize)[T] * Complex.I - variance T (μ.map vectorize) / 2) =
    Complex.exp ((ν.map vectorize)[T] * Complex.I - variance T (ν.map vectorize) / 2)
  have hνMean := @hmeans ν hνProb hνGaussian 0 hν.1
  have hνVar := @hvars ν hνProb hνGaussian 0 0 0 (by
    intro i j k l
    change covariance (fun X : Block m n => X i j) (fun X => X k l) (independentLaw m n τ) = _
    simpa only [zero_mul, add_zero] using hν.2 i j k l)
  rw [integral_complex_ofReal, integral_complex_ofReal]
  exact congrArg₂ (fun b w : ℝ => Complex.exp ((b : ℂ) * Complex.I - (w : ℂ) / 2))
    ((hmeans μ mean hmean).trans hνMean.symm) ((hvars μ (r-d) (c-d) d hc').trans hνVar.symm)

private lemma spectral_center {m n : ℕ} (X : Block m n) (hm : 2 ≤ m)
    (C : Block m m) (D : Block n n) (hC : C.transpose = C) (hD : D.transpose = D)
    (t : ℝ) :
    |spectralCDF C D X t - spectralCDF C D (doubleCenter X) t| ≤ 4 / ((m : ℝ) + n) := by
  classical
  have hH (Y : Block m n) : (adjacency C D Y).IsHermitian := by
    change (adjacency C D Y)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, adjacency, fromBlocks_transpose,
      hC, hD, transpose_transpose]
  let A := adjacency C D X
  let B := adjacency C D (doubleCenter X)
  have h₁ := (low_card_le (hH X) (hH (doubleCenter X)) t).trans
    (Nat.add_le_add_left (adjacency_rank C D X) _)
  have hrev : (B - A).rank = (A - B).rank := by
    rw [← neg_sub, ← neg_one_smul ℝ (A - B), Matrix.rank_smul_of_mem_nonZeroDivisors]
    exact mem_nonZeroDivisors_of_ne_zero (by norm_num)
  have h₂ := low_card_le (hH (doubleCenter X)) (hH X) t
  change _ ≤ _ + (B - A).rank at h₂
  rw [hrev] at h₂
  have h₂' := h₂.trans (Nat.add_le_add_left (adjacency_rank C D X) _)
  have h₁r : (Fintype.card (low (hH X) t) : ℝ) ≤
      (Fintype.card (low (hH (doubleCenter X)) t) : ℝ) + 4 := by exact_mod_cast h₁
  have h₂r : (Fintype.card (low (hH (doubleCenter X)) t) : ℝ) ≤
      (Fintype.card (low (hH X) t) : ℝ) + 4 := by exact_mod_cast h₂'
  unfold spectralCDF
  rw [root_count (hH X), root_count (hH (doubleCenter X)), ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < (m : ℝ) + n)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

end

end OMA_mo_269642

open OMA_mo_269642 in
theorem OMA.solution : type_of% @OMA.S_mo_269642.main := by
  constructor
  · intro m n μ hμ hm hn hG mean variance sameRow sameColumn disjoint hmean hcov
    exact @gaussian_center m n μ hμ hG hm hn mean variance sameRow sameColumn disjoint hmean hcov
  · intro m n X hm hn
    exact ⟨center_rank X, fun C D hC hD t => spectral_center X hm C D hC hD t⟩
