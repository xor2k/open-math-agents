import OMAStatements.S_mo_302001
import Mathlib

open OMA.S_mo_302001
open Matrix Set Filter
open scoped ENNReal NNReal Topology Matrix

private abbrev Sq (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

private noncomputable abbrev complexify {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℂ :=
  A.map (algebraMap ℝ ℂ)

private lemma radius_le_one {n : ℕ} {A : Sq n ℝ} :
    rho A ≤ 1 ↔ ∀ z ∈ spectrum ℂ (complexify A), ‖z‖ ≤ 1 := by
  change (⨆ z ∈ spectrum ℂ (complexify A), (‖z‖₊ : ℝ≥0∞)) ≤ 1 ↔ _
  simp [← ENNReal.coe_one, ← NNReal.coe_le_coe]

private lemma radius_lt_one {n : ℕ} {A : Sq n ℝ} :
    rho A < 1 ↔ ∀ z ∈ spectrum ℂ (complexify A), ‖z‖ < 1 := by
  change (⨆ z ∈ spectrum ℂ (complexify A), (‖z‖₊ : ℝ≥0∞)) < 1 ↔ _
  by_cases h : (spectrum ℂ (complexify A)).Nonempty
  · rw [h.ciSup_lt_iff (complexify A).finite_spectrum]
    simp [← ENNReal.coe_one, ← NNReal.coe_lt_coe]
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

/-- At every point outside the closed unit disk, each linear factor of the characteristic
polynomial has modulus at least the distance to the disk. -/
private lemma closed_radius_le_one (n : ℕ) : IsClosed {A : Sq n ℝ | rho A ≤ 1} := by
  classical
  have bound (A : Sq n ℝ) (hA : rho A ≤ 1) (z : ℂ) (hz : 1 < ‖z‖) :
      (‖z‖ - 1)^n ≤ ‖(complexify A).charpoly.eval z‖ := by
    let B := complexify A
    have hs : B.charpoly.Splits := IsAlgClosed.splits _
    have hcard : B.charpoly.roots.card = n := by
      rw [← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    change (‖z‖ - 1)^n ≤ ‖B.charpoly.eval z‖
    rw [hs.eval_eq_prod_roots_of_monic B.charpoly_monic]
    have hn := map_multiset_prod (nnnormHom : ℂ →*₀ ℝ≥0)
      (B.charpoly.roots.map (z - ·))
    change ‖(B.charpoly.roots.map (z - ·)).prod‖₊ = _ at hn
    simp only [Multiset.map_map, Function.comp_def] at hn
    change (‖z‖ - 1)^n ≤ (‖(B.charpoly.roots.map (z - ·)).prod‖₊ : ℝ)
    rw [hn]
    have hprod : (Real.toNNReal (‖z‖ - 1)) ^ n ≤
        (B.charpoly.roots.map (fun w => ‖z - w‖₊)).prod := by
      have hh := Multiset.pow_card_le_prod
        (s := B.charpoly.roots.map (fun w => ‖z - w‖₊)) (a := Real.toNNReal (‖z‖ - 1))
        (by
          intro r hr
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hr
          have hw' : ‖w‖ ≤ 1 :=
            radius_le_one.mp hA w (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
              ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hw))
          have hzw := norm_sub_norm_le z w
          change (Real.toNNReal (‖z‖ - 1) : ℝ) ≤ ‖z - w‖
          rw [Real.coe_toNNReal _ (sub_nonneg.mpr hz.le)]
          linarith)
      simpa only [Multiset.card_map, hcard] using hh
    have hreal := NNReal.coe_le_coe.mpr hprod
    rw [NNReal.coe_pow, Real.coe_toNNReal _ (sub_nonneg.mpr hz.le)] at hreal
    exact hreal
  have hEq : {A : Sq n ℝ | rho A ≤ 1} =
      ⋂ (z : ℂ) (_ : 1 < ‖z‖),
        {A : Sq n ℝ | (‖z‖ - 1)^n ≤ ‖(complexify A).charpoly.eval z‖} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨bound A, fun h => radius_le_one.mpr fun z hz => le_of_not_gt fun hlarge => ?_⟩
    have he := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    have hbound := h z hlarge
    rw [he.eq_zero, norm_zero] at hbound
    exact (not_le_of_gt (pow_pos (sub_pos.mpr hlarge) n)) hbound
  rw [hEq]
  refine isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  simp only [Matrix.eval_charpoly]
  have hc : Continuous (complexify (m := n) (n := n)) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  exact ((continuous_const.sub hc).matrix_det).norm

/-- The subspace spanned by the iterates of the image of the input matrix. -/
private def reachable {n m : ℕ} (A : Sq n ℝ) (N : Matrix (Fin n) (Fin m) ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (range fun k : ℕ × (Fin m → ℝ) => A ^ k.1 *ᵥ (N *ᵥ k.2))

private lemma mulVec_mem_reachable {n m : ℕ} (A : Sq n ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ) :
    N *ᵥ u ∈ reachable A N := by
  apply Submodule.subset_span
  exact ⟨(0, u), by simp⟩

private lemma reachable_invariant {n m : ℕ} (A : Sq n ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) {v : Fin n → ℝ} (hv : v ∈ reachable A N) :
    A *ᵥ v ∈ reachable A N := by
  apply Submodule.span_induction (p := fun v _ => A *ᵥ v ∈ reachable A N) _ _ _ _ hv
  · rintro _ ⟨⟨k, u⟩, rfl⟩
    exact Submodule.subset_span ⟨(k + 1, u), by simp [pow_succ', mulVec_mulVec, Matrix.mul_assoc]⟩
  · simp
  · intro x y _ _ hx hy
    simpa [mulVec_add] using (reachable A N).add_mem hx hy
  · intro r x _ hx
    simpa [mulVec_smul] using (reachable A N).smul_mem r hx

private lemma reachable_projection {n m : ℕ} (A : Sq n ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) :
    ∃ P : Sq n ℝ, (∀ v, P *ᵥ v ∈ reachable A N) ∧
      (∀ v ∈ reachable A N, P *ᵥ v = v) := by
  let W := reachable A N
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  let P := (W.projection U hU).toMatrix'
  refine ⟨P, ?_, ?_⟩
  · intro v
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact Submodule.projection_apply_mem hU v
  · intro v hv
    simpa [P] using Submodule.projection_apply_of_mem_left hU hv

/-- Telescoping moves powers of the state matrix from the left of the input matrix to the right,
where they can use the prescribed path of state matrices. -/
private lemma transfer_mulVec {n m : ℕ} (A : Sq n ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) (D : ℝ → Sq n ℝ) (hD : Continuous D)
    {v : Fin n → ℝ} (hv : v ∈ reachable A N) (w : Fin n → ℝ) :
    ∃ (H : ℝ → Sq n ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ),
      Continuous H ∧ Continuous K ∧
      ∀ t, vecMulVec v w = A * H t - H t * D t + N * K t := by
  apply Submodule.span_induction
    (p := fun v _ => ∀ w : Fin n → ℝ,
      ∃ (H : ℝ → Sq n ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ),
        Continuous H ∧ Continuous K ∧
        ∀ t, vecMulVec v w = A * H t - H t * D t + N * K t) _ _ _ _ hv w
  · rintro _ ⟨⟨k, u⟩, rfl⟩ w
    induction k with
    | zero =>
        refine ⟨fun _ => 0, fun _ => vecMulVec u w, continuous_const, continuous_const, ?_⟩
        intro t
        simp [mul_vecMulVec]
    | succ k ih =>
        let V := vecMulVec (A ^ k *ᵥ (N *ᵥ u)) w
        obtain ⟨H, K, hH, hK, hEq⟩ := ih
        refine ⟨fun t => V + H t * D t, fun t => K t * D t,
          continuous_const.add (hH.mul hD), hK.matrix_mul hD, ?_⟩
        intro t
        have ht : V = A * H t - H t * D t + N * K t := hEq t
        change vecMulVec (A ^ (k + 1) *ᵥ (N *ᵥ u)) w = _
        rw [pow_succ', ← mulVec_mulVec, ← mul_vecMulVec]
        change A * V = _
        calc
          A * V = A * V - V * D t + (A * H t - H t * D t + N * K t) * D t := by
            rw [← ht]
            abel
          _ = _ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
            abel
  · intro w
    exact ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const, by simp⟩
  · intro x y _ _ hx hy w
    obtain ⟨H₁, K₁, hH₁, hK₁, he₁⟩ := hx w
    obtain ⟨H₂, K₂, hH₂, hK₂, he₂⟩ := hy w
    refine ⟨fun t => H₁ t + H₂ t, fun t => K₁ t + K₂ t,
      hH₁.add hH₂, hK₁.add hK₂, ?_⟩
    intro t
    rw [add_vecMulVec, he₁, he₂]
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  · intro r x _ hx w
    obtain ⟨H, K, hH, hK, he⟩ := hx w
    refine ⟨fun t => r • H t, fun t => r • K t, hH.const_smul r,
      hK.const_smul r, ?_⟩
    intro t
    rw [smul_vecMulVec, he, smul_add, smul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]

private lemma transfer_matrix {n m : ℕ} (A : Sq n ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) (D : ℝ → Sq n ℝ) (hD : Continuous D)
    (Z : Sq n ℝ) (hZ : ∀ j, Z.col j ∈ reachable A N) :
    ∃ (H : ℝ → Sq n ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ),
      Continuous H ∧ Continuous K ∧
      ∀ t, Z = A * H t - H t * D t + N * K t := by
  classical
  choose H K hH hK hEq using
    fun j => transfer_mulVec A N D hD (hZ j) (Pi.single j 1)
  refine ⟨fun t => ∑ j, H j t, fun t => ∑ j, K j t,
    continuous_finsetSum _ (fun j _ => hH j), continuous_finsetSum _ (fun j _ => hK j), ?_⟩
  intro t
  have hsum : Z = ∑ j, vecMulVec (Z.col j) (Pi.single j 1) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply]
    simp [Matrix.vecMulVec_apply, Matrix.col_apply, Pi.single_apply]
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  simpa only [← hEq] using hsum

private lemma spectrum_mulVec {n : ℕ} {A : Sq n ℂ} {z : ℂ} :
    z ∈ spectrum ℂ A ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact ⟨fun h => by
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩,
    fun ⟨v, hv, he⟩ => Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩⟩

/-- An eigenvector of the perturbed map for an eigenvalue outside the spectrum of the stable map
lies in the fixed subspace of the projection. -/
private lemma spectrum_split {n : ℕ} (B C D P : Sq n ℂ)
    (hDC : D * P = C * P) (hDB : P * (D - B) = D - B)
    (hB : P * (B * P) = B * P) :
    spectrum ℂ D ⊆ spectrum ℂ C ∪ spectrum ℂ B := by
  intro z hz
  obtain ⟨v, hv, hev⟩ := spectrum_mulVec.mp hz
  by_cases hzB : z ∈ spectrum ℂ B
  · exact Or.inr hzB
  apply Or.inl
  let W := LinearMap.ker (P.mulVecLin - LinearMap.id)
  have hW (u : Fin n → ℂ) : u ∈ W ↔ P *ᵥ u = u := by
    change P *ᵥ u - u = 0 ↔ _
    exact sub_eq_zero
  let T : Sq n ℂ := algebraMap ℂ (Sq n ℂ) z - B
  have hT (u : Fin n → ℂ) : T *ᵥ u = z • u - B *ᵥ u := by
    simp [T, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hI : Function.Injective T.mulVecLin :=
    Matrix.mulVec_injective_of_isUnit (by simpa only [spectrum.mem_iff, not_not] using hzB)
  have hInv (u : Fin n → ℂ) (hu : u ∈ W) : T.mulVecLin u ∈ W := by
    have hu' := (hW u).mp hu
    have hb : P *ᵥ (B *ᵥ u) = B *ᵥ u := by
      have hh := congrArg (fun (R : Sq n ℂ) => R *ᵥ u) hB
      simpa only [← Matrix.mulVec_mulVec, hu'] using hh
    apply (hW _).mpr
    change P *ᵥ (T *ᵥ u) = T *ᵥ u
    rw [hT, mulVec_sub, mulVec_smul, hu', hb]
  have hTv : T.mulVecLin v ∈ W := by
    have he : T *ᵥ v = (D - B) *ᵥ v := by
      rw [hT, Matrix.sub_mulVec, hev]
    apply (hW _).mpr
    change P *ᵥ (T *ᵥ v) = T *ᵥ v
    rw [he, Matrix.mulVec_mulVec, hDB]
  obtain ⟨u, hu, he⟩ := (LinearMap.injOn_iff_surjOn hInv).mp hI.injOn hTv
  have hvP : P *ᵥ v = v := (hW v).mp (hI he ▸ hu)
  apply spectrum_mulVec.mpr
  refine ⟨v, hv, ?_⟩
  have hh := congrArg (fun (R : Sq n ℂ) => R *ᵥ v) hDC
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvP, hev] at hh
  exact hh.symm

/-- Contracting on the reachable subspace preserves the quotient dynamics of the stable feedback. -/
private lemma contracted_stable {n : ℕ} (A B P : Sq n ℝ)
    (hA : rho A ≤ 1) (hB : rho B < 1)
    (hPP : P * P = P) (hAP : P * (A * P) = A * P)
    (hBA : P * (B - A) = B - A)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    rho (A - t • (P * A)) < 1 := by
  let D := A - t • (P * A)
  let C := (1 - t) • A
  have hDC : D * P = C * P := by
    simp only [D, C, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
      hAP, sub_smul, one_smul]
  have hDB : P * (D - B) = D - B := by
    have he : D - B = -(B - A) - t • (P * A) := by
      dsimp [D]
      abel
    rw [he, Matrix.mul_sub, Matrix.mul_neg, hBA, Matrix.mul_smul, ← Matrix.mul_assoc, hPP]
  have hBP : P * (B * P) = B * P := by
    calc
      _ = P * (A * P) + (P * (B - A)) * P := by noncomm_ring
      _ = _ := by
        rw [hAP, hBA]
        noncomm_ring
  have hm := spectrum_split (complexify B) (complexify C) (complexify D) (complexify P)
    (by simpa only [complexify, Matrix.map_mul] using congrArg complexify hDC)
    (by simpa only [complexify, Matrix.map_mul, Matrix.map_sub _ (map_sub (algebraMap ℝ ℂ))] using congrArg complexify hDB)
    (by simpa only [complexify, Matrix.map_mul] using congrArg complexify hBP)
  apply radius_lt_one.mpr
  intro z hz
  rcases hm hz with hzC | hzB
  · have hc : (1 - t : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
    let c : ℂˣ := Units.mk0 ((1 - t : ℝ) : ℂ) (by exact_mod_cast hc)
    have hC : complexify C = c • complexify A := by
      change ((1 - t) • A).map (algebraMap ℝ ℂ) = _
      rw [Matrix.map_smul' _ _ _ (map_mul _)]
      rfl
    rw [hC, spectrum.unit_smul_eq_smul] at hzC
    obtain ⟨w, hw, rfl⟩ := hzC
    have hcw : ‖(c : ℂ) * w‖ < 1 := by
      rw [norm_mul]
      have hnorm : ‖(c : ℂ)‖ = 1 - t := by
        change ‖((1 - t : ℝ) : ℂ)‖ = _
        exact Complex.norm_of_nonneg (sub_nonneg.mpr ht.2.le)
      rw [hnorm]
      calc
        (1 - t) * ‖w‖ ≤ (1 - t) * 1 :=
          mul_le_mul_of_nonneg_left (radius_le_one.mp hA w hw) (sub_nonneg.mpr ht.2.le)
        _ < 1 := by linarith [ht.1]
    exact hcw
  · exact radius_lt_one.mp hB z hzB

private lemma rho_eq_of_intertwine {n : ℕ} {F S D : Sq n ℝ}
    (hS : IsUnit S) (he : F * S = S * D) : rho F = rho D := by
  have hSc : IsUnit (complexify S) :=
    hS.map (RingHom.mapMatrix (algebraMap ℝ ℂ))
  obtain ⟨U, hU⟩ := hSc
  have hec : complexify F * (U : Sq n ℂ) = (U : Sq n ℂ) * complexify D := by
    rw [hU]
    simpa only [complexify, Matrix.map_mul] using congrArg complexify he
  have hc : complexify F = (U : Sq n ℂ) * complexify D * (↑(U⁻¹) : Sq n ℂ) := by
    rw [← hec, Matrix.mul_assoc]
    simp
  change spectralRadius ℂ (complexify F) = spectralRadius ℂ (complexify D)
  unfold spectralRadius
  rw [hc, spectrum.units_conjugate]

theorem OMA.solution : type_of% @OMA.S_mo_302001.main := by
  classical
  intro n m M N _ ⟨X₀, hX₀⟩
  have hClosed : IsClosed {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) ≤ 1} :=
    (closed_radius_le_one n).preimage
      (continuous_const.sub (continuous_const.matrix_mul continuous_id))
  apply Subset.antisymm
  · apply closure_minimal _ hClosed
    intro X hX
    change rho (M - N * X) ≤ 1
    exact le_of_lt hX
  intro X hX
  let A := M - N * X
  let B := M - N * X₀
  obtain ⟨P, hPmem, hPfix⟩ := reachable_projection A N
  have hPP : P * P = P := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, hPfix _ (hPmem _)]
  have hAP : P * (A * P) = A * P := by
    apply Matrix.mulVec_injective
    funext v
    simp only [← Matrix.mulVec_mulVec]
    exact hPfix _ (reachable_invariant A N (hPmem v))
  have hBA : P * (B - A) = B - A := by
    have he : B - A = N * (X - X₀) := by
      dsimp [A, B]
      rw [Matrix.mul_sub]
      abel
    rw [he]
    apply Matrix.mulVec_injective
    funext v
    simp only [← Matrix.mulVec_mulVec]
    exact hPfix _ (mulVec_mem_reachable A N _)
  let Z := P * A
  let D : ℝ → Sq n ℝ := fun t => A - t • Z
  have hD : Continuous D := by fun_prop
  have hZ (j : Fin n) : Z.col j ∈ reachable A N := by
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec]
    exact hPmem _
  obtain ⟨H, K, hH, hK, hTransfer⟩ := transfer_matrix A N D hD Z hZ
  -- Conjugate the contracted matrix into the feedback family by a matrix tending to the identity.
  let S : ℝ → Sq n ℝ := fun t => 1 - t • H t
  have hS : Continuous S := by fun_prop
  have hS₀ : S 0 = 1 := by simp [S]
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (S t).det ≠ 0 := by
    apply hS.matrix_det.continuousAt.eventually_ne
    simp [hS₀]
  let Y : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t => X + t • (K t * (S t)⁻¹)
  have hInv : ContinuousAt (fun t => (S t)⁻¹) 0 :=
    (continuousAt_matrix_inv (S 0) (by
      rw [Ring.inverse_eq_inv']
      apply continuousAt_inv₀
      simp [hS₀])).comp hS.continuousAt
  have hMul : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × Sq n ℝ => p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hKinv : ContinuousAt (fun t => K t * (S t)⁻¹) 0 :=
    hMul.continuousAt.comp (hK.continuousAt.prodMk hInv)
  have hY : ContinuousAt Y 0 :=
    continuousAt_const.add (continuousAt_id.smul hKinv)
  have hY₀ : Y 0 = X := by simp [Y]
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  apply mem_closure_of_tendsto (f := Y) (b := 𝓝[Ioo (0 : ℝ) 1] 0)
    (hY₀ ▸ hY.continuousWithinAt.tendsto)
  filter_upwards [hdet.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht01
  have hu : IsUnit (S t).det := isUnit_iff_ne_zero.mpr ht
  have hYS : (Y t - X) * S t = t • K t := by
    simp [Y, Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu]
  have hSD : S t * D t = A * S t - N * (t • K t) := by
    have hstep : D t = A - t • (A * H t - H t * D t + N * K t) := by
      change A - t • Z = _
      rw [hTransfer t]
    calc
      S t * D t = D t - t • (H t * D t) := by
        simp [S, Matrix.sub_mul]
      _ = (A - t • (A * H t - H t * D t + N * K t)) - t • (H t * D t) :=
        congrArg (fun U => U - t • (H t * D t)) hstep
      _ = _ := by
        rw [show A * S t = A - t • (A * H t) by simp [S, Matrix.mul_sub]]
        simp only [smul_add, smul_sub, Matrix.mul_smul]
        abel
  have he : (M - N * Y t) * S t = S t * D t := by
    have hF : M - N * Y t = A - N * (Y t - X) := by
      dsimp [A]
      rw [Matrix.mul_sub]
      abel
    rw [hF, Matrix.sub_mul, Matrix.mul_assoc, hYS, hSD]
  change rho (M - N * Y t) < 1
  rw [rho_eq_of_intertwine ((Matrix.isUnit_iff_isUnit_det _).mpr hu) he]
  exact contracted_stable A B P hX hX₀ hPP hAP hBA ht01
