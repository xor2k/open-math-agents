import OMAStatements.S_mo_339497

namespace OMA.S_mo_339497.Helper

open MeasureTheory
open scoped Matrix.Norms.Elementwise Kronecker

noncomputable local instance {I J : Type*} [Fintype I] [Fintype J] :
    ContinuousENorm (Matrix I J ℂ) :=
  inferInstanceAs (ContinuousENorm (I → J → ℂ))

local instance {I J : Type*} [Fintype I] [Fintype J] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix I J ℂ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (I → J → ℂ))

private lemma unitary_compact (N : ℕ) : CompactSpace (U N) := by
  apply isCompact_iff_compactSpace.mp
  apply Metric.isCompact_of_isClosed_isBounded
  · have hstar : Continuous (star : Matrix (Fin N) (Fin N) ℂ → _) := continuous_star
    have hc₁ := isClosed_eq (hstar.matrix_mul continuous_id)
      (continuous_const (y := (1 : Matrix (Fin N) (Fin N) ℂ)))
    have hc₂ := isClosed_eq (continuous_id.matrix_mul hstar)
      (continuous_const (y := (1 : Matrix (Fin N) (Fin N) ℂ)))
    have heq : (↑(Matrix.unitaryGroup (Fin N) ℂ) : Set _) =
        {A : Matrix (Fin N) (Fin N) ℂ | star A * A = 1} ∩ {A | A * star A = 1} :=
      Set.ext fun _ => Unitary.mem_iff
    rw [heq]
    exact hc₁.inter hc₂
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun A hA => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary hA

variable {G M I J : Type*} [Group G] [Monoid M]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private lemma finiteTests (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ) :
    FiniteTests P Q := by
  let D (g : G) : Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ := orbitLinear P Q g - LinearMap.id
  have hD (g : G) (W : Matrix I J ℂ) : D g W = orbit P Q g W - W := rfl
  have hfg : (Submodule.span ℂ (Set.range D)).FG := IsNoetherian.noetherian _
  obtain ⟨t, htS, ht_span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range D)).mp hfg
  have hmem (g : G) : D g ∈ Submodule.span ℂ (t : Set _) := by
    rw [← ht_span]
    exact Submodule.subset_span (Set.mem_range_self g)
  refine ⟨t, htS, fun X Y => ?_⟩
  constructor
  · rintro ⟨hfix, hL⟩
    refine ⟨fun F hF => ?_, fun L hLt => hL L fun g W => ?_⟩
    · rcases htS hF with ⟨g, rfl⟩
      rw [hD, hfix, sub_self]
    · have h0 : L (D g W) = 0 := by
        refine Submodule.span_induction (p := fun F _ => L (F W) = 0)
          (fun F hF => hLt F hF W) (by simp)
          (fun F₁ F₂ _ _ h₁ h₂ => by simp [h₁, h₂])
          (fun c F _ h => by simp [h]) (hmem g)
      simpa only [hD, map_sub, sub_eq_zero] using h0
  · rintro ⟨htY, hL⟩
    refine ⟨fun g => ?_, fun L hLg => hL L fun F hF W => ?_⟩
    · have h0 : D g Y = 0 :=
        Submodule.span_induction (p := fun F _ => F Y = 0) (fun F hF => htY F hF) (by simp)
          (fun F₁ F₂ _ _ h₁ h₂ => by simp [h₁, h₂])
          (fun c F _ h => by simp [h]) (hmem g)
      simpa only [hD, sub_eq_zero] using h0
    · rcases htS hF with ⟨g, rfl⟩
      rw [hD, map_sub, hLg, sub_self]

private lemma orbit_mul
    (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ) (g h : G) (X : Matrix I J ℂ) :
    orbit P Q (g * h) X = orbit P Q g (orbit P Q h X) := by
  simp [orbit, mul_inv_rev, Matrix.mul_assoc]

private def entry (i : I) (j : J) : Matrix I J ℂ →ₗ[ℂ] ℂ where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Average

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  {P : G →* Matrix I I ℂ} {Q : G →* Matrix J J ℂ}
  (hP : Continuous P) (hQ : Continuous Q)

include hP hQ in
private lemma integrable_orbit {σ : G → G} (hσ : Continuous σ) (X : Matrix I J ℂ) :
    Integrable (fun g => orbit P Q (σ g) X) μ := by
  have hc : Continuous (fun g => orbit P Q (σ g) X) :=
    ((hP.comp hσ).matrix_mul continuous_const).matrix_mul (hQ.comp hσ.inv)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private noncomputable def average {σ : G → G} (hσ : Continuous σ) :
    Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ where
  toFun X := ∫ g, orbit P Q (σ g) X ∂μ
  map_add' X Y := by
    simpa only [orbit, Matrix.mul_add, Matrix.add_mul] using
      integral_add (integrable_orbit μ hP hQ hσ X) (integrable_orbit μ hP hQ hσ Y)
  map_smul' c X := by
    simpa only [orbit, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] using
      integral_smul c (fun g => orbit P Q (σ g) X)

variable [μ.IsMulLeftInvariant]

include hP hQ in
private lemma solves_integral (X : Matrix I J ℂ) :
    Solves P Q X (∫ g, orbit P Q g X ∂μ) := by
  have hint : Integrable (fun g => orbit P Q g X) μ :=
    integrable_orbit μ hP hQ continuous_id X
  refine ⟨fun h => ?_, fun L hL => ?_⟩
  · let T := (orbitLinear P Q h).toContinuousLinearMap
    change T (∫ g, orbit P Q g X ∂μ) = ∫ g, orbit P Q g X ∂μ
    calc
      _ = ∫ g, T (orbit P Q g X) ∂μ := (T.integral_comp_comm hint).symm
      _ = _ := by
        simp_rw [show ∀ g, T (orbit P Q g X) = orbit P Q (h * g) X from
          fun g => (orbit_mul P Q h g X).symm]
        exact integral_mul_left_eq_self (μ := μ) (fun g => orbit P Q g X) h
  · let Lc := L.toContinuousLinearMap
    change Lc (∫ g, orbit P Q g X ∂μ) = L X
    calc
      _ = ∫ g, Lc (orbit P Q g X) ∂μ := (Lc.integral_comp_comm hint).symm
      _ = _ := by
        simp_rw [show ∀ g, Lc (orbit P Q g X) = L X from fun g => hL g X]
        simp [integral_const]

include μ hP hQ in
private lemma solves_unique {X Y Z : Matrix I J ℂ}
    (hY : Solves P Q X Y) (hZ : Solves P Q X Z) : Y = Z := by
  let F := average μ hP hQ (continuous_inv : Continuous (Inv.inv : G → G))
  have hF (h : G) (W : Matrix I J ℂ) : F (orbit P Q h W) = F W := by
    change (∫ g, orbit P Q g⁻¹ (orbit P Q h W) ∂μ) = ∫ g, orbit P Q g⁻¹ W ∂μ
    have he (g : G) : orbit P Q g⁻¹ (orbit P Q h W) = orbit P Q (h⁻¹ * g)⁻¹ W := by
      rw [← orbit_mul, mul_inv_rev, inv_inv]
    simp_rw [he]
    exact integral_mul_left_eq_self (μ := μ) (fun g => orbit P Q g⁻¹ W) h⁻¹
  have hfixed (W : Matrix I J ℂ) (hW : ∀ g, orbit P Q g W = W) : F W = W := by
    change (∫ g, orbit P Q g⁻¹ W ∂μ) = W
    simp [hW, integral_const]
  ext i j
  have hL (g : G) (W : Matrix I J ℂ) :
      ((entry i j).comp F) (orbit P Q g W) = ((entry i j).comp F) W := by
    simp only [LinearMap.comp_apply, hF]
  have hy := hY.2 ((entry i j).comp F) hL
  have hz := hZ.2 ((entry i j).comp F) hL
  simp only [LinearMap.comp_apply, hfixed Y hY.1, hfixed Z hZ.1] at hy hz
  exact hy.trans hz.symm

include hP hQ in
private lemma eq_integral_of_solves {X Y : Matrix I J ℂ} (hY : Solves P Q X Y) :
    Y = ∫ g, orbit P Q g X ∂μ :=
  solves_unique μ hP hQ hY (solves_integral μ hP hQ X)

include hP hQ in
private lemma kernelFormula : KernelFormula μ P Q := by
  refine ⟨finiteTests P Q, fun X => ?_, fun i j k l Y hY => ?_⟩
  · exact ⟨_, solves_integral μ hP hQ X, fun _ hZ => eq_integral_of_solves μ hP hQ hZ⟩
  · rw [eq_integral_of_solves μ hP hQ hY]
    let L := (entry i l : Matrix I J ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    change (∫ g, P g i j * Q g⁻¹ k l ∂μ) =
      L (∫ g, orbit P Q g (Matrix.single j k 1) ∂μ)
    have hint : Integrable (fun g => orbit P Q g (Matrix.single j k 1)) μ :=
      integrable_orbit μ hP hQ continuous_id _
    refine Eq.trans ?_ (L.integral_comp_comm hint)
    apply integral_congr_ae
    filter_upwards [] with g
    change P g i j * Q g⁻¹ k l = (P g * Matrix.single j k (1 : ℂ) * Q g⁻¹) i l
    rw [Matrix.mul_single_eq_updateCol_zero]
    simp [Matrix.mul_apply, Matrix.updateCol_apply, eq_comm]

end Average

private lemma continuous_tensor_comp [TopologicalSpace G]
    {e : G →* M} {R : M →* Matrix I I ℂ} {S : M →* Matrix J J ℂ}
    (hR : Continuous (R.comp e)) (hS : Continuous (S.comp e)) :
    Continuous ((tensor R S).comp e) := by
  apply continuous_matrix
  intro a b
  exact (hR.matrix_elem a.1 b.1).mul (hS.matrix_elem a.2 b.2)

private lemma answer [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (e : G →* M) (R : M →* Matrix I I ℂ) (S : M →* Matrix J J ℂ)
    (hR : Continuous (R.comp e)) (hS : Continuous (S.comp e)) :
    Answer μ e R S := by
  let P := (tensor R R).comp e
  let Q := (tensor S S).comp e
  let T := (tensor R S).comp e
  have hP : Continuous P := continuous_tensor_comp hR hR
  have hQ : Continuous Q := continuous_tensor_comp hS hS
  have hT : Continuous T := continuous_tensor_comp hR hS
  have hKPQ : KernelFormula μ P Q := kernelFormula μ hP hQ
  have hKTT : KernelFormula μ T T := kernelFormula μ hT hT
  refine ⟨hKPQ, hKTT, fun i j k l m n r s Y hY => ?_, fun A B Y hY => ?_⟩
  · rw [← hKPQ.2.2 (i, m) (j, n) (k, r) (l, s) Y hY]
    apply integral_congr_ae
    filter_upwards [] with g
    change _ = (R (e g) i j * R (e g) m n) * (S (e g⁻¹) k l * S (e g⁻¹) r s)
    ring
  · rw [eq_integral_of_solves μ hT hT hY]
    let L : Matrix (I × J) (I × J) ℂ →L[ℂ] ℂ :=
      ({ toFun := fun Z => ((R A ⊗ₖ S (A ^ 2)) * Z).trace
         map_add' := fun Z₁ Z₂ => by simp [Matrix.mul_add]
         map_smul' := fun c Z => by simp } :
        Matrix (I × J) (I × J) ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    change (∫ g, (R (A * e g * B * e g⁻¹)).trace * (S (A ^ 2 * e g * B ^ 2 * e g⁻¹)).trace ∂μ) =
      L (∫ g, orbit T T g (R B ⊗ₖ S (B ^ 2)) ∂μ)
    have hint : Integrable (fun g => orbit T T g (R B ⊗ₖ S (B ^ 2))) μ :=
      integrable_orbit μ hT hT continuous_id _
    refine Eq.trans ?_ (L.integral_comp_comm hint)
    apply integral_congr_ae
    filter_upwards [] with g
    change _ =
      ((R A ⊗ₖ S (A ^ 2)) *
        ((R (e g) ⊗ₖ S (e g)) * (R B ⊗ₖ S (B ^ 2)) *
          (R (e g⁻¹) ⊗ₖ S (e g⁻¹)))).trace
    simp only [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, map_mul, Matrix.mul_assoc]

end OMA.S_mo_339497.Helper

theorem OMA.solution : type_of% @OMA.S_mo_339497.main := by
  intro N d e μ _ _
  let : CompactSpace (OMA.S_mo_339497.U N) := OMA.S_mo_339497.Helper.unitary_compact N
  let : BorelSpace (OMA.S_mo_339497.U N) := ⟨rfl⟩
  refine ⟨fun R S hR hS => ?_, fun R S hR hS => ?_, fun g => ?_⟩
  · exact OMA.S_mo_339497.Helper.answer μ (OMA.S_mo_339497.incl N) R S hR hS
  · exact OMA.S_mo_339497.Helper.answer μ
      ((Units.coeHom _).comp (OMA.S_mo_339497.incl N)) R S hR hS
  · rfl
