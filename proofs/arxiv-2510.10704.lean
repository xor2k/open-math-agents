import OMAStatements.S_arxiv_2510_10704

open Filter MeasureTheory Metric Topology
open OMA.S_arxiv_2510_10704

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_10704.main := by
  intro d u v ρ x₀ hu hv _ hρ hsupp _ _ ℓ hℓ
  let w : Space d → ℝ := fun z => u (x₀ - ℓ • z)
  have hw : IntegrableOn w (ball 0 1) :=
    ((hu.comp_sub_left x₀).comp_smul hℓ.ne').integrableOn
  have hcompact : HasCompactSupport ρ :=
    (isCompact_closedBall (0 : Space d) 1).of_isClosed_subset
      (isClosed_tsupport ρ) (hsupp.trans ball_subset_closedBall)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous hρ.continuous
  have hwρ : IntegrableOn (fun z => w z * ρ z) (ball 0 1) :=
    hw.mul_bdd hρ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hρv : IntegrableOn (fun z => ρ z * v z) (ball 0 1) :=
    hv.bdd_mul hρ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hmoll : mollified u ρ ℓ x₀ = ∫ z in ball 0 1, w z * ρ z := by
    calc
      mollified u ρ ℓ x₀ = ∫ z, u (x₀ - ℓ • z) * ρ (ℓ⁻¹ • (ℓ • z)) := by
        rw [mollified, integral_const_mul]
        simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using
          (Measure.integral_comp_smul_of_nonneg volume
            (fun z => u (x₀ - z) * ρ (ℓ⁻¹ • z)) ℓ (hR := hℓ.le)).symm
      _ = ∫ z, w z * ρ z := by
        simp only [w, inv_smul_smul₀ hℓ.ne']
      _ = ∫ z in ball 0 1, w z * ρ z := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        have hzρ : ρ z = 0 := by
          by_contra hn
          exact hz (hsupp (subset_tsupport ρ hn))
        rw [hzρ, mul_zero]
  rw [hmoll, ← integral_sub hwρ hρv]
  have hdiff (z : Space d) : w z * ρ z - ρ z * v z = (w z - v z) * ρ z := by
    rw [sub_mul, mul_comm (ρ z) (v z)]
  simpa only [hdiff, abs_mul, w] using
    (abs_integral_le_integral_abs (μ := volume.restrict (ball (0 : Space d) 1))
      (f := fun z => w z * ρ z - ρ z * v z))
