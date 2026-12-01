import OMAStatements.S_mo_482853

open OMA.S_mo_482853
open Filter MeasureTheory Set
open scoped Topology

private lemma ae_mem_interior_of_convex {E : Set Plane} (hE : Convex ℝ E)
    {ν : Measure Plane} (hνE : ν Eᶜ = 0) (hνvol : ν ≪ volume) :
    ∀ᵐ x ∂ν, x ∈ interior E := by
  have hmem : ∀ᵐ x ∂ν, x ∈ E := mem_ae_iff.mpr hνE
  have hfront : ∀ᵐ x ∂ν, x ∉ frontier E :=
    compl_mem_ae_iff.mpr (hνvol (hE.addHaar_frontier volume))
  filter_upwards [hmem, hfront] with x hx hxf
  by_contra hxi
  exact hxf ⟨subset_closure hx, hxi⟩

private lemma convex_test (f : Plane →L[ℝ] ℝ) (z : Plane) (k : ℕ) :
    ConvexOn ℝ univ (fun x => max (1 - (k : ℝ) * (f z - f x)) 0) := by
  let L : Plane →ₗ[ℝ] ℝ := (k : ℝ) • f.toLinearMap
  have heq : (fun x => max (1 - (k : ℝ) * (f z - f x)) 0) =
      (⇑L + fun _ => 1 - (k : ℝ) * f z) ⊔ (fun _ => 0) := by
    funext x
    change max (1 - (k : ℝ) * (f z - f x)) 0 =
      max ((k : ℝ) * f x + (1 - (k : ℝ) * f z)) 0
    congr 1
    ring
  rw [heq]
  exact ((L.convexOn convex_univ).add_const (1 - (k : ℝ) * f z)).sup
    (convexOn_const 0 convex_univ)

theorem OMA.solution : type_of% @OMA.S_mo_482853.main := by
  intro E _ hE n p hp _ ν hν hνE hνvol X _ horder i
  by_contra hi
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hE.interior isOpen_interior hi
  have hgap : ∀ᵐ x ∂ν, 0 < f (X i) - f x :=
    (ae_mem_interior_of_convex hE hνE hνvol).mono fun x hx => sub_pos.mpr (hf x hx)
  -- The convex tests have height one at the atom and vanish eventually at each interior point.
  let φ (k : ℕ) (x : Plane) : ℝ := max (1 - (k : ℝ) * (f (X i) - f x)) 0
  have hcont (k : ℕ) : Continuous (φ k) :=
    (continuous_const.sub (continuous_const.mul (continuous_const.sub f.continuous))).max
      continuous_const
  have hbound (k : ℕ) : ∀ᵐ x ∂ν, ‖φ k x‖ ≤ (1 : ℝ) := by
    filter_upwards [hgap] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg k) hx.le)) zero_le_one
  have hpointwise : ∀ᵐ x ∂ν, Tendsto (fun k => φ k x) atTop (𝓝 0) := by
    filter_upwards [hgap] with x hx
    have hgrow := tendsto_natCast_atTop_atTop.atTop_mul_const hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hgrow.eventually (eventually_ge_atTop (1 : ℝ))] with k hk
    exact (max_eq_right (sub_nonpos.mpr hk)).symm
  have hlim : Tendsto (fun k => ∫ x, φ k x ∂ν) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) (fun _ => 1)
        (fun k => (hcont k).aestronglyMeasurable) (integrable_const 1) hbound hpointwise
  have hatom (k : ℕ) : p i ≤ ∫ x, φ k x ∂ν := by
    have hsingle : p i * φ k (X i) ≤ ∑ j, p j * φ k (X j) :=
      Finset.single_le_sum (f := fun j => p j * φ k (X j))
        (fun j _ => mul_nonneg (hp j).le (le_max_right _ _))
        (Finset.mem_univ i)
    have hvalue : φ k (X i) = 1 := by simp [φ]
    rw [hvalue, mul_one] at hsingle
    exact hsingle.trans (horder (φ k) (convex_test f (X i) k))
  exact (not_le_of_gt (hp i)) (ge_of_tendsto hlim (Eventually.of_forall hatom))
