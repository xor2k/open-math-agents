import OMAStatements.S_mo_506862

/-!
Choose a Vitali set S in [0, 1] and take the real sequence subspace whose tails
belong to the span of the moment sequences of S. The signed lifts
(t, t², ±(tⁿ)ₙ) form a cylindrically measurable set in this subspace.
The preimage of its convex hull along t ↦ (t, t², 0, …) is exactly S.
-/

open Set MeasureTheory
open OMA.S_mo_506862 (cyl)
open scoped Pointwise Topology

private def rationalClasses : Setoid (Icc (0 : ℝ) 1) where
  r x y := ∃ q : ℚ, (x : ℝ) - (y : ℝ) = (q : ℝ)
  iseqv :=
    ⟨fun _ => ⟨0, by simp⟩,
      by
        rintro x y ⟨q, hq⟩
        refine ⟨-q, ?_⟩
        push_cast
        linarith,
      by
        rintro x y z ⟨q, hq⟩ ⟨r, hr⟩
        refine ⟨q + r, ?_⟩
        push_cast
        linarith⟩

private noncomputable def representatives : Set ℝ :=
  range fun i : Quotient rationalClasses => (i.out : ℝ)

private lemma representatives_unique {x y : ℝ} (hx : x ∈ representatives)
    (hy : y ∈ representatives) (q : ℚ) (hq : x - y = (q : ℝ)) : x = y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have he : rationalClasses.r i.out j.out := ⟨q, hq⟩
  have hij := (@Quotient.out_equiv_out _ rationalClasses i j).mp he
  rw [hij]

private lemma representatives_not_nullMeasurable :
    ¬ NullMeasurableSet representatives (volume.restrict (Icc (0 : ℝ) 1)) := by
  intro h
  have hsubset : representatives ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨i, rfl⟩
    exact i.out.property
  obtain ⟨B, hBsub, hBmeas, hBae⟩ :=
    ((nullMeasurableSet_restrict_of_subset hsubset).mp h).exists_measurable_subset_ae_eq
  have hzero : volume representatives = 0 := by
    -- Steinhaus would give a nonzero rational difference of two representatives.
    by_contra hn
    have hpos : 0 < volume B := (measure_congr hBae).symm ▸ pos_of_ne_zero hn
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp (Measure.sub_mem_nhds_zero_of_addHaar_pos volume B hBmeas hpos)
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    have hq : (q : ℝ) ∈ B - B :=
      hball (Metric.mem_ball.mpr (by rwa [Real.dist_eq, sub_zero, abs_of_pos hq0]))
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_sub.mp hq
    have he := representatives_unique (hBsub hx) (hBsub hy) q hxy
    exact (ne_of_gt hq0) (by simpa [he] using hxy.symm)
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ q : ℚ, (fun t : ℝ => t + (q : ℝ)) ⁻¹' representatives := by
    intro t ht
    let i := Quotient.mk rationalClasses ⟨t, ht⟩
    have hi : rationalClasses.r i.out ⟨t, ht⟩ := Quotient.mk_out _
    obtain ⟨q, hq⟩ := hi
    refine mem_iUnion.mpr ⟨q, ⟨i, ?_⟩⟩
    change (i.out : ℝ) = t + (q : ℝ)
    linarith
  have hz : volume (Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null hcover (measure_iUnion_null fun q => by
      rw [measure_preimage_add_right, hzero])
  norm_num [Real.volume_Icc] at hz

private def moment (t : ℝ) (n : ℕ) : ℝ := t ^ n

private lemma moment_mem_span_iff (S : Set ℝ) (t : ℝ) :
    moment t ∈ Submodule.span ℝ (moment '' S) ↔ t ∈ S := by
  classical
  refine ⟨fun hm => ?_, fun ht => Submodule.subset_span (mem_image_of_mem _ ht)⟩
  obtain ⟨u, hu, hspan⟩ := Submodule.mem_span_finite_of_mem_span hm
  let v : Finset ℝ := u.image (fun x => x 1)
  have hv : (v : Set ℝ) ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, rfl⟩ := hu hx
    simpa [moment] using hr
  -- The polynomial vanishes at the finitely many generating parameters.
  let p : Polynomial ℝ := ∏ r ∈ v, (Polynomial.X - Polynomial.C r)
  let L : (ℕ → ℝ) →ₗ[ℝ] ℝ := ∑ n ∈ p.support, (p.coeff n) • LinearMap.proj n
  have hL (r : ℝ) : L (moment r) = p.eval r := by
    simp [L, moment, Polynomial.eval_eq_sum, Polynomial.sum]
  have hker : Submodule.span ℝ (u : Set (ℕ → ℝ)) ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    obtain ⟨r, _, rfl⟩ := hu hx
    have hrv : r ∈ v := Finset.mem_image.mpr ⟨moment r, hx, pow_one _⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hL]
    dsimp [p]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hrv (by simp)
  have hz : p.eval t = 0 := (hL t).symm.trans (hker hspan)
  dsimp [p] at hz
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨r, hr, he⟩ := hz
  have htr : t = r := sub_eq_zero.mp (by simpa using he)
  exact htr ▸ hv hr

private def tail : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun n : ℕ => n + 2)

private def liftSubmodule (S : Set ℝ) : Submodule ℝ (ℕ → ℝ) :=
  (Submodule.span ℝ (moment '' S)).comap tail

private def liftPoint (c t : ℝ) : ℕ → ℝ
  | 0 => t
  | 1 => t ^ 2
  | n + 2 => c * moment t n

private lemma continuous_liftPoint (c : ℝ) : Continuous (liftPoint c) := by
  apply continuous_pi
  rintro (_ | _ | n)
  · exact continuous_id
  · exact continuous_id.pow 2
  · exact continuous_const.mul (continuous_id.pow n)

private lemma tail_liftPoint (c t : ℝ) :
    tail (liftPoint c t) = c • moment t := rfl

private def parabola (S : Set ℝ) (t : ℝ) : liftSubmodule S :=
  ⟨liftPoint 0 t, by
    change tail (liftPoint 0 t) ∈ Submodule.span ℝ (moment '' S)
    rw [tail_liftPoint, zero_smul]
    exact Submodule.zero_mem _⟩

private def signedLifts (S : Set ℝ) : Set (liftSubmodule S) :=
  ⋃ b : Bool, {x | x.val = liftPoint (if b then 1 else -1) (x.val 0)}

private lemma measurable_signedLifts (S : Set ℝ) :
    @MeasurableSet (liftSubmodule S) (cyl _) (signedLifts S) := by
  let : MeasurableSpace (liftSubmodule S) := cyl _
  have hval : Measurable (fun x : liftSubmodule S => x.val) := by
    refine measurable_pi_iff.mpr fun n => ?_
    let f : (liftSubmodule S : Type) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj n).comp (liftSubmodule S).subtypeL
    exact Measurable.of_comap_le (le_iSup
      (fun g : (liftSubmodule S : Type) →L[ℝ] ℝ => MeasurableSpace.comap (fun x => g x) _) f)
  refine MeasurableSet.iUnion fun b => ?_
  exact measurableSet_eq_fun hval
    ((continuous_liftPoint _).measurable.comp ((measurable_pi_apply 0).comp hval))

private lemma measurable_parabola (S : Set ℝ) :
    @Measurable ℝ (liftSubmodule S) _ (cyl _) (parabola S) := by
  have hc : Continuous (parabola S) :=
    (continuous_liftPoint 0).subtype_mk _
  refine Measurable.of_le_map (iSup_le fun f => ?_)
  rintro U ⟨V, hV, rfl⟩
  exact (f.continuous.comp hc).measurable hV

private lemma signedLifts_coordinates {S : Set ℝ} {x : liftSubmodule S} (hx : x ∈ signedLifts S) :
    x.val 0 ∈ S ∧ x.val 1 = (x.val 0) ^ 2 := by
  obtain ⟨b, hb⟩ := mem_iUnion.mp hx
  change x.val = liftPoint (if b then 1 else -1) (x.val 0) at hb
  have htail : tail x.val ∈ Submodule.span ℝ (moment '' S) := x.property
  have hsign : (if b then (1 : ℝ) else -1) ≠ 0 := by split <;> norm_num
  rw [hb, tail_liftPoint] at htail
  refine ⟨(moment_mem_span_iff S _).mp ((Submodule.smul_mem_iff _ hsign).mp htail), ?_⟩
  exact congrFun hb 1

private lemma parabola_preimage_convexHull (S : Set ℝ) :
    parabola S ⁻¹' convexHull ℝ (signedLifts S) = S := by
  ext t
  constructor
  · intro ht
    -- The tangent line at t strictly separates its parabola point from all other parameters.
    by_contra htS
    let ℓ : (liftSubmodule S : Type) →ₗ[ℝ] ℝ :=
      ((LinearMap.proj 1 : (ℕ → ℝ) →ₗ[ℝ] ℝ) - (2 * t) • LinearMap.proj 0).comp
        (liftSubmodule S).subtype
    have hsub : signedLifts S ⊆ ℓ ⁻¹' Ioi (-t ^ 2) := by
      intro x hx
      obtain ⟨h0, h1⟩ := signedLifts_coordinates hx
      have hne : x.val 0 ≠ t := fun he => htS (he ▸ h0)
      have hpos : 0 < (x.val 0 - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      change -t ^ 2 < x.val 1 - (2 * t) * x.val 0
      rw [h1]
      nlinarith
    have habsurd := convexHull_min hsub ((convex_Ioi (-t ^ 2)).linear_preimage ℓ) ht
    change -t ^ 2 < t ^ 2 - (2 * t) * t at habsurd
    nlinarith
  · intro ht
    -- The two signs cancel at the midpoint.
    let point (b : Bool) : liftSubmodule S :=
      ⟨liftPoint (if b then 1 else -1) t, by
        change tail (liftPoint (if b then 1 else -1) t) ∈ Submodule.span ℝ (moment '' S)
        rw [tail_liftPoint]
        exact Submodule.smul_mem _ _ ((moment_mem_span_iff S t).mpr ht)⟩
    have hpoint (b : Bool) : point b ∈ convexHull ℝ (signedLifts S) :=
      subset_convexHull ℝ _ (mem_iUnion.mpr ⟨b, rfl⟩)
    have hmid := (convex_convexHull ℝ (signedLifts S)) (hpoint true) (hpoint false)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
    have he : (1 / 2 : ℝ) • point true + (1 / 2 : ℝ) • point false = parabola S t := by
      apply Subtype.ext
      funext n
      rcases n with _ | _ | n <;>
        simp [point, parabola, liftPoint, smul_eq_mul] <;> ring
    change parabola S t ∈ convexHull ℝ (signedLifts S)
    exact he ▸ hmid

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506862.main) := by
  intro h
  let X := (liftSubmodule representatives : Type)
  let : MeasurableSpace X := cyl X
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  let μ : Measure X := ν.map (parabola representatives)
  have hfin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν _
  have hpres : MeasurePreserving (parabola representatives) ν μ :=
    ⟨measurable_parabola representatives, rfl⟩
  have hhull := (h X μ hfin (signedLifts representatives) (measurable_signedLifts representatives)).1
  have hpre := hhull.preimage hpres.quasiMeasurePreserving
  rw [parabola_preimage_convexHull] at hpre
  exact representatives_not_nullMeasurable hpre
