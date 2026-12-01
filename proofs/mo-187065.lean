import OMAStatements.S_mo_187065

open Set MeasureTheory OMA.S_mo_187065

private theorem invariant_bounds (P : Set Plane) :
    (invariant P = -1 ↔ i P = 0) ∧
      (i P : ℤ)^2 + 3 * (i P : ℤ) ≤ invariant P + 1 := by
  have hi : 0 ≤ (i P : ℤ) := Int.natCast_nonneg _
  have hv : 0 ≤ (v P : ℤ) := Int.natCast_nonneg _
  have hprod : 0 ≤ (v P : ℤ) * (i P : ℤ) := mul_nonneg hv hi
  unfold invariant
  constructor
  · constructor
    · intro h
      have hzero : (i P : ℤ) = 0 := by nlinarith [sq_nonneg (i P : ℤ)]
      exact_mod_cast hzero
    · intro h
      simp [h]
  · linarith

theorem OMA.solution : type_of% @OMA.S_mo_187065.main := by
  refine ⟨fun P _ => invariant_bounds P, ?_⟩
  intro N
  let w : ℕ := N + 1
  let P : Set Plane := Icc (0 : ℝ) (w : ℝ) ×ˢ Icc (0 : ℝ) 1
  have hw : (0 : ℝ) < (w : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hinterior : interior P = Ioo (0 : ℝ) (w : ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    dsimp only [P]
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  have hP : IsLatticePolygon P := by
    refine ⟨?_, ⟨({0, (w : ℤ)} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ), ?_⟩⟩
    · rw [hinterior]
      exact (nonempty_Ioo.mpr hw).prod (nonempty_Ioo.mpr zero_lt_one)
    · have hcorners :
          lattice '' (({0, (w : ℤ)} : Set ℤ) ×ˢ ({0, 1} : Set ℤ)) =
            ({0, (w : ℝ)} : Set ℝ) ×ˢ ({0, 1} : Set ℝ) := by
        change (fun z : ℤ × ℤ => ((z.1 : ℝ), (z.2 : ℝ))) '' _ = _
        rw [← prod_image_image_eq (m₁ := fun x : ℤ => (x : ℝ))
          (m₂ := fun y : ℤ => (y : ℝ))]
        simp only [image_insert_eq, image_singleton, Int.cast_zero, Int.cast_one,
          Int.cast_natCast]
      rw [Finset.coe_product, Finset.coe_insert, Finset.coe_singleton,
        Finset.coe_insert, Finset.coe_singleton, hcorners, convexHull_prod,
        convexHull_pair, convexHull_pair, segment_eq_Icc hw.le,
        segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]
  have hi : i P = 0 := by
    have hempty : lattice ⁻¹' interior P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hz' : lattice z ∈ interior P := hz
      rw [hinterior] at hz'
      have hy : (z.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := hz'.2
      have hy0 : 0 < z.2 := by exact_mod_cast hy.1
      have hy1 : z.2 < 1 := by exact_mod_cast hy.2
      omega
    simp [i, hempty]
  refine ⟨P, hP, (invariant_bounds P).1.mpr hi, ?_, ?_⟩
  · have hfrontier : frontier P = P \ interior P :=
      (isClosed_Icc.prod isClosed_Icc : IsClosed P).frontier_eq
    have hfinite : (lattice ⁻¹' frontier P).Finite := by
      refine (finite_Icc (a := (0 : ℤ)) (b := (w : ℤ))).prod
        (finite_Icc (a := (0 : ℤ)) (b := (1 : ℤ))) |>.subset ?_
      intro z hz
      have hz' : lattice z ∈ frontier P := hz
      rw [hfrontier] at hz'
      have hx : (z.1 : ℝ) ∈ Icc (0 : ℝ) (w : ℝ) := hz'.1.1
      have hy : (z.2 : ℝ) ∈ Icc (0 : ℝ) 1 := hz'.1.2
      exact ⟨⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩,
        ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩⟩
    let bottom (k : Fin w) : ℤ × ℤ := ((k.val : ℤ), 0)
    have hinj : Function.Injective bottom := by
      intro j k h
      apply Fin.ext
      have hval : (j.val : ℤ) = (k.val : ℤ) := congrArg Prod.fst h
      exact_mod_cast hval
    have hbottom : range bottom ⊆ lattice ⁻¹' frontier P := by
      rintro _ ⟨k, rfl⟩
      change lattice (bottom k) ∈ frontier P
      rw [hfrontier, hinterior]
      have hk : (k.val : ℝ) ≤ (w : ℝ) := by exact_mod_cast k.isLt.le
      simp [P, lattice, bottom, mem_prod, hk]
    calc
      N ≤ w := Nat.le_succ N
      _ = (range bottom).ncard := by rw [ncard_range_of_injective hinj]; simp
      _ ≤ v P := ncard_le_ncard hbottom hfinite
  · change (N : ENNReal) ≤ (volume : Measure ℝ).prod volume
      (Icc (0 : ℝ) (w : ℝ) ×ˢ Icc (0 : ℝ) 1)
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simpa using (show (N : ENNReal) ≤ (w : ENNReal) by exact_mod_cast Nat.le_succ N)
