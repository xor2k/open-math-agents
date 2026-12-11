import OMAStatements.S_mo_138162

open Matrix
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_138162.main := by
  classical
  intro n m A₀ P A _ hfeas
  obtain ⟨y, hy⟩ := hfeas
  let v (i : Fin m) (p : Fin n × Fin n) : ℝ := A i p.1 p.2
  let d (p : Fin n × Fin n) : ℝ := (P - A₀) p.1 p.2
  obtain ⟨s, -, -, hspan, hind⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ v)
      (Set.empty_subset (Set.univ : Set (Fin m)))
  let S := s.toFinite.toFinset
  have hs : (S : Set (Fin m)) = s := s.toFinite.coe_toFinset
  rw [← hs] at hspan hind
  rw [Set.image_univ, Set.image_eq_range] at hspan
  have hy' : (∑ i, y i • A i) = P - A₀ :=
    eq_sub_of_add_eq (by simpa only [add_comm] using hy)
  have hd : (∑ i, y i • v i) = d := by
    funext p
    simpa only [Finset.sum_apply, Pi.smul_apply, v, d, Matrix.sum_apply, Matrix.smul_apply]
      using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M p.1 p.2) hy'
  have hmem : d ∈ Submodule.span ℝ (Set.range fun i : S => v i) := by
    rw [← hd]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hspan (Set.mem_range_self i))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  let B : Matrix (Fin n × Fin n) S ℝ := fun p i => v i p
  have hB : Function.Injective B.mulVec := Matrix.mulVec_injective_iff.mpr hind
  have hu : IsUnit (Bᵀ * B).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
      ← Matrix.conjTranspose_eq_transpose_of_trivial B,
      Matrix.ker_mulVecLin_conjTranspose_mul_self, LinearMap.ker_eq_bot,
      Matrix.coe_mulVecLin]
    exact hB
  have hBc : B *ᵥ c = d := by
    rw [← hc]
    funext p
    simp only [Matrix.mulVec, dotProduct, B, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  let x (i : Fin m) : ℝ := if hi : i ∈ S then c ⟨i, hi⟩ else 0
  have hx (i : S) : x i = c i := by simp [x, i.property]
  have hx0 (i : Fin m) (hi : i ∉ S) : x i = 0 := dif_neg hi
  refine ⟨S, x, hu, ?_, hx0, ?_⟩
  · intro i
    change x i = (((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ d) i
    rw [hx, ← hBc, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · have hsum : (∑ i, x i • v i) = d := by
      calc
        (∑ i, x i • v i) = ∑ i ∈ S, x i • v i :=
          (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
            rw [hx0 i hi, zero_smul])).symm
        _ = ∑ i : S, x i • v i := Finset.sum_subtype S (fun _ => Iff.rfl) _
        _ = d := by simpa only [hx] using hc
    have hmat : (∑ i, x i • A i) = P - A₀ := by
      ext j k
      simpa only [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, v, d]
        using congrFun hsum (j, k)
    rw [hmat]
    abel
