import OMAStatements.S_mo_281308

open Matrix OMA.S_mo_281308

theorem OMA.solution : type_of% @OMA.S_mo_281308.main := by
  intro K I _ _ _ _ n w F J ρ hF hJ hg hn
  let A := graded w F
  have ht (i : I) : (F * J i).trace = (A * ρ i).trace := by
    rw [← hg i]
    simp only [trace, diag_apply, mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rcases lt_trichotomy (w a) (w b) with h | h | h
    · simp [A, graded, hJ i b a h, h.ne]
    · simp [A, graded, h]
    · simp [A, graded, hF a b h, h.ne]
  have hs : ∀ v ∈ fixedSpace ρ, A.mulVecLin v ∈ fixedSpace ρ := by
    intro v hv i
    obtain ⟨j, hj⟩ := hn i
    change ρ i *ᵥ (graded w F *ᵥ v) = graded w F *ᵥ v
    rw [mulVec_mulVec, hj, ← mulVec_mulVec, hv j]
  refine ⟨hs, ?_⟩
  let T := (Fintype.card I : K)⁻¹ • ∑ i, (A * ρ i).mulVecLin
  have hT (v : Fin n → K) :
      T v = A.mulVecLin ((Fintype.card I : K)⁻¹ • ∑ i, (ρ i).mulVecLin v) := by
    simp only [T, LinearMap.smul_apply, LinearMap.sum_apply, mulVecLin_mul,
      LinearMap.comp_apply, map_smul, map_sum]
  have hr (v : Fin n → K) : T v ∈ fixedSpace ρ := by
    rw [hT]
    apply hs
    intro i
    change (ρ i).mulVecLin _ = _
    rw [map_smul, map_sum]
    congr 1
    have reindex : ∑ j, (ρ (i * j)).mulVecLin v = ∑ j, (ρ j).mulVecLin v :=
      Equiv.sum_comp (Equiv.mulLeft i) (fun j => (ρ j).mulVecLin v)
    simpa only [map_mul, mulVecLin_mul, LinearMap.comp_apply] using reindex
  have hc : (Fintype.card I : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : A.mulVecLin.restrict hs = T.restrict (fun v _ => hr v) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change A.mulVecLin v.val = T v.val
    have hv (i : I) : (ρ i).mulVecLin v.val = v.val := v.property i
    rw [hT]
    simp [hv, ← Nat.cast_smul_eq_nsmul K, smul_smul, hc]
  have ha : LinearMap.trace K (fixedSpace ρ) (A.mulVecLin.restrict hs) =
      (Fintype.card I : K)⁻¹ * ∑ i, (F * J i).trace := by
    rw [he, LinearMap.trace_restrict_eq_of_forall_mem _ T hr]
    simp only [T, map_smul, map_sum, smul_eq_mul, ht]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact Matrix.trace_toLin'_eq _
  refine ⟨ha, ht, ?_⟩
  intro h
  have hu (i : I) : (F * J i).trace = F.trace := by
    rw [ht, h, mul_one]
    simp [A, graded, trace]
  have heq : LinearMap.trace K (fixedSpace ρ) (A.mulVecLin.restrict hs) = F.trace := by
    rw [ha]
    simp [hu, nsmul_eq_mul, hc]
  exact ⟨heq, fun i => (hu i).trans heq.symm⟩
