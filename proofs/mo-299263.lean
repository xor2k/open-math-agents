import OMAStatements.S_mo_299263

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_299263.main := by
  intro E _ _ _ A B hA hB
  have : CompleteSpace A := hA.completeSpace_coe
  have hCcl : IsClosed ((A ⊓ B : Submodule ℂ E) : Set E) := hA.inter hB
  have : CompleteSpace (A ⊓ B : Submodule ℂ E) := hCcl.completeSpace_coe
  set C : Submodule ℂ E := A ⊓ B with hCdef
  set B' : Submodule ℂ E := B ⊓ Cᗮ with hB'def
  have hB'cl : IsClosed (B' : Set E) := hB.inter (Submodule.isClosed_orthogonal C)
  have : CompleteSpace B' := hB'cl.completeSpace_coe
  set P := Aᗮ.starProjection with hP
  have hPA : ∀ a ∈ A, P a = 0 := fun a ha =>
    (Submodule.starProjection_apply_eq_zero_iff Aᗮ).2 (Submodule.le_orthogonal_orthogonal A ha)
  have hPmem : ∀ z, P z ∈ Aᗮ := fun z => Submodule.starProjection_apply_mem Aᗮ z
  have hPsup : ∀ z ∈ A ⊔ B, P z ∈ A ⊔ B := by
    intro z hz
    have h8 := Submodule.starProjection_add_starProjection_orthogonal (K := A) z
    have : P z = z - A.starProjection z := by rw [← h8]; simp [hP]
    rw [this]
    exact Submodule.sub_mem _ hz (Submodule.mem_sup_left (Submodule.starProjection_apply_mem A z))
  let T : B' →L[ℂ] E := P.comp B'.subtypeL
  have hTinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 ?_
    rintro ⟨x, hxB, hxC⟩ hx
    have hx' : P x = 0 := hx
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at hx'
    have : x ∈ C ⊓ Cᗮ := ⟨⟨hx', hxB⟩, hxC⟩
    rw [Submodule.inf_orthogonal_eq_bot] at this
    ext
    simpa using this
  have hrange : Set.range T = (((A ⊔ B) ⊓ Aᗮ : Submodule ℂ E) : Set E) := by
    ext y
    constructor
    · rintro ⟨⟨v, hvB, hvC⟩, rfl⟩
      exact ⟨hPsup v (Submodule.mem_sup_right hvB), hPmem v⟩
    · rintro ⟨hy1, hy2⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy1
      have hpc : C.starProjection b ∈ C := Submodule.starProjection_apply_mem C b
      refine ⟨⟨b - C.starProjection b, Submodule.sub_mem _ hb hpc.2,
        Submodule.sub_starProjection_mem_orthogonal b⟩, ?_⟩
      show P (b - C.starProjection b) = a + b
      rw [map_sub, hPA _ hpc.1, sub_zero]
      have : P (a + b) = a + b := Submodule.starProjection_eq_self_iff.2 hy2
      rw [map_add, hPA a ha, zero_add] at this
      exact this
  constructor
  · intro hcl
    have hrcl : IsClosed (Set.range T) := by
      rw [hrange]; exact hcl.inter (Submodule.isClosed_orthogonal A)
    obtain ⟨K, hK⟩ := T.antilipschitz_of_injective_of_isClosed_range hTinj hrcl
    refine ⟨K + 1, by positivity, fun v hvB hvC => ?_⟩
    have := T.bound_of_antilipschitz hK ⟨v, hvB, hvC⟩
    have h2 : ‖T ⟨v, hvB, hvC⟩‖ = ‖P v‖ := rfl
    have h3 : ‖(⟨v, hvB, hvC⟩ : B')‖ = ‖v‖ := rfl
    rw [h2, h3] at this
    nlinarith [norm_nonneg (P v)]
  · rintro ⟨c, hc, hbound⟩
    have hK : AntilipschitzWith (Real.toNNReal c) T := by
      refine T.antilipschitz_of_bound fun x => ?_
      rw [Real.coe_toNNReal _ hc.le]
      exact hbound x.1 x.2.1 x.2.2
    have hrcl : IsClosed (Set.range T) := hK.isClosed_range T.uniformContinuous
    rw [hrange] at hrcl
    refine closure_subset_iff_isClosed.1 ?_
    intro x hx
    have hPx : P x ∈ closure (((A ⊔ B) ⊓ Aᗮ : Submodule ℂ E) : Set E) := by
      have := image_closure_subset_closure_image P.continuous ⟨x, hx, rfl⟩
      refine closure_mono ?_ this
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hPsup z hz, hPmem z⟩
    rw [hrcl.closure_eq] at hPx
    have h8 := Submodule.starProjection_add_starProjection_orthogonal (K := A) x
    rw [← h8]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.starProjection_apply_mem A x)) hPx.1
