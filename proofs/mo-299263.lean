import OMAStatements.S_mo_299263

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_299263.main := by
  intro E _ _ _ A B hA hB
  let I := A ⊓ B
  let S := B ⊓ Iᗮ
  let T := (A ⊔ B) ⊓ Aᗮ
  let : CompleteSpace A := hA.completeSpace_coe
  let : CompleteSpace I := (hA.inter hB).completeSpace_coe
  let : CompleteSpace S := (hB.inter I.isClosed_orthogonal).completeSpace_coe
  let P := Aᗮ.starProjection
  let f : S →L[ℂ] E := P.comp S.subtypeL
  have hP_mem (x : E) : x - P x ∈ A := by
    rw [show P x = x - A.starProjection x from A.starProjection_orthogonal_val x,
      sub_sub_cancel]
    exact A.starProjection_apply_mem x
  have hP_zero {x : E} (hx : x ∈ A) : P x = 0 := by
    rw [show P x = x - A.starProjection x from A.starProjection_orthogonal_val x,
      A.starProjection_eq_self_iff.mpr hx, sub_self]
  have hP_sup (x : E) : P x ∈ A ⊔ B ↔ x ∈ A ⊔ B := by
    have hsub : x - P x ∈ A ⊔ B := (show A ≤ A ⊔ B from le_sup_left) (hP_mem x)
    constructor
    · intro hx
      simpa only [sub_add_cancel] using (A ⊔ B).add_mem hsub hx
    · intro hx
      simpa only [sub_sub_cancel] using (A ⊔ B).sub_mem hx hsub
  have hf_injective : Function.Injective f := by
    apply (LinearMap.ker_eq_bot (f := f.toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hx_zero : P (x : E) = 0 := hx
    have hxA : (x : E) ∈ A := by simpa only [hx_zero, sub_zero] using hP_mem x
    have hxI : (x : E) ∈ I ⊓ Iᗮ := ⟨⟨hxA, x.property.1⟩, x.property.2⟩
    rw [I.inf_orthogonal_eq_bot, Submodule.mem_bot] at hxI
    exact Subtype.ext hxI
  -- The image of the restricted projection is the part of the sum orthogonal to A.
  have hf_range : Set.range f = (T : Set E) := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      have hv : (v : E) ∈ A ⊔ B := (show B ≤ A ⊔ B from le_sup_right) v.property.1
      exact ⟨(hP_sup v).2 hv, Aᗮ.starProjection_apply_mem v⟩
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (Submodule.mem_inf.mp hx).1
      let u := I.starProjection b
      have hu : u ∈ I := I.starProjection_apply_mem b
      refine ⟨⟨b - u, B.sub_mem hb hu.2, I.sub_starProjection_mem_orthogonal b⟩, ?_⟩
      change P (b - u) = a + b
      have hfix : P (a + b) = a + b :=
        Aᗮ.starProjection_eq_self_iff.mpr (Submodule.mem_inf.mp hx).2
      rw [← hfix, map_sub, map_add, hP_zero hu.1, hP_zero ha, sub_zero, zero_add]
  have hpreimage : P ⁻¹' (T : Set E) = ((A ⊔ B : Submodule ℂ E) : Set E) := by
    ext x
    change P x ∈ T ↔ x ∈ A ⊔ B
    exact ⟨fun hx ↦ (hP_sup x).1 hx.1, fun hx ↦
      ⟨(hP_sup x).2 hx, Aᗮ.starProjection_apply_mem x⟩⟩
  have hclosed : IsClosed ((A ⊔ B : Submodule ℂ E) : Set E) ↔ IsClosed (Set.range f) := by
    rw [hf_range]
    refine ⟨fun h ↦ h.inter A.isClosed_orthogonal, ?_⟩
    intro h
    rw [← hpreimage]
    exact h.preimage P.continuous
  rw [hclosed, f.isClosed_range_iff_antilipschitz_of_injective hf_injective]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
    intro v hvB hvI
    let w : S := ⟨v, hvB, hvI⟩
    have hw := hK.le_mul_dist w 0
    simp only [dist_zero_right, map_zero] at hw
    change ‖v‖ ≤ (K : ℝ) * ‖P v‖ at hw
    exact hw.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rintro ⟨c, hc, h⟩
    refine ⟨⟨c, hc.le⟩, AntilipschitzWith.of_le_mul_dist ?_⟩
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact h _ (x - y).property.1 (x - y).property.2
