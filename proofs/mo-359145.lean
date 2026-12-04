import OMAStatements.S_mo_359145

open OMA.S_mo_359145
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_359145.main := by
  classical
  intro X H _ _ _ eval heval hdim ε hε hε₁ C
  let K : Submodule ℝ H := Submodule.span ℝ (C : Set H)
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ C.finite_toSet
  have hK : K ≠ ⊤ := by
    intro h
    apply hdim
    apply FiniteDimensional.of_surjective K.subtype
    intro x
    have hx : x ∈ K := by simp [h]
    exact ⟨⟨x, hx⟩, rfl⟩
  have hperp : Kᗮ ≠ ⊥ := by
    intro h
    apply hK
    exact Submodule.orthogonal_eq_bot_iff.mp h
  obtain ⟨v, hv, hv₀⟩ : ∃ v : H, v ∈ Kᗮ ∧ v ≠ 0 := by
    by_contra! h
    apply hperp
    apply le_antisymm _ bot_le
    intro v hv
    simpa using h v hv
  let f : H := ‖v‖⁻¹ • v
  have hf : ‖f‖ = 1 := by
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
    simp [f, norm_smul, hvn.ne']
  have hfK : f ∈ Kᗮ := Kᗮ.smul_mem _ hv
  refine ⟨f, hf.le, ?_⟩
  intro c hc
  have hcK : c ∈ K := Submodule.subset_span hc
  have hic : ⟪c, f⟫ = 0 := hfK c hcK
  have hsq : ‖c - f‖ ^ 2 = ‖c‖ ^ 2 + 1 := by
    rw [norm_sub_sq_real, hic, hf]
    ring
  have hle : 1 ≤ ‖c - f‖ := by
    nlinarith [norm_nonneg (c - f), sq_nonneg ‖c‖]
  rw [dist_comm, dist_eq_norm]
  exact hε₁.trans_le hle
