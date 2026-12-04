import OMAStatements.S_mo_184499

open OMA.S_mo_184499

namespace Mo184499

noncomputable def mulRep : Representation ℝ ℂˣ ℂ :=
  (Algebra.lmul ℝ ℂ).toMonoidHom.comp (Units.coeHom ℂ)

lemma mulRep_apply (g : ℂˣ) (z : ℂ) : mulRep g z = (g : ℂ) * z := by
  rfl

lemma mulRep_irred : IsIrred mulRep := by
  classical
  refine ⟨inferInstance, ?_⟩
  intro W hW
  by_cases h : W = ⊥
  · exact Or.inl h
  · right
    have hex : ∃ w ∈ W, w ≠ 0 := by
      by_contra hn
      apply h
      apply bot_unique
      intro w hw
      have hwzero : w = 0 := by
        by_contra hne
        exact hn ⟨w, hw, hne⟩
      simp [hwzero]
    obtain ⟨w, hwW, hw⟩ := hex
    apply top_unique
    intro z _
    by_cases hz : z = 0
    · simp [hz]
    · let g := Units.mk0 (z / w) (div_ne_zero hz hw)
      have hg := hW g w hwW
      rw [mulRep_apply] at hg
      change z / w * w ∈ W at hg
      rwa [div_mul_cancel₀ _ hw] at hg

noncomputable def multiplicationMaps : Submodule ℝ (ℂ →ₗ[ℝ] ℂ) :=
  (Algebra.lmul ℝ ℂ).toLinearMap.range

lemma multiplicationMaps_invariant (g : ℂˣ) (f : ℂ →ₗ[ℝ] ℂ)
    (hf : f ∈ multiplicationMaps) : mulRep g ∘ₗ f ∈ multiplicationMaps := by
  change ∃ a : ℂ, Algebra.lmul ℝ ℂ a = f at hf
  obtain ⟨a, rfl⟩ := hf
  change ∃ b : ℂ, Algebra.lmul ℝ ℂ b = _
  refine ⟨(g : ℂ) * a, ?_⟩
  exact map_mul (Algebra.lmul ℝ ℂ) (g : ℂ) a

lemma multiplicationMaps_id : LinearMap.id ∈ multiplicationMaps := by
  change ∃ a : ℂ, Algebra.lmul ℝ ℂ a = _
  exact ⟨1, map_one (Algebra.lmul ℝ ℂ)⟩

lemma multiplicationMaps_ne_top : multiplicationMaps ≠ ⊤ := by
  intro h
  let p : ℂ →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ Complex.reCLM.toLinearMap
  have hp : p ∈ multiplicationMaps := by
    rw [h]
    exact Submodule.mem_top
  change ∃ a : ℂ, Algebra.lmul ℝ ℂ a = p at hp
  obtain ⟨a, ha⟩ := hp
  have hOne := LinearMap.congr_fun ha 1
  have hI := LinearMap.congr_fun ha Complex.I
  change a * 1 = ((1 : ℂ).re : ℂ) at hOne
  change a * Complex.I = (Complex.I.re : ℂ) at hI
  simp at hOne
  simp [hOne] at hI

end Mo184499

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184499.main) := by
  intro h
  exact Mo184499.multiplicationMaps_ne_top
    (h ℝ ℂˣ ℂ Mo184499.mulRep Mo184499.mulRep_irred Mo184499.multiplicationMaps
      Mo184499.multiplicationMaps_invariant Mo184499.multiplicationMaps_id)
