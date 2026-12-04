import OMAStatements.S_arxiv_2403_04911
open OMA.S_arxiv_2403_04911

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_04911.main := by
  intro d k hk
  have hdot : k ⬝ᵥ k ≠ 0 := by
    intro hz
    apply hk
    ext i
    have hs : ∑ j : Fin d, k j * k j = 0 := hz
    have hi : k i * k i ≤ ∑ j : Fin d, k j * k j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (k j)) (Finset.mem_univ i)
    simp only [hs] at hi
    change k i = 0
    nlinarith
  have happ (x : Fin d → ℝ) :
      leray k x = x - ((k ⬝ᵥ k)⁻¹ * (k ⬝ᵥ x)) • k := by
    simp [leray, dotProductBilin, smul_smul]
  have hker : LinearMap.ker (leray k) = Submodule.span ℝ {k} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      rw [happ, sub_eq_zero] at hx
      exact ⟨_, hx.symm⟩
    · rintro ⟨a, rfl⟩
      have hk0 : leray k k = 0 := by
        rw [happ, inv_mul_cancel₀ hdot, one_smul, sub_self]
      rw [map_smul, hk0, smul_zero]
  refine ⟨hker, ?_⟩
  have hr := LinearMap.finrank_range_add_finrank_ker (leray k)
  have hline : Module.finrank ℝ (Submodule.span ℝ {k}) = 1 := by
    exact finrank_span_singleton hk
  rw [hker, hline] at hr
  have hd : Module.finrank ℝ (Fin d → ℝ) = d := by simp
  rw [hd] at hr
  omega
