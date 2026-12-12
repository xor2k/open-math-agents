import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1

open Polynomial in
theorem OMA.avoid_lemma (W : Finset (Fin 3 → ℝ)) (hW : ∀ w ∈ W, w ≠ 0) :
    ∃ f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ w ∈ W, f w ≠ 0 := by
  let p : (Fin 3 → ℝ) → ℝ[X] := fun w => C (w 0) + C (w 1) * X + C (w 2) * X ^ 2
  have hp : ∀ w ∈ W, p w ≠ 0 := by
    intro w hw h
    apply hW w hw
    have h0 := congrArg (fun q => q.coeff 0) h
    have h1 := congrArg (fun q => q.coeff 1) h
    have h2 := congrArg (fun q => q.coeff 2) h
    simp [p, coeff_X, coeff_C, coeff_X_pow] at h0 h1 h2
    funext i
    fin_cases i <;> simp [h0, h1, h2]
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (W.biUnion (fun w => (p w).roots.toFinset))
  refine ⟨LinearMap.proj 0 + c • LinearMap.proj 1 + c ^ 2 • LinearMap.proj 2, ?_⟩
  intro w hw h
  apply hc
  rw [Finset.mem_biUnion]
  refine ⟨w, hw, ?_⟩
  rw [Multiset.mem_toFinset, mem_roots (hp w hw)]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at h
  simp only [p, IsRoot, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1.H1 := by
  intro V hv hpr
  obtain ⟨g, hg⟩ := OMA.avoid_lemma V hv
  obtain ⟨f, hf⟩ := OMA.avoid_lemma
    (((V ×ˢ V).filter (fun q => q.1 ≠ q.2)).image (fun q => g q.2 • q.1 - g q.1 • q.2)) (by
      intro w hw
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hw
      obtain ⟨⟨u, v⟩, ⟨⟨hu, hv'⟩, huv⟩, rfl⟩ := hw
      intro h0
      apply hpr u hu v hv' huv (g u / g v)
      have hgv := hg v hv'
      have : g v • u = g u • v := sub_eq_zero.mp h0
      rw [div_eq_mul_inv, mul_comm, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hgv, one_smul])
  refine ⟨f, g, hg, ?_⟩
  intro u hu v hv' huv
  by_contra hne
  have h := hf (g v • u - g u • v) (by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨u, v⟩, ⟨⟨hu, hv'⟩, hne⟩, rfl⟩)
  apply h
  simp only at huv
  rw [div_eq_div_iff (hg u hu) (hg v hv')] at huv
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith
