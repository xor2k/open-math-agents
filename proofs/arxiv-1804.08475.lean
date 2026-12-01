import OMAStatements.S_arxiv_1804_08475

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  let f : Γ → Equiv.Perm Y := fun s => a s * l (c s) * μ s
  have htransport (s : Γ) (g : G) : μ s * l g * (μ s)⁻¹ = l (σ s g) := by
    rw [hcompat s g]
    group
  have hcentral (s t : Γ) (g : G) : Commute (μ s * a t * (μ s)⁻¹) (l g) := by
    have hc := (hcomm t ((σ s).symm g)).conj (μ s)
    rw [htransport, MulEquiv.apply_symm_apply] at hc
    exact hc
  have hdefect (s t : Γ) :
      f s * f t * (f (s * t))⁻¹ =
        a s * (μ s * a t * (μ s)⁻¹) *
          l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹ := by
    calc
      _ = a s * (l (c s) * (μ s * a t * (μ s)⁻¹)) *
          ((μ s * l (c t)) * μ t) * (f (s * t))⁻¹ := by
        dsimp only [f]
        group
      _ = _ := by
        rw [(hcentral s t (c s)).eq.symm, hcompat s (c t)]
        dsimp only [f]
        simp only [map_mul, map_inv, mul_inv_rev]
        group
  constructor
  · rintro ⟨μ₀, hμ₀⟩ s t
    change ∀ r, μ₀ r = f r at hμ₀
    rw [← hdefect, ← hμ₀ s, ← hμ₀ t, ← hμ₀ (s * t), ← map_mul, mul_inv_cancel]
  · intro h
    have hf (s t : Γ) : f (s * t) = f s * f t :=
      (mul_inv_eq_one.mp ((hdefect s t).trans (h s t))).symm
    exact ⟨MonoidHom.mk' f hf, fun _ => rfl⟩
