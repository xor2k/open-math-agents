import OMAStatements.S_mo_368793
open OMA.S_mo_368793
open Filter Topology

lemma mo368793_axis {f : P → ℂ} {L : P →L[ℂ] ℂ}
    (hf : HasFDerivAt f L 0)
    (h : ∀ᶠ p in 𝓝 (0 : P), crossing p ↔ f p = 0)
    (A : ℂ →L[ℂ] P) (ha : ∀ z, crossing (A z)) :
    L.comp A = 0 := by
  have ht : Tendsto A (𝓝 (0 : ℂ)) (𝓝 (0 : P)) := by
    simpa only [map_zero] using A.continuous.tendsto (0 : ℂ)
  have he : (f ∘ A) =ᶠ[𝓝 (0 : ℂ)] (fun _ : ℂ => (0 : ℂ)) := by
    filter_upwards [ht.eventually h] with z hz
    exact hz.mp (ha z)
  have hd : HasFDerivAt (f ∘ A) (L.comp A) 0 :=
    (show HasFDerivAt f L (A 0) by simpa only [map_zero] using hf).comp
      0 A.hasFDerivAt
  have hc : HasFDerivAt (fun _ : ℂ => (0 : ℂ)) 0 0 := hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (0 : ℂ)
  exact hd.unique (hc.congr_of_eventuallyEq he)

theorem OMA.solution : type_of% @OMA.S_mo_368793.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p u v hp
    have h₁ : p.1 ≠ 0 := fun h => hp (by simp [crossing, h])
    have h₂ : p.2 ≠ 0 := fun h => hp (by simp [crossing, h])
    dsimp only [omega]
    field_simp <;> ring
  · intro u v
    exact analyticAt_const
  · intro p u
    simp [omega, mul_comm]
  · intro p u hu
    apply Prod.ext
    · simpa [omega] using hu (0, 1)
    · simpa [omega] using hu (1, 0)
  · rintro (hn | ⟨f, L, _, hf, hL, he⟩)
    · exact (mem_of_mem_nhds hn) (by simp [crossing])
    · let A : ℂ →L[ℂ] P := ContinuousLinearMap.inl ℂ ℂ ℂ
      let B : ℂ →L[ℂ] P := ContinuousLinearMap.inr ℂ ℂ ℂ
      have hA := mo368793_axis hf he A (fun z => by simp [A, crossing])
      have hB := mo368793_axis hf he B (fun z => by simp [B, crossing])
      apply hL
      apply ContinuousLinearMap.ext
      intro p
      have hp : A p.1 + B p.2 = p := by simp [A, B]
      have h₁ : L (A p.1) = 0 := DFunLike.congr_fun hA p.1
      have h₂ : L (B p.2) = 0 := DFunLike.congr_fun hB p.2
      calc
        L p = L (A p.1 + B p.2) := congrArg L hp.symm
        _ = 0 := by rw [map_add, h₁, h₂, add_zero]
        _ = (0 : P →L[ℂ] ℂ) p := rfl
