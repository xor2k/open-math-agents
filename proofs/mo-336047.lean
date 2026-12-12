import OMAStatements.S_mo_336047

open OMA.S_mo_336047

namespace RestrictionEstimate

private lemma transfer {X : Type*} {Ω : Set X} {A : Set (X → ℝ)}
    {N : (X → ℝ) → ℝ} {f : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hex : ∃ F ∈ A, ∀ x : Ω, F x.1 = f x)
    (h : ∀ F ∈ A, (∀ x : Ω, F x.1 = f x) → b ≤ a * N F) :
    b ≤ a * restrictionNorm Ω A N f := by
  obtain ⟨F, hF, hf⟩ := hex
  rcases ha.eq_or_lt with rfl | ha
  · simpa only [zero_mul] using h F hF hf
  apply (div_le_iff₀' ha).mp
  unfold restrictionNorm
  refine le_csInf ?_ ?_
  · exact ⟨N F, F, hF, hf, rfl⟩
  rintro _ ⟨G, hG, hg, rfl⟩
  exact (div_le_iff₀' ha).mpr (h G hG hg)

end RestrictionEstimate

theorem OMA.solution : type_of% @OMA.S_mo_336047.main := by
  constructor
  · intro A B _ _ N N₁ N₂ M M₁ M₂ R E₁ E₂ C D C₁ C₂
      hC hD hC₁ _ _ hN₂ hM₁ _ hmul hE₁ hE₂ hR h₁ h₂ hprod f g
    calc
      M (f * g) = M (R (E₁ f * E₂ g)) := by rw [hmul, hE₁, hE₂]
      _ ≤ D * N (E₁ f * E₂ g) := hR _
      _ ≤ D * (C * N₁ (E₁ f) * N₂ (E₂ g)) :=
        mul_le_mul_of_nonneg_left (hprod _ _) hD
      _ ≤ D * (C * (C₁ * M₁ f) * (C₂ * M₂ g)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left (h₁ f) hC) (h₂ g) (hN₂ _)
            (mul_nonneg hC (mul_nonneg hC₁ (hM₁ f)))) hD
      _ = D * C * C₁ * C₂ * M₁ f * M₂ g := by ac_rfl
  · intro X Ω A₀ A₁ A₂ N N₁ N₂ C hC hN hN₁ hN₂ hclosed hprod f g hf hg
    have hnonneg : 0 ≤ restrictionNorm Ω A₁ N₁ f := by
      obtain ⟨F, hF, he⟩ := hf
      unfold restrictionNorm
      refine le_csInf ?_ ?_
      · exact ⟨N₁ F, F, hF, he, rfl⟩
      rintro _ ⟨H, _, _, rfl⟩
      exact hN₁ H
    apply RestrictionEstimate.transfer (mul_nonneg hC hnonneg) hg
    intro G hG eg
    rw [mul_right_comm C]
    apply RestrictionEstimate.transfer (mul_nonneg hC (hN₂ G)) hf
    intro F hF ef
    rw [mul_right_comm C]
    refine le_trans ?_ (hprod F hF G hG)
    unfold restrictionNorm
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨H, _, _, rfl⟩
      exact hN H
    · refine ⟨F * G, hclosed F hF G hG, ?_, rfl⟩
      intro x
      simp only [Pi.mul_apply, ef, eg]
