import OMAStatements.S_arxiv_2207_03642

open OMA.S_arxiv_2207_03642

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  obtain ⟨hσcont, hσmul⟩ := hσ
  constructor
  · have cocycle_iff (g h : M) :
        (τ (g * h) * σ (g * h) = (τ g * σ g) * action g (τ h * σ h)) ↔
          τ (g * h) = τ g * twist (fun g => action g) σ g (τ h) := by
      have hmul :
          (τ g * twist (fun g => action g) σ g (τ h)) * σ (g * h) =
            (τ g * σ g) * action g (τ h * σ h) := by
        rw [hσmul g h, map_mul]
        unfold twist
        group
      rw [← hmul, mul_left_inj]
    constructor
    · rintro ⟨hτcont, hτmul⟩
      exact ⟨hτcont.mul hσcont, fun g h => (cocycle_iff g h).2 (hτmul g h)⟩
    · rintro ⟨hprodcont, hprodmul⟩
      refine ⟨?_, fun g h => (cocycle_iff g h).1 (hprodmul g h)⟩
      have hcont : Continuous (fun g => (τ g * σ g) * (σ g)⁻¹) :=
        hprodcont.mul hσcont.inv
      simpa only [mul_inv_cancel_right] using hcont
  · funext g x
    unfold twist
    group
