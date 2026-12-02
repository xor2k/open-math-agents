import OMAStatements.S_mo_77549

open Matrix
open scoped BigOperators

namespace OMA

private lemma moorePenrose_transpose {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = A) (hMP : OMA.S_mo_77549.IsMoorePenrose A B) :
    OMA.S_mo_77549.IsMoorePenrose A B.transpose := by
  rcases hMP with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      A * B.transpose * A = A.transpose * B.transpose * A.transpose := by rw [hA]
      _ = (A * B * A).transpose := by simp [Matrix.mul_assoc]
      _ = A.transpose := by rw [h1]
      _ = A := hA
  · calc
      B.transpose * A * B.transpose = B.transpose * A.transpose * B.transpose := by rw [hA]
      _ = (B * A * B).transpose := by simp [Matrix.mul_assoc]
      _ = B.transpose := by rw [h2]
  · calc
      (A * B.transpose).transpose = B * A.transpose := by simp
      _ = B * A := by rw [hA]
      _ = (B * A).transpose := h4.symm
      _ = (B * A.transpose).transpose := by rw [hA]
      _ = A * B.transpose := by simp
  · calc
      (B.transpose * A).transpose = A.transpose * B := by simp
      _ = A * B := by rw [hA]
      _ = (A * B).transpose := h3.symm
      _ = (A.transpose * B).transpose := by rw [hA]
      _ = B.transpose * A := by simp

private lemma moorePenrose_unique {n : ℕ} {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (h1 : OMA.S_mo_77549.IsMoorePenrose A B₁)
    (h2 : OMA.S_mo_77549.IsMoorePenrose A B₂) : B₁ = B₂ := by
  rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
  rcases h2 with ⟨h2a, h2b, h2c, h2d⟩
  have hAB : A * B₁ = A * B₂ := by
    calc
      A * B₁ = (A * B₁).transpose := h1c.symm
      _ = B₁.transpose * A.transpose := by simp
      _ = B₁.transpose * (A * B₂ * A).transpose := by rw [h2a]
      _ = B₁.transpose * A.transpose * B₂.transpose * A.transpose := by simp [Matrix.mul_assoc]
      _ = (A * B₁).transpose * (A * B₂).transpose := by simp [Matrix.mul_assoc]
      _ = (A * B₁) * (A * B₂) := by rw [h1c, h2c]
      _ = (A * B₁ * A) * B₂ := by simp [Matrix.mul_assoc]
      _ = A * B₂ := by rw [h1a]
  have hBA : B₁ * A = B₂ * A := by
    calc
      B₁ * A = (B₁ * A).transpose := h1d.symm
      _ = A.transpose * B₁.transpose := by simp
      _ = (A * B₂ * A).transpose * B₁.transpose := by rw [h2a]
      _ = A.transpose * B₂.transpose * A.transpose * B₁.transpose := by simp [Matrix.mul_assoc]
      _ = (B₂ * A).transpose * (B₁ * A).transpose := by simp [Matrix.mul_assoc]
      _ = (B₂ * A) * (B₁ * A) := by rw [h2d, h1d]
      _ = B₂ * (A * B₁ * A) := by simp [Matrix.mul_assoc]
      _ = B₂ * A := by rw [h1a]
  calc
    B₁ = B₁ * A * B₁ := h1b.symm
    _ = B₂ * A * B₁ := by rw [hBA]
    _ = B₂ * (A * B₁) := by simp [Matrix.mul_assoc]
    _ = B₂ * (A * B₂) := by rw [hAB]
    _ = B₂ * A * B₂ := by simp [Matrix.mul_assoc]
    _ = B₂ := h2b

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_77549.main := by
  intro n A B hPSD _ hMP
  dsimp only
  have hA : A.transpose = A := hPSD.isHermitian
  have hB : B.transpose = B :=
    (moorePenrose_unique hMP (moorePenrose_transpose hA hMP)).symm
  have hcomm : A * B = B * A := by
    calc
      A * B = (A * B).transpose := hMP.2.2.1.symm
      _ = B.transpose * A.transpose := by simp
      _ = B * A := by rw [hB, hA]
  rcases hMP with ⟨hABA, hBAB, _, _⟩
  let e : Fin n → ℝ := fun _ => 1
  constructor
  · intro hle
    refine ⟨(B * B) *ᵥ e, ?_, ?_⟩
    · have hAz : A *ᵥ ((B * B) *ᵥ e) = B *ᵥ e := by
        rw [Matrix.mulVec_mulVec]
        calc
          (A * (B * B)) *ᵥ e = ((A * B) * B) *ᵥ e := by rw [Matrix.mul_assoc]
          _ = ((B * A) * B) *ᵥ e := by rw [hcomm]
          _ = B *ᵥ e := by rw [hBAB]
      calc
        (A.transpose * A * A.transpose) *ᵥ ((B * B) *ᵥ e)
            = (A * A * A) *ᵥ ((B * B) *ᵥ e) := by rw [hA]
        _ = (A * A) *ᵥ (A *ᵥ ((B * B) *ᵥ e)) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (A * A) *ᵥ (B *ᵥ e) := by rw [hAz]
        _ = ((A * A) * B) *ᵥ e := by rw [Matrix.mulVec_mulVec]
        _ = (A * (A * B)) *ᵥ e := by rw [Matrix.mul_assoc]
        _ = (A * (B * A)) *ᵥ e := by rw [hcomm]
        _ = (A * B * A) *ᵥ e := by rw [Matrix.mul_assoc]
        _ = A *ᵥ e := by rw [hABA]
        _ = A.transpose *ᵥ e := by rw [hA]
    · have hAz : A.transpose *ᵥ ((B * B) *ᵥ e) = B *ᵥ e := by
        rw [hA, Matrix.mulVec_mulVec]
        calc
          (A * (B * B)) *ᵥ e = ((A * B) * B) *ᵥ e := by rw [Matrix.mul_assoc]
          _ = ((B * A) * B) *ᵥ e := by rw [hcomm]
          _ = B *ᵥ e := by rw [hBAB]
      simpa [hAz] using hle
  · rintro ⟨z, hz1, hz2⟩
    have hBe : B *ᵥ e = A.transpose *ᵥ z := by
      have h1 : B *ᵥ e = (B * B) *ᵥ (A *ᵥ e) := by
        calc
          B *ᵥ e = (B * A * B) *ᵥ e := by rw [hBAB]
          _ = (B * (A * B)) *ᵥ e := by rw [Matrix.mul_assoc]
          _ = (B * (B * A)) *ᵥ e := by rw [hcomm]
          _ = ((B * B) * A) *ᵥ e := by rw [Matrix.mul_assoc]
          _ = (B * B) *ᵥ (A *ᵥ e) := by rw [← Matrix.mulVec_mulVec]
      have h2 : A *ᵥ e = (A * A * A) *ᵥ z := by
        rw [hA] at hz1
        exact hz1.symm
      have h3 : (B * B) * (A * A * A) = A := by
        calc
          (B * B) * (A * A * A) = (B * (B * A)) * (A * A) := by simp [Matrix.mul_assoc]
          _ = (B * (A * B)) * (A * A) := by rw [hcomm]
          _ = ((B * A * B) * A) * A := by simp [Matrix.mul_assoc]
          _ = (B * A) * A := by rw [hBAB]
          _ = (A * B) * A := by rw [hcomm]
          _ = A := hABA
      calc
        B *ᵥ e = (B * B) *ᵥ (A *ᵥ e) := h1
        _ = (B * B) *ᵥ ((A * A * A) *ᵥ z) := by rw [h2]
        _ = ((B * B) * (A * A * A)) *ᵥ z := by rw [Matrix.mulVec_mulVec]
        _ = A *ᵥ z := by rw [h3]
        _ = A.transpose *ᵥ z := by rw [hA]
    simpa [e, hBe] using hz2
