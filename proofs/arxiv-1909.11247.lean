import OMAStatements.S_arxiv_1909_11247

open OMA.S_arxiv_1909_11247

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_11247.main := by
  intro R _ σ x y c hcentral hquad hadj hxy
  have hleft : σ * y = x * σ + c * y := by
    rw [hadj]
    calc
      σ * (σ * x * σ) = (σ * σ) * x * σ := by noncomm_ring
      _ = (1 + c * σ) * x * σ := by rw [hquad]
      _ = x * σ + c * (σ * x * σ) := by noncomm_ring
  have hright : y * σ = σ * x + c * y := by
    rw [hadj]
    calc
      σ * x * σ * σ = σ * x * (σ * σ) := by noncomm_ring
      _ = σ * x * (1 + c * σ) := by rw [hquad]
      _ = σ * x + σ * (x * c) * σ := by noncomm_ring
      _ = σ * x + (σ * c) * x * σ := by
        rw [← (hcentral x).eq, ← mul_assoc]
      _ = σ * x + c * (σ * x * σ) := by
        rw [← (hcentral σ).eq]
        noncomm_ring
  constructor
  · change σ * (x + y) = (x + y) * σ
    rw [mul_add, add_mul, hleft, hright]
    abel
  · change σ * (x * y) = (x * y) * σ
    calc
      σ * (x * y) = (σ * x * σ) * x * σ := by
        rw [hadj]
        noncomm_ring
      _ = (y * x) * σ := by rw [← hadj]
      _ = (x * y) * σ := by rw [hxy.eq]
