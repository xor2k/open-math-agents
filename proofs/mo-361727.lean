import OMAStatements.S_mo_361727

open OMA.S_mo_361727

theorem OMA.solution : type_of% @OMA.S_mo_361727.main := by
  intro G _ P
  constructor
  · intro g x y
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, ((p : G) * x)⁻¹ * y, ?_, ?_⟩
      · calc
          (((p : G) * x)⁻¹ * y) * g =
              ((p : G) * x)⁻¹ * (y * g * y⁻¹) * y := by group
          _ = ((p : G) * x)⁻¹ * ((p : G) * (x * g * x⁻¹) * (p : G)⁻¹) * y := by
            rw [hp]
          _ = g * (((p : G) * x)⁻¹ * y) := by group
      · group
    · rintro ⟨p, c, hc, hy⟩
      refine ⟨p, ?_⟩
      rw [hy]
      calc
        (p : G) * (x * g * x⁻¹) * (p : G)⁻¹ =
            ((p : G) * x) * (g * c) * c⁻¹ * ((p : G) * x)⁻¹ := by group
        _ = ((p : G) * x) * (c * g) * c⁻¹ * ((p : G) * x)⁻¹ := by rw [hc]
        _ = ((p : G) * x * c) * g * ((p : G) * x * c)⁻¹ := by group
  · intro Ω ρ
    classical
    refine ⟨fun g => if h : g ∈ P then ρ ⟨g, h⟩ else 1, ?_, ?_⟩
    · intro p
      simp only [dif_pos p.property] <;> rfl
    · intro p g
      by_cases hg : g ∈ P
      · have hconj : (p : G) * g * (p : G)⁻¹ ∈ P :=
          P.mul_mem (P.mul_mem p.property hg) (P.inv_mem p.property)
        simp only [dif_pos hconj, dif_pos hg]
        have heq : (⟨(p : G) * g * (p : G)⁻¹, hconj⟩ : P) =
            p * (⟨g, hg⟩ : P) * p⁻¹ := by
          apply Subtype.ext
          rfl
        rw [heq, map_mul, map_mul, map_inv]
      · have hconj : (p : G) * g * (p : G)⁻¹ ∉ P := by
          intro h
          apply hg
          have hm := P.mul_mem (P.mul_mem (P.inv_mem p.property) h) p.property
          convert hm using 1 <;> group
        simp [dif_neg hconj, dif_neg hg]
