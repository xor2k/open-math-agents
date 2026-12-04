import OMAStatements.S_arxiv_1902_06560

open OMA.S_arxiv_1902_06560

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_06560.main := by
  intro G K _ _ H _ μ hμout hcos hμ ρ hρ
  constructor
  · rintro ⟨F, hF⟩
    have hrestrict (b : H) : F (b : G) = ρ b :=
      congrArg (fun f : H →* K => f b) hF
    refine ⟨F μ, ?_, ?_⟩
    · calc
        F μ ^ 2 = F (μ ^ 2) := (map_pow F μ 2).symm
        _ = ρ ⟨μ ^ 2, hμ⟩ := hrestrict ⟨μ ^ 2, hμ⟩
        _ = 1 := hρ
    · intro b
      rw [← hrestrict b, ← hrestrict]
      simp only [map_mul, map_inv]
  · rintro ⟨A, hA₂, hA⟩
    classical
    let s : H := ⟨μ ^ 2, hμ⟩
    let c (b : H) : H :=
      ⟨μ * (b : G) * μ⁻¹, Subgroup.Normal.conj_mem inferInstance _ b.property μ⟩
    have hs : ρ s = 1 := hρ
    have hcomm (b : H) : A * ρ b = ρ (c b) * A := by
      calc
        A * ρ b = (A * ρ b * A⁻¹) * A := by group
        _ = ρ (c b) * A := congrArg (fun z : K => z * A) (hA b)
    let f (g : G) : K :=
      if hg : g ∈ H then ρ ⟨g, hg⟩
      else ρ ⟨g * μ⁻¹, (hcos g).resolve_left hg⟩ * A
    have hf (b : H) : f (b : G) = ρ b := by
      dsimp only [f]
      rw [dif_pos b.property]
    have hfμ (b : H) : f ((b : G) * μ) = ρ b * A := by
      have hnot : (b : G) * μ ∉ H := by
        intro hb
        apply hμout
        simpa using H.mul_mem (H.inv_mem b.property) hb
      have hb : (⟨(b : G) * μ * μ⁻¹, (hcos ((b : G) * μ)).resolve_left hnot⟩ : H) = b := by
        apply Subtype.ext
        change (b : G) * μ * μ⁻¹ = (b : G)
        group
      dsimp only [f]
      rw [dif_neg hnot, hb]
    have hform (g : G) : (∃ a : H, g = (a : G)) ∨ (∃ a : H, g = (a : G) * μ) := by
      rcases hcos g with hg | hg
      · exact Or.inl ⟨⟨g, hg⟩, rfl⟩
      · refine Or.inr ⟨⟨g * μ⁻¹, hg⟩, ?_⟩
        change g = g * μ⁻¹ * μ
        group
    have hmul (x y : G) : f (x * y) = f x * f y := by
      rcases hform x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases hform y with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · change f ((a * b : H) : G) = f (a : G) * f (b : G)
        rw [hf, hf, hf, map_mul]
      · rw [← mul_assoc]
        change f (((a * b : H) : G) * μ) = f (a : G) * f ((b : G) * μ)
        rw [hfμ, hf, hfμ, map_mul, mul_assoc]
      · have hp : (a : G) * μ * (b : G) = (((a * c b : H) : G) * μ) := by
          change (a : G) * μ * (b : G) = (a : G) * (μ * (b : G) * μ⁻¹) * μ
          group
        rw [hp, hfμ, hfμ, hf, map_mul, mul_assoc, mul_assoc, hcomm]
      · have hp : (a : G) * μ * ((b : G) * μ) = ((a * c b * s : H) : G) := by
          change (a : G) * μ * ((b : G) * μ) =
            (a : G) * (μ * (b : G) * μ⁻¹) * μ ^ 2
          group
        rw [hp, hf, hfμ, hfμ, map_mul, map_mul, hs, mul_one]
        calc
          ρ a * ρ (c b) = ρ a * (ρ (c b) * (A * A)) := by rw [← pow_two, hA₂, mul_one]
          _ = ρ a * ((ρ (c b) * A) * A) := by rw [mul_assoc (ρ (c b))]
          _ = ρ a * ((A * ρ b) * A) := by rw [hcomm]
          _ = (ρ a * A) * (ρ b * A) := by simp only [mul_assoc]
    let F : G →* K :=
      { toFun := f
        map_one' := by
          change f ((1 : H) : G) = 1
          rw [hf, map_one]
        map_mul' := hmul }
    refine ⟨F, ?_⟩
    ext b
    exact hf b
