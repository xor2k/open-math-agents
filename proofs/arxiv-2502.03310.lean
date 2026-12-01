import OMAStatements.S_arxiv_2502_03310

open OMA.S_arxiv_2502_03310

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  let F := fixedSubgroup σ
  let K := H.comap F.subtype
  let descend : G ⧸ H → G ⧸ H := Quotient.map' σ (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    simpa only [map_mul, map_inv] using hH (a⁻¹ * b) hab)
  let includeFixed : F ⧸ K → G ⧸ H := Quotient.map' F.subtype (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact hab)
  have descend_mk (g : G) : descend (QuotientGroup.mk g) = QuotientGroup.mk (σ g) := rfl
  have includeFixed_mk (g : F) :
      includeFixed (QuotientGroup.mk g) = QuotientGroup.mk (g : G) := rfl
  refine ⟨descend, includeFixed, descend_mk, ?_, includeFixed_mk, ?_, ?_⟩
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [descend_mk, descend_mk, hσ g]
  · intro p q hpq
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    rw [includeFixed_mk, includeFixed_mk, QuotientGroup.eq] at hpq
    exact QuotientGroup.eq.mpr hpq
  have fixed_coset (g : G) :
      descend (QuotientGroup.mk g) = QuotientGroup.mk g ↔ coboundary σ g ∈ H := by
    rw [descend_mk, eq_comm, QuotientGroup.eq]
    rfl
  constructor
  · intro range_eq
    apply Set.Subset.antisymm
    · rintro _ ⟨h, hh, rfl⟩
      exact ⟨H.mul_mem (H.inv_mem hh) (hH h hh), ⟨h, rfl⟩⟩
    · rintro _ ⟨hg, g, rfl⟩
      have hq : QuotientGroup.mk g ∈ Set.range includeFixed := by
        rw [range_eq]
        exact (fixed_coset g).mpr hg
      obtain ⟨p, hp⟩ := hq
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
      rw [includeFixed_mk, QuotientGroup.eq] at hp
      have ha : σ (a : G) = a := a.property
      refine ⟨(a : G)⁻¹ * g, hp, ?_⟩
      simp [coboundary, ha, mul_assoc]
  · intro image_eq
    apply Set.Subset.antisymm
    · rintro _ ⟨p, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
      have ha : σ (a : G) = a := a.property
      change descend (includeFixed (QuotientGroup.mk a)) = includeFixed (QuotientGroup.mk a)
      rw [includeFixed_mk, descend_mk, ha]
    · intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hg : coboundary σ g ∈ H := (fixed_coset g).mp hq
      have h : coboundary σ g ∈ coboundary σ '' (H : Set G) := by
        rw [image_eq]
        exact ⟨hg, ⟨g, rfl⟩⟩
      obtain ⟨b, hb, hδ⟩ := h
      have hσg : σ g = g * coboundary σ g := by simp [coboundary]
      have hk : σ (g * b⁻¹) = g * b⁻¹ := by
        rw [map_mul, map_inv, hσg, ← hδ]
        simp [coboundary, mul_assoc]
      let a : F := ⟨g * b⁻¹, hk⟩
      refine ⟨QuotientGroup.mk a, ?_⟩
      rw [includeFixed_mk]
      exact QuotientGroup.mk_mul_of_mem g (H.inv_mem hb)
