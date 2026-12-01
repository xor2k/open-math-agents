import OMAStatements.S_mo_153580

open OMA.S_mo_153580

theorem OMA.solution : type_of% @OMA.S_mo_153580.main := by
  intro Q A X _ _ _ ι K γ a Y Ygen mt H _ hgen hequiv
  constructor
  · apply Set.Subset.antisymm
    · rintro p ⟨z, hz, hp⟩
      obtain ⟨⟨x, b⟩, rfl⟩ := Quotient.exists_rep z
      change point ι K x b ∈ piece ι K Y a at hz
      change point ι K x (b * γ) = p at hp
      obtain ⟨y, hy, h⟩ := hz
      have hrel : uniformRel ι K (y, a) (x, b) := Quotient.exact h
      obtain ⟨q, k, hk, hx, hb⟩ := hrel
      refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, y, hy, ?_⟩
      rw [← hp]
      refine Quotient.sound (s := uniformSetoid ι K) ⟨q, 1, K.one_mem, hx, ?_⟩
      change b * γ = ι q * (a * k * γ) * 1
      change b = ι q * a * k at hb
      rw [hb]
      simp [mul_assoc]
    · intro p hp
      obtain ⟨k, y, hy, rfl⟩ := Set.mem_iUnion.mp hp
      refine ⟨point ι (commonLevel K γ) y (a * k), ?_, rfl⟩
      change point ι K y (a * k) ∈ piece ι K Y a
      refine ⟨y, hy, Quotient.sound (s := uniformSetoid ι K) ⟨1, k, k.property, ?_, ?_⟩⟩
      · change y = (1 : Q) • y
        simp
      · change a * (k : A) = ι 1 * a * k
        simp
  · intro k y hy x b h
    have hrel : uniformRel ι K (y, a * k * γ) (x, b) := Quotient.exact h.symm
    obtain ⟨q, l, hl, hx, hb⟩ := hrel
    refine ⟨q, ⟨l, hl⟩, hx, hb, ?_⟩
    change x = q • y at hx
    rw [hx, hequiv q y, hgen y hy]
