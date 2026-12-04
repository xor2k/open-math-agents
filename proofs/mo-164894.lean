import OMAStatements.S_mo_164894

open OMA.S_mo_164894
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_164894.main := by
  intro C _ _ _ _
  have factor : ∀ (X Y : C) (f : X ⟶ Y),
      ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y), SM i ∧ SE p ∧ i ≫ p = f := by
    intro X Y f
    refine ⟨X ⊞ Y, biprod.inl, biprod.fst ≫ f + biprod.snd, ?_, ?_, ?_⟩
    · exact ⟨biprod.fst, biprod.inl_fst⟩
    · refine ⟨biprod.inr, ?_⟩
      simp only [Preadditive.comp_add, ← Category.assoc, biprod.inr_fst,
        biprod.inr_snd, zero_comp, zero_add]
    · simp only [Preadditive.comp_add, ← Category.assoc, biprod.inl_fst,
        biprod.inl_snd, Category.id_comp, add_zero]
  have lift (A B X Y : C) (i : A ⟶ B) (p : X ⟶ Y) (hi : SM i) (hp : SE p) :
      Lifts i p := by
    obtain ⟨r, hr⟩ := hi
    obtain ⟨s, hs⟩ := hp
    intro a b h
    refine ⟨r ≫ a + (b - r ≫ a ≫ p) ≫ s, ?_, ?_⟩
    · simp only [Preadditive.comp_add, Preadditive.comp_sub, ← Category.assoc,
        hr, Category.id_comp, h, sub_self, zero_comp, add_zero]
    · simp only [Preadditive.add_comp, Category.assoc, hs, Category.comp_id]
      abel
  refine ⟨factor, ?_, ?_⟩
  · intro A B i
    constructor
    · intro hi X Y p hp
      exact lift A B X Y i p hi hp
    · intro hi
      obtain ⟨Z, j, q, hj, hq, heq⟩ := factor A B i
      obtain ⟨d, hd, _⟩ := hi Z B q hq j (𝟙 B) (by simpa using heq)
      obtain ⟨r, hr⟩ := hj
      exact ⟨d ≫ r, by rw [← Category.assoc, hd, hr]⟩
  · intro X Y p
    constructor
    · intro hp A B i hi
      exact lift A B X Y i p hi hp
    · intro hp
      obtain ⟨Z, j, q, hj, hq, heq⟩ := factor X Y p
      obtain ⟨d, _, hd⟩ := hp X Z j hj (𝟙 X) q (by simpa using heq.symm)
      obtain ⟨s, hs⟩ := hq
      exact ⟨s ≫ d, by rw [Category.assoc, hd, hs]⟩
