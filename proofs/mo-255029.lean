import OMAStatements.S_mo_255029

open CategoryTheory CategoryTheory.Limits OMA.S_mo_255029

theorem OMA.solution : type_of% @OMA.S_mo_255029.main := by
  intro D _ _ A B e f
  have orbit_iff : EndpointOrbit e f ↔ ∃ h : e.V ≅ f.V,
      e.i ≫ h.hom ≫ f.p = 0 ∧ f.i ≫ h.inv ≫ e.p = 0 := by
    constructor
    · rintro ⟨a, b, h, ha, _⟩
      have ha_inv : f.i ≫ h.inv = a.inv ≫ e.i := by
        calc
          f.i ≫ h.inv = a.inv ≫ (a.hom ≫ f.i) ≫ h.inv := by simp
          _ = a.inv ≫ (e.i ≫ h.hom) ≫ h.inv := by rw [← ha]
          _ = a.inv ≫ e.i := by simp
      refine ⟨h, ?_, ?_⟩
      · rw [← Category.assoc, ha, Category.assoc, f.zero, comp_zero]
      · rw [← Category.assoc, ha_inv, Category.assoc, e.zero, comp_zero]
    · rintro ⟨h, hh, hh_inv⟩
      obtain ⟨a, ha⟩ := f.lift (e.i ≫ h.hom) (by simpa only [Category.assoc] using hh)
      obtain ⟨a', ha'⟩ := e.lift (f.i ≫ h.inv) (by simpa only [Category.assoc] using hh_inv)
      obtain ⟨b, hb⟩ := e.desc (h.hom ≫ f.p) hh
      obtain ⟨b', hb'⟩ := f.desc (h.inv ≫ e.p) hh_inv
      have : Mono e.i := e.mono_i
      have : Mono f.i := f.mono_i
      have : Epi e.p := e.epi_p
      have : Epi f.p := f.epi_p
      have aa' : a ≫ a' = 𝟙 A := by
        apply (cancel_mono e.i).1
        calc
          (a ≫ a') ≫ e.i = (a ≫ f.i) ≫ h.inv := by simp only [Category.assoc, ha']
          _ = (𝟙 A) ≫ e.i := by simp [ha]
      have a'a : a' ≫ a = 𝟙 A := by
        apply (cancel_mono f.i).1
        calc
          (a' ≫ a) ≫ f.i = (a' ≫ e.i) ≫ h.hom := by simp only [Category.assoc, ha]
          _ = (𝟙 A) ≫ f.i := by simp [ha']
      have bb' : b ≫ b' = 𝟙 B := by
        apply (cancel_epi e.p).1
        calc
          e.p ≫ (b ≫ b') = h.hom ≫ (f.p ≫ b') := by rw [← Category.assoc, hb, Category.assoc]
          _ = e.p ≫ 𝟙 B := by simp [hb']
      have b'b : b' ≫ b = 𝟙 B := by
        apply (cancel_epi f.p).1
        calc
          f.p ≫ (b' ≫ b) = h.inv ≫ (e.p ≫ b) := by rw [← Category.assoc, hb', Category.assoc]
          _ = f.p ≫ 𝟙 B := by simp [hb]
      exact ⟨⟨a, a', aa', a'a⟩, ⟨b, b', bb', b'b⟩, h, ha.symm, hb.symm⟩
  refine ⟨orbit_iff, fun vanishes => ⟨?_, ?_⟩⟩
  · rintro ⟨h⟩
    exact orbit_iff.mpr ⟨h, vanishes _, vanishes _⟩
  · rintro ⟨_, _, h, _, _⟩
    exact ⟨h⟩
