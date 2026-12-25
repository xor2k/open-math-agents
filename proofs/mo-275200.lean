import OMAStatements.S_mo_275200

/-!
Source: https://mathoverflow.net/questions/275200
Credit: @Kay0k1

Peripheral criterion for ideal points with nonzero integral translation character.
In meridian-longitude coordinates, compute every primitive kernel slope when
the longitude has zero translation, and characterize absence of longitudinal
slopes across a family. This obstructs Seifert surfaces but does not infer a
single boundary component from slope or construct the tree actions.
-/

open OMA.S_mo_275200

theorem OMA.solution : type_of% @OMA.S_mo_275200.main := by
  intro I m l hn
  have unit : ∀ b : ℤ, IsCoprime 0 b → IsUnit b := by
    intro b hb
    obtain ⟨x,y,h⟩ := hb
    simp only [mul_zero, zero_add] at h
    exact ⟨⟨b,y,by rw [mul_comm,h],h⟩,rfl⟩
  constructor
  · intro i hi a b hab
    have hm := (hn i).resolve_right (not_not.mpr hi)
    simp only [hi, mul_zero, add_zero, mul_eq_zero, hm, or_false]
    exact ⟨fun ha => ⟨ha, unit b (ha ▸ hab)⟩, And.left⟩
  · constructor
    · intro h i hi
      exact h ⟨i,0,1,⟨0,1,by norm_num⟩, rfl, by simp [hi]⟩
    · rintro h ⟨i,_,b,hb,rfl,he⟩
      simp only [zero_mul, zero_add] at he
      exact (mul_ne_zero (unit b hb).ne_zero (h i)) he
