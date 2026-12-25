import OMAStatements.S_mo_229976

open CategoryTheory CategoryTheory.Bicategory OMA.S_mo_229976

namespace OMA.P229976

variable {G H : Type} [Group G] [Group H] (X : XMod G H)

theorem ext2 {x y : Pt X} {f g : x ⟶ y} {e e2 : f ⟶ g} (h : v2 X e = v2 X e2) : e = e2 :=
  Subtype.ext h

@[simp] theorem v2_comp {x y : Pt X} {f g k : x ⟶ y} (e : f ⟶ g) (e2 : g ⟶ k) :
    v2 X (e ≫ e2 : f ⟶ k) = v2 X e2 * v2 X e := rfl

@[simp] theorem v2_id {x y : Pt X} (f : x ⟶ y) : v2 X (𝟙 f : f ⟶ f) = 1 := rfl

@[simp] theorem v2_wl {x y z : Pt X} (f : x ⟶ y) {g g2 : y ⟶ z} (e : g ⟶ g2) :
    v2 X (f ◁ e : f ≫ g ⟶ f ≫ g2) = X.act (Arr.val f) (v2 X e) := rfl

@[simp] theorem v2_wr {x y z : Pt X} {g g2 : x ⟶ y} (e : g ⟶ g2) (k : y ⟶ z) :
    v2 X (e ▷ k : g ≫ k ⟶ g2 ≫ k) = v2 X e := rfl

@[simp] theorem v2_assoc_hom {w x y z : Pt X} (f : w ⟶ x) (g : x ⟶ y) (k : y ⟶ z) :
    v2 X ((α_ f g k).hom : (f ≫ g) ≫ k ⟶ f ≫ g ≫ k) = 1 := rfl

@[simp] theorem v2_assoc_inv {w x y z : Pt X} (f : w ⟶ x) (g : x ⟶ y) (k : y ⟶ z) :
    v2 X ((α_ f g k).inv : f ≫ g ≫ k ⟶ (f ≫ g) ≫ k) = 1 := rfl

@[simp] theorem v2_left_hom {x y : Pt X} (f : x ⟶ y) : v2 X ((λ_ f).hom : 𝟙 x ≫ f ⟶ f) = 1 := rfl

@[simp] theorem v2_left_inv {x y : Pt X} (f : x ⟶ y) : v2 X ((λ_ f).inv : f ⟶ 𝟙 x ≫ f) = 1 := rfl

@[simp] theorem v2_right_hom {x y : Pt X} (f : x ⟶ y) : v2 X ((ρ_ f).hom : f ≫ 𝟙 y ⟶ f) = 1 := rfl

@[simp] theorem v2_right_inv {x y : Pt X} (f : x ⟶ y) : v2 X ((ρ_ f).inv : f ⟶ f ≫ 𝟙 y) = 1 := rfl

theorem prop2 {x y : Pt X} {f g : x ⟶ y} (e : f ⟶ g) : Arr.val g = X.t (v2 X e) * Arr.val f :=
  Subtype.property e

/-- The 2-isomorphism given by an element e of H. -/
def isoH {x y : Pt X} {f g : x ⟶ y} (e : H) (h : Arr.val g = X.t e * Arr.val f) : f ≅ g where
  hom := ⟨e, h⟩
  inv := ⟨e⁻¹, by rw [h, map_inv, inv_mul_cancel_left]⟩
  hom_inv_id := Subtype.ext (inv_mul_cancel e)
  inv_hom_id := Subtype.ext (mul_inv_cancel e)

@[simp] theorem v2_isoH_hom {x y : Pt X} {f g : x ⟶ y} (e : H) (h : Arr.val g = X.t e * Arr.val f) :
    v2 X ((isoH X e h).hom : f ⟶ g) = e := rfl

end OMA.P229976

open OMA.P229976

theorem OMA.solution : type_of% @OMA.S_mo_229976.main := by
  intro G H _ _ X B _
  refine ⟨?_, ?_, ?_⟩
  · intro F F2 g phi
    constructor
    · rintro ⟨s, hg, hphi⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b f
        beta_reduce
        rw [← hg a, ← hg b, ← hphi a b f]
        exact prop2 X (s.naturality f).hom
      · intro a b f f2 th
        beta_reduce
        have := congrArg (v2 X) (s.naturality_naturality th)
        simp only [v2_comp, v2_wl, v2_wr] at this
        rw [← hg a, ← hphi a b f, ← hphi a b f2]
        exact this
      · intro a
        beta_reduce
        have := congrArg (v2 X) (s.naturality_id a)
        simp only [v2_comp, v2_wl, v2_wr, v2_left_hom, v2_right_inv, one_mul] at this
        rw [← hg a, ← hphi a a (𝟙 a)]
        exact this
      · intro a b c f k
        beta_reduce
        have := congrArg (v2 X) (s.naturality_comp f k)
        simp only [v2_comp, v2_wl, v2_wr, v2_assoc_hom, v2_assoc_inv, one_mul, mul_one] at this
        rw [← hg a, ← hphi a c (f ≫ k), ← hphi a b f, ← hphi b c k]
        exact this
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨{ app := fun a => ⟨g a⟩
                naturality := fun {a b} f => isoH X (phi f) (h1 a b f)
                naturality_naturality := ?_
                naturality_id := ?_
                naturality_comp := ?_ }, fun a => rfl, fun a b f => rfl⟩
      · intro a b f f2 th
        apply ext2
        exact h2 a b f f2 th
      · intro a
        apply ext2
        have e := h3 a
        simp only [v2_comp, v2_wl, v2_wr, v2_left_hom, v2_right_inv, one_mul]
        exact e
      · intro a b c f k
        apply ext2
        have e := h4 a b c f k
        simp only [v2_comp, v2_wl, v2_wr, v2_assoc_hom, v2_assoc_inv, one_mul, mul_one]
        exact e
  · intro F F2 s s2 h
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨fun a => ?_, fun a b f => ?_⟩
      · rw [← hm a]
        exact prop2 X (m.app a)
      · have := congrArg (v2 X) (m.naturality f)
        simp only [v2_comp, v2_wl, v2_wr] at this
        rw [← hm a, ← hm b]
        exact this
    · rintro ⟨h1, h2⟩
      refine ⟨{ app := fun a => ⟨h a, h1 a⟩, naturality := ?_ }, fun a => rfl⟩
      intro a b f
      apply ext2
      exact h2 a b f
  · intro F F2 F3 s s2
    refine ⟨fun a => rfl, fun a b f => ?_⟩
    show (1 : H) * X.act (m0 s a) (v2 X (s2.naturality f).hom) * 1 * v2 X (s.naturality f).hom * 1 = _
    simp
