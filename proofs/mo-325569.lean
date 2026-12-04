import OMAStatements.S_mo_325569

open OMA.S_mo_325569
open CategoryTheory Bicategory

universe u

def oma325569WhiskerIso {C : Type u} [Bicategory.{u,u} C]
    {a b c : C} {f g : a ⟶ b} (e : f ≅ g) (r : b ⟶ c) :
    f ≫ r ≅ g ≫ r where
  hom := e.hom ▷ r
  inv := e.inv ▷ r
  hom_inv_id := by rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  inv_hom_id := by rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]

lemma oma325569Assoc {C : Type u} [Bicategory.{u,u} C]
    {a b c d : C} {f g : a ⟶ b} (η : f ⟶ g) (q : b ⟶ c) (r : c ⟶ d) :
    (α_ f q r).inv ≫ ((η ▷ q) ▷ r) ≫ (α_ g q r).hom =
      η ▷ (q ≫ r) := by
  simp

lemma oma325569Extend {C : Type u} [Bicategory.{u,u} C]
    {a b c d : C} {f g : a ⟶ b} {η : f ⟶ g} {q : b ⟶ c}
    (e : f ≫ q ≅ g ≫ q) (r : c ⟶ d)
    (h : (η ▷ q) ▷ r = e.hom ▷ r) :
    ∃ i : f ≫ (q ≫ r) ≅ g ≫ (q ≫ r), η ▷ (q ≫ r) = i.hom := by
  refine ⟨(α_ f q r).symm ≪≫ oma325569WhiskerIso e r ≪≫ α_ g q r, ?_⟩
  change η ▷ (q ≫ r) = (α_ f q r).inv ≫ ((e.hom ▷ r) ≫ (α_ g q r).hom)
  rw [← h, oma325569Assoc]

theorem OMA.solution : type_of% @OMA.S_mo_325569.main := by
  intro C _ _
  constructor
  · rintro ⟨hne, hob, har, hcell⟩ s d
    refine ⟨⟨d, Classical.choice ?_⟩, rfl⟩
    cases s with
    | empty =>
      exact hne
    | objects =>
      rcases d with ⟨a, b⟩
      obtain ⟨z, ⟨legs⟩⟩ := hob a b
      exact ⟨⟨z, legs⟩⟩
    | arrows =>
      rcases d with ⟨a, b, f, g⟩
      obtain ⟨z, q, ⟨i⟩⟩ := har a b f g
      exact ⟨⟨z, g ≫ q, q, i, Iso.refl _⟩⟩
    | cells =>
      rcases d with ⟨a, b, f, g, η, θ⟩
      obtain ⟨qz, q, ⟨e⟩⟩ := har a b f g
      obtain ⟨w, r, h⟩ := hcell a qz (f ≫ q) (g ≫ q) (η ▷ q) e.hom
      obtain ⟨i, hi⟩ := oma325569Extend e r h
      obtain ⟨v, t, ht⟩ :=
        hcell a w (f ≫ (q ≫ r)) (g ≫ (q ≫ r)) (η ▷ (q ≫ r)) (θ ▷ (q ≫ r))
      obtain ⟨j, hj⟩ := oma325569Extend i t (by rw [← hi])
      have heq : η ▷ ((q ≫ r) ≫ t) = θ ▷ ((q ≫ r) ≫ t) := by
        rw [← oma325569Assoc η (q ≫ r) t, ← oma325569Assoc θ (q ≫ r) t, ht]
      refine ⟨⟨v, g ≫ ((q ≫ r) ≫ t), (q ≫ r) ≫ t, j, Iso.refl _, ⟨?_, ?_⟩⟩⟩
      · simpa using hj
      · simpa using heq.symm.trans hj
  · intro hs
    have hc (s : Shape) (d : Diagram C s) : Nonempty (Cone C s d) := by
      obtain ⟨⟨d', c⟩, h⟩ := hs s d
      change d' = d at h
      subst d'
      exact ⟨c⟩
    refine ⟨hc .empty PUnit.unit, ?_, ?_, ?_⟩
    · intro a b
      obtain ⟨⟨z, legs⟩⟩ := hc .objects ⟨a, b⟩
      exact ⟨z, ⟨legs⟩⟩
    · intro a b f g
      obtain ⟨⟨z, p, q, i, j⟩⟩ := hc .arrows ⟨a, b, f, g⟩
      exact ⟨z, q, ⟨i ≪≫ j.symm⟩⟩
    · intro a b f g η θ
      obtain ⟨⟨z, p, q, i, j, h⟩⟩ := hc .cells ⟨a, b, f, g, η, θ⟩
      refine ⟨z, q, (cancel_mono j.hom).mp ?_⟩
      exact h.down.1.trans h.down.2.symm
