import OMAStatements.S_mo_332945
import Mathlib

namespace OMA_Helpers
open CategoryTheory OMA.S_mo_332945

lemma quot_id {C : Type} [Category.{0} C] (A : C) : Quot (𝟙 A) := by
  intro Z f _
  refine ⟨f, by simp, fun g hg => by simpa using hg⟩

lemma quot_uniq {C : Type} [Category.{0} C] {A B Z : C} {q : A ⟶ B} (hq : Quot q)
    {g g' : B ⟶ Z} (h : q ≫ g = q ≫ g') : g = g' := by
  have hd : Descends q (q ≫ g) := by
    intro T x y hxy
    rw [← Category.assoc, hxy, Category.assoc]
  exact (hq Z (q ≫ g) hd).unique rfl h.symm

lemma quot_comp {C : Type} [Category.{0} C] {A B : C} (L : A ⟶ A) (M : A ⟶ B) (hL : Quot L)
    (hs : ∀ (T : C) (x : T ⟶ A), ∃ (U : C) (p : U ⟶ T) (_ : Epi p) (z : U ⟶ A), z ≫ L = p ≫ x)
    (hM : Quot M) : Quot (L ≫ M) := by
  intro Z f hf
  have hfL : Descends L f := by
    intro T x y hxy
    apply hf
    rw [← Category.assoc, hxy, Category.assoc]
  obtain ⟨f1, hf1, -⟩ := hL Z f hfL
  have hf1M : Descends M f1 := by
    intro T x y hxy
    obtain ⟨U, p, hp, z, hz⟩ := hs T x
    obtain ⟨U2, p2, hp2, z2, hz2⟩ := hs U (p ≫ y)
    have := hp
    have := hp2
    have key : (p2 ≫ z) ≫ f = z2 ≫ f := by
      apply hf
      simp only [Category.assoc] at hz hz2 ⊢
      rw [reassoc_of% hz, reassoc_of% hz2, hxy]
    rw [← hf1] at key
    have : (p2 ≫ p) ≫ x ≫ f1 = (p2 ≫ p) ≫ y ≫ f1 := by
      simp only [Category.assoc] at key hz hz2 ⊢
      rw [← reassoc_of% hz, ← reassoc_of% hz2]
      exact key
    exact (cancel_epi (p2 ≫ p)).1 this
  obtain ⟨g, hg, -⟩ := hM Z f1 hf1M
  have hgf : (L ≫ M) ≫ g = f := by rw [Category.assoc, hg, hf1]
  refine ⟨g, hgf, fun g' hg' => ?_⟩
  have hg'' : (L ≫ M) ≫ g' = f := hg'
  apply quot_uniq hM
  apply quot_uniq hL
  simp only [← Category.assoc]
  rw [hg'', hgf]

end OMA_Helpers

open CategoryTheory OMA.S_mo_332945 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_332945.main := by
  intro C _ A L hL hs H hH n B q hq h1 h2
  have hI : ∀ n, Quot (iter L n) := by
    intro n
    induction n with
    | zero => exact quot_id A
    | succ k ih => exact quot_comp L _ hL hs ih
  obtain ⟨g, hg, -⟩ := hq A (iter L n) h1
  obtain ⟨h, hh, -⟩ := hI n B q h2
  have e1 : g ≫ h = 𝟙 B := quot_uniq hq (by rw [reassoc_of% hg, hh, Category.comp_id])
  have e2 : h ≫ g = 𝟙 A := quot_uniq (hI n) (by rw [reassoc_of% hh, hg, Category.comp_id])
  let e : B ≅ A := ⟨g, h, e1, e2⟩
  exact ⟨⟨e, hg⟩, hH B A e⟩
