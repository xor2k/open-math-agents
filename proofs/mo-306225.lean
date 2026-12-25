import OMAStatements.S_mo_306225
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_306225

theorem OMA.solution : type_of% @OMA.S_mo_306225.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D _ _ S T
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro X Y ⟨e⟩ hX i f
      have hf : f ≫ e.inv = 0 := hX i (f ≫ e.inv)
      calc f = (f ≫ e.inv) ≫ e.hom := by simp [Category.assoc]
        _ = 0 ≫ e.hom := by rw [hf]
        _ = 0 := Limits.zero_comp
    · intro k X hX i f
      let g0 : S.shiftObj (-k) (S.shiftObj (-i) T) ⟶ S.shiftObj (-k) (S.shiftObj k X) :=
        S.shiftHom (-k) f
      let e1 : S.shiftObj (-k + -i) T ≅ S.shiftObj (-k) (S.shiftObj (-i) T) :=
        (S.shift_add (-k) (-i) T).symm
      let e2 : S.shiftObj (-k) (S.shiftObj k X) ≅ X :=
        S.shift_add (-k) k X ≪≫ eqToIso (by rw [neg_add_cancel]) ≪≫ S.shift_zero X
      have h0 : e1.hom ≫ g0 ≫ e2.hom = 0 := by
        have hidx : -k + -i = -(i + k) := by ring
        let e1' : S.shiftObj (-(i + k)) T ≅ S.shiftObj (-k) (S.shiftObj (-i) T) :=
          eqToIso (by rw [hidx]) ≪≫ e1
        have := hX (i + k) (e1'.hom ≫ g0 ≫ e2.hom)
        calc e1.hom ≫ g0 ≫ e2.hom
            = eqToHom (by rw [hidx]) ≫ (e1'.hom ≫ g0 ≫ e2.hom) := by
              dsimp only [e1']; simp [Category.assoc]
          _ = eqToHom (by rw [hidx]) ≫ 0 := by rw [this]
          _ = 0 := Limits.comp_zero
      have hg0 : g0 = 0 := by
        calc g0 = e1.inv ≫ (e1.hom ≫ g0 ≫ e2.hom) ≫ e2.inv := by simp [Category.assoc]
          _ = e1.inv ≫ 0 ≫ e2.inv := by rw [h0]
          _ = 0 := by simp
      let e3 : S.shiftObj (-i) T ≅ S.shiftObj k (S.shiftObj (-k) (S.shiftObj (-i) T)) :=
        (S.shift_zero _).symm ≪≫ eqToIso (by rw [add_neg_cancel k]) ≪≫ (S.shift_add k (-k) _).symm
      let e4 : S.shiftObj k (S.shiftObj (-k) (S.shiftObj k X)) ≅ S.shiftObj k X :=
        S.shift_add k (-k) _ ≪≫ eqToIso (by rw [add_neg_cancel k]) ≪≫ S.shift_zero _
      have hnat : S.shiftHom k g0 ≫ (S.shift_add k (-k) _).hom =
          (S.shift_add k (-k) _).hom ≫ S.shiftHom (k + -k) f := S.shift_add_nat k (-k) f
      have hf0 : S.shiftHom (k + -k) f = 0 := by
        calc S.shiftHom (k + -k) f
            = (S.shift_add k (-k) _).inv ≫ S.shiftHom k g0 ≫ (S.shift_add k (-k) _).hom := by
              rw [hnat, Iso.inv_hom_id_assoc]
          _ = (S.shift_add k (-k) _).inv ≫ 0 ≫ (S.shift_add k (-k) _).hom := by
              rw [show g0 = 0 from hg0, S.shift_zero_hom]
          _ = 0 := by simp
      have htrans : ∀ (m : ℤ), m = 0 → S.shiftHom m f = 0 → S.shiftHom 0 f = 0 := by
        rintro m rfl hz; exact hz
      have hf0' : S.shiftHom 0 f = 0 := htrans (k + -k) (add_neg_cancel k) hf0
      calc f = (S.shift_zero _).inv ≫ (S.shift_zero _).hom ≫ f := by simp
        _ = (S.shift_zero _).inv ≫ S.shiftHom 0 f ≫ (S.shift_zero _).hom := by
              rw [S.shift_zero_nat]
        _ = 0 := by rw [hf0']; simp
    · intro X Y i r hir hY j f
      have hf : f ≫ i = 0 := hY j (f ≫ i)
      calc f = f ≫ (i ≫ r) := by rw [hir, Category.comp_id]
        _ = (f ≫ i) ≫ r := (Category.assoc _ _ _).symm
        _ = 0 ≫ r := by rw [hf]
        _ = 0 := Limits.zero_comp
    · intro A B C f g hexact hA hC i h
      have hhg : h ≫ g = 0 := hC i (h ≫ g)
      rcases hexact _ h hhg with ⟨a, ha⟩
      rw [← ha, hA i a, Limits.zero_comp]
  · intro D _ _ _ S A B
    ext X
    constructor
    · intro hAB
      constructor
      · intro i f
        have h := hAB i (S.shiftHom (-i) (biprod.fst : biprod A B ⟶ A) ≫ f)
        have := congrArg (fun k => S.shiftHom (-i) (biprod.inl : A ⟶ biprod A B) ≫ k) h
        rw [← Category.assoc, ← S.shift_comp, biprod.inl_fst, S.shift_id, Category.id_comp,
          Limits.comp_zero] at this
        exact this
      · intro i f
        have h := hAB i (S.shiftHom (-i) (biprod.snd : biprod A B ⟶ B) ≫ f)
        have := congrArg (fun k => S.shiftHom (-i) (biprod.inr : B ⟶ biprod A B) ≫ k) h
        rw [← Category.assoc, ← S.shift_comp, biprod.inr_snd, S.shift_id, Category.id_comp,
          Limits.comp_zero] at this
        exact this
    · rintro ⟨hA, hB⟩ i f
      have h1 : S.shiftHom (-i) (biprod.inl : A ⟶ biprod A B) ≫ f = 0 := hA i _
      have h2 : S.shiftHom (-i) (biprod.inr : B ⟶ biprod A B) ≫ f = 0 := hB i _
      have hid : S.shiftHom (-i) (biprod.fst : biprod A B ⟶ A) ≫
            S.shiftHom (-i) (biprod.inl : A ⟶ biprod A B) +
          S.shiftHom (-i) (biprod.snd : biprod A B ⟶ B) ≫
            S.shiftHom (-i) (biprod.inr : B ⟶ biprod A B) =
          𝟙 (S.shiftObj (-i) (biprod A B)) := by
        rw [← S.shift_comp, ← S.shift_comp, ← S.shift_add_hom, biprod.total, S.shift_id]
      calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
        _ = (S.shiftHom (-i) biprod.fst ≫ S.shiftHom (-i) biprod.inl +
              S.shiftHom (-i) biprod.snd ≫ S.shiftHom (-i) biprod.inr) ≫ f := by rw [hid]
        _ = S.shiftHom (-i) biprod.fst ≫ (S.shiftHom (-i) biprod.inl ≫ f) +
              S.shiftHom (-i) biprod.snd ≫ (S.shiftHom (-i) biprod.inr ≫ f) := by
            rw [Preadditive.add_comp, Category.assoc, Category.assoc]
        _ = 0 := by rw [h1, h2, Limits.comp_zero, Limits.comp_zero, add_zero]
  · intro D _ _ _ S T
    constructor
    · intro hgen X hnz
      by_contra hnone
      push Not at hnone
      exact hnz (hgen X hnone)
    · intro h X hX
      by_contra hnz
      rcases h X hnz with ⟨i, f, hf⟩
      exact hf (hX i f)
  · intro D _ _ S T H hdet hH X hX
    by_contra hnz
    rcases hdet X hnz with ⟨m, hm, hlift⟩
    rcases hH X hnz m hm with ⟨f, hf⟩
    rcases hlift f hf with ⟨i, g, hg⟩
    exact hg (hX i g)
  · intro D _ _ S Z hZ
    constructor
    · intro hgen X
      apply hgen X
      intro i f
      have hZ0 : 𝟙 Z = 0 := hZ.eq_of_src _ _
      have hsid : 𝟙 (S.shiftObj (-i) Z) = 0 := by
        rw [← S.shift_id (-i) Z, hZ0, S.shift_zero_hom]
      calc f = 𝟙 _ ≫ f := (Category.id_comp f).symm
        _ = 0 ≫ f := by rw [hsid]
        _ = 0 := Limits.zero_comp
    · intro hAll X _; exact hAll X
