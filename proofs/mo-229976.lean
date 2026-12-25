import OMAStatements.S_mo_229976

open OMA.S_mo_229976 CategoryTheory

private lemma cell_ext {G H : Type} [Group G] [Group H] (X : XMod G H)
    {p q : Pt X} {f g : p ⟶ q} {e1 e2 : f ⟶ g} (h : v2 X e1 = v2 X e2) : e1 = e2 :=
  Subtype.ext h

theorem OMA.solution : type_of% @OMA.S_mo_229976.main := by
  intro G H _ _ X B _
  refine ⟨?_, ?_, ?_⟩
  -- 1. StrongTrans ↔ IsTransition
  · intro F F2 g phi
    constructor
    · rintro ⟨s, hg, hphi⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b f
        have h : m0 s a * m1 F2 f = X.t (v2 X (s.naturality f).hom) * (m1 F f * m0 s b) :=
          (s.naturality f).hom.2
        rw [hg a, hg b, hphi a b f] at h
        exact h
      · intro a b f f2 th
        have h : v2 X (s.naturality f2).hom * v2 X (F.map₂ th) =
            X.act (m0 s a) (v2 X (F2.map₂ th)) * v2 X (s.naturality f).hom :=
          congrArg (v2 X) (s.naturality_naturality th)
        rw [hg a, hphi a b f, hphi a b f2] at h
        exact h
      · intro a
        have h : X.act (m0 s a) (v2 X (F2.mapId a).hom) * v2 X (s.naturality (𝟙 a)).hom =
            ((1 : H) * 1) * v2 X (F.mapId a).hom :=
          congrArg (v2 X) (s.naturality_id a)
        rw [one_mul, one_mul, hg a, hphi a a (𝟙 a)] at h
        exact h
      · intro a b c f k
        have h : X.act (m0 s a) (v2 X (F2.mapComp f k).hom) * v2 X (s.naturality (f ≫ k)).hom =
            (((((1 : H) * v2 X (s.naturality f).hom) * 1) * X.act (m1 F f)
              (v2 X (s.naturality k).hom)) * 1) * v2 X (F.mapComp f k).hom :=
          congrArg (v2 X) (s.naturality_comp f k)
        simp only [one_mul, mul_one, ← mul_assoc] at h
        rw [hg a, hphi a c (f ≫ k), hphi a b f, hphi b c k] at h
        exact h
    · rintro ⟨h1, h2, h3, h4⟩
      let s : F.StrongTrans F2 :=
        { app := fun a => ⟨g a⟩
          naturality := fun {a b} f =>
            { hom := ⟨phi f, h1 a b f⟩
              inv := ⟨(phi f)⁻¹, by
                change m1 F f * g b = X.t (phi f)⁻¹ * (g a * m1 F2 f)
                rw [h1 a b f, map_inv, inv_mul_cancel_left]⟩
              hom_inv_id := cell_ext X (by change (phi f)⁻¹ * phi f = 1; exact inv_mul_cancel _)
              inv_hom_id := cell_ext X (by change phi f * (phi f)⁻¹ = 1; exact mul_inv_cancel _) }
          naturality_naturality := fun {a b f f2} th => cell_ext X (h2 a b f f2 th)
          naturality_id := fun a => cell_ext X (by
            change X.act (g a) (v2 X (F2.mapId a).hom) * phi (𝟙 a) =
              ((1 : H) * 1) * v2 X (F.mapId a).hom
            rw [one_mul, one_mul]; exact h3 a)
          naturality_comp := fun {a b c} f k => cell_ext X (by
            change X.act (g a) (v2 X (F2.mapComp f k).hom) * phi (f ≫ k) =
              (((((1 : H) * phi f) * 1) * X.act (m1 F f) (phi k)) * 1) *
                v2 X (F.mapComp f k).hom
            simp only [one_mul, mul_one, ← mul_assoc]; exact h4 a b c f k) }
      exact ⟨s, fun _ => rfl, fun _ _ _ => rfl⟩
  -- 2. Modification ↔ h identities
  · intro F F2 s s2 h
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨?_, ?_⟩
      · intro a
        have hx : m0 s2 a = X.t (v2 X (m.app a)) * m0 s a := (m.app a).2
        rw [hm a] at hx
        exact hx
      · intro a b f
        have hx : v2 X (s2.naturality f).hom * X.act (m1 F f) (v2 X (m.app b)) =
            v2 X (m.app a) * v2 X (s.naturality f).hom :=
          congrArg (v2 X) (m.naturality f)
        rw [hm a, hm b] at hx
        exact hx
    · rintro ⟨h1, h2⟩
      let m : Pseudofunctor.StrongTrans.Modification s s2 :=
        { app := fun a => ⟨h a, h1 a⟩
          naturality := fun {a b} f => cell_ext X (h2 a b f) }
      exact ⟨m, fun _ => rfl⟩
  -- 3. Vertical composition formulas
  · intro F F2 F3 s s2
    refine ⟨fun _ => rfl, ?_⟩
    intro a b f
    have hval : v2 X ((s.vcomp s2).naturality f).hom =
        ((((1 : H) * X.act (m0 s a) (v2 X (s2.naturality f).hom)) * 1) *
          v2 X (s.naturality f).hom) * 1 := rfl
    rw [hval]; simp only [one_mul, mul_one]
