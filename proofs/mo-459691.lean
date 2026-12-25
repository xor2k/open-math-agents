import OMAStatements.S_mo_459691
import Mathlib

namespace OMA_Helpers
open CategoryTheory CategoryTheory.Limits OMA.S_mo_459691

variable {A B : Type 1} [Category.{0} A] [Abelian A] [Category.{0} B] [Abelian B]

noncomputable def biIso (T : A ⥤ B) [T.Additive] (P Q : A) (R : B) (x : T.obj P ≅ R) :
    T.obj (P ⊞ Q) ≅ R ⊞ T.obj Q where
  hom := biprod.lift (T.map biprod.fst ≫ x.hom) (T.map biprod.snd)
  inv := biprod.desc (x.inv ≫ T.map biprod.inl) (T.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, ← T.map_comp, ← T.map_comp, ← T.map_add, biprod.total, T.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [← T.map_comp, ← T.map_comp_assoc]

theorem lift_aux (T : A ⥤ B) [T.Additive] {J P Q : A} {R K : B} (x : T.obj P ≅ R)
    (a : J ⟶ P) (b : J ⟶ Q) (s : T.obj J ⟶ K) (a' : K ⟶ R) (b' : K ⟶ T.obj Q)
    (ha : T.map a ≫ x.hom = s ≫ a') (hb : T.map b = s ≫ b') :
    s ≫ biprod.lift a' b' = T.map (biprod.lift a b) ≫ (biIso T P Q R x).hom := by
  apply biprod.hom_ext
  · simp [biIso, ← T.map_comp_assoc, ha]
  · simp [biIso, ← T.map_comp, hb]

theorem desc_aux (T : A ⥤ B) [T.Additive] {J P Q : A} {R K : B} (x : T.obj P ≅ R)
    (c : P ⟶ J) (e : Q ⟶ J) (t : T.obj J ⟶ K) (c' : R ⟶ K) (e' : T.obj Q ⟶ K)
    (hc : T.map c ≫ t = x.hom ≫ c') (he : T.map e ≫ t = e') :
    (biIso T P Q R x).hom ≫ biprod.desc c' (-e') = T.map (biprod.desc c (-e)) ≫ t := by
  rw [← cancel_epi (biIso T P Q R x).inv, Iso.inv_hom_id_assoc]
  apply biprod.hom_ext'
  · simp [biIso, ← T.map_comp_assoc, hc]
  · simp [biIso, ← T.map_comp_assoc, he]

theorem map_aux (T : A ⥤ B) [T.Additive] {P Q P' Q' : A} {R R' : B} (x : T.obj P ≅ R)
    (x' : T.obj P' ≅ R') (p : P ⟶ P') (q : Q ⟶ Q') (r : R ⟶ R')
    (h : T.map p ≫ x'.hom = x.hom ≫ r) :
    T.map (biprod.map p q) ≫ (biIso T P' Q' R' x').hom =
      (biIso T P Q R x).hom ≫ biprod.map r (T.map q) := by
  apply biprod.hom_ext
  · simp only [biIso, Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
    rw [← h, ← T.map_comp_assoc, biprod.map_fst, T.map_comp_assoc]
  · simp only [biIso, Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc]
    rw [← T.map_comp, biprod.map_snd, T.map_comp]

noncomputable def cplxIso (D : BGlue A) (E : BGlue B) (T : A ⥤ B) [T.Additive]
    (s : D.Js ⋙ T ≅ T ⋙ E.Js) (x : D.Xi ⋙ T ≅ T ⋙ E.Xi) (t : D.Jt ⋙ T ≅ T ⋙ E.Jt)
    (ha : ∀ F, T.map (D.a.app F) ≫ x.hom.app F = s.hom.app F ≫ E.a.app (T.obj F))
    (hb : ∀ F, T.map (D.b.app F) = s.hom.app F ≫ E.b.app (T.obj F))
    (hc : ∀ F, T.map (D.c.app F) ≫ t.hom.app F = x.hom.app F ≫ E.c.app (T.obj F))
    (he : ∀ F, T.map (D.e.app F) ≫ t.hom.app F = E.e.app (T.obj F)) (F : A) :
    (D.cplx.obj F).map T ≅ E.cplx.obj (T.obj F) :=
  ShortComplex.isoMk (s.app F) (biIso T (D.Xi.obj F) F (E.Xi.obj (T.obj F)) (x.app F)) (t.app F)
    (lift_aux T (x.app F) (D.a.app F) (D.b.app F) (s.hom.app F) (E.a.app (T.obj F))
      (E.b.app (T.obj F)) (ha F) (hb F))
    (desc_aux T (x.app F) (D.c.app F) (D.e.app F) (t.hom.app F) (E.c.app (T.obj F))
      (E.e.app (T.obj F)) (hc F) (he F))

variable (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

theorem map_pi (S : ShortComplex A) :
    T.map S.homologyπ ≫ (S.mapHomologyIso T).inv =
      (S.mapCyclesIso T).inv ≫ (S.map T).homologyπ := by
  let hl := S.leftHomologyData
  let hm := hl.map T
  have h1 : (S.mapHomologyIso T).inv = T.map hl.homologyIso.hom ≫ hm.homologyIso.inv := by
    rw [hl.mapHomologyIso_eq]; rfl
  have h2 : (S.mapCyclesIso T).inv = T.map hl.cyclesIso.hom ≫ hm.cyclesIso.inv := by
    rw [hl.mapCyclesIso_eq]; rfl
  have h3 : T.map S.homologyπ ≫ T.map hl.homologyIso.hom = T.map hl.cyclesIso.hom ≫ hm.π := by
    rw [← T.map_comp, hl.homologyπ_comp_homologyIso_hom, T.map_comp]; rfl
  rw [h1, h2]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hm.homologyIso.inv) h3).trans
    ((Category.assoc _ _ _).trans ((congrArg (T.map hl.cyclesIso.hom ≫ ·)
      hm.π_comp_homologyIso_inv).trans (Category.assoc _ _ _).symm)))

theorem nat_aux {S₁ S₂ : ShortComplex A} (φ : S₁ ⟶ S₂) {R₁ R₂ : ShortComplex B}
    (k₁ : S₁.map T ≅ R₁) (k₂ : S₂.map T ≅ R₂) (ψ : R₁ ⟶ R₂)
    (h : T.mapShortComplex.map φ ≫ k₂.hom = k₁.hom ≫ ψ) :
    T.map (ShortComplex.homologyMap φ) ≫ (S₂.mapHomologyIso T).inv ≫
        ShortComplex.homologyMap k₂.hom =
      ((S₁.mapHomologyIso T).inv ≫ ShortComplex.homologyMap k₁.hom) ≫
        ShortComplex.homologyMap ψ := by
  have h1 := ShortComplex.mapHomologyIso_inv_naturality φ T
  let a : S₁.map T ⟶ S₂.map T := T.mapShortComplex.map φ
  have h' : a ≫ k₂.hom = k₁.hom ≫ ψ := h
  have h3 : ShortComplex.homologyMap a ≫ ShortComplex.homologyMap k₂.hom =
      ShortComplex.homologyMap k₁.hom ≫ ShortComplex.homologyMap ψ := by
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, h']
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ShortComplex.homologyMap k₂.hom) h1).trans
      ((Category.assoc _ _ _).trans ((congrArg ((S₁.mapHomologyIso T).inv ≫ ·) h3).trans
        (Category.assoc _ _ _).symm)))

theorem key_aux (S : ShortComplex A) (R : ShortComplex B) (k : S.map T ≅ R) :
    ∃ z : T.obj S.cycles ⟶ R.cycles, z ≫ R.iCycles = T.map S.iCycles ≫ k.hom.τ₂ ∧
      T.map S.homologyπ ≫ ((S.mapHomologyIso T).inv ≫ ShortComplex.homologyMap k.hom) =
        z ≫ R.homologyπ := by
  have e1 : (S.mapCyclesIso T).inv ≫ (S.map T).iCycles = T.map S.iCycles :=
    (Iso.inv_comp_eq _).2 (S.mapCyclesIso_hom_iCycles T).symm
  refine ⟨(S.mapCyclesIso T).inv ≫ ShortComplex.cyclesMap k.hom, ?_, ?_⟩
  · rw [Category.assoc, ShortComplex.cyclesMap_i]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k.hom.τ₂) e1)
  · rw [Category.assoc, ← ShortComplex.homologyπ_naturality]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ShortComplex.homologyMap k.hom) (map_pi T S)).trans (Category.assoc _ _ _))

theorem isZero_part (E : BGlue B) (Y : B) (h1 : IsZero (E.Js.obj Y)) (h2 : IsZero (E.Xi.obj Y))
    (h3 : IsZero (E.Jt.obj Y)) : Nonempty (E.Phi.obj Y ≅ Y) := by
  let S := E.cplx.obj Y
  have hf : S.f = 0 := h1.eq_of_src _ _
  have hg : S.g = 0 := h3.eq_of_tgt _ _
  have i : E.Xi.obj Y ⊞ Y ≅ Y := ⟨biprod.snd, biprod.inr, by
    apply biprod.hom_ext
    · exact h2.eq_of_tgt _ _
    · simp, biprod.inr_snd⟩
  exact ⟨(ShortComplex.HomologyData.ofZeros S hf hg).left.homologyIso ≪≫ i⟩
end OMA_Helpers

open CategoryTheory CategoryTheory.Limits OMA.S_mo_459691 in
theorem OMA.solution : type_of% @OMA.S_mo_459691.main := by
  intro A B _ _ _ _ D E T _ _ _
  refine ⟨?_, ?_⟩
  · intro s x t ha hb hc he
    let κ := OMA_Helpers.cplxIso D E T s x t ha hb hc he
    let θ : D.Phi ⋙ T ≅ T ⋙ E.Phi := NatIso.ofComponents
      (fun F => ((D.cplx.obj F).mapHomologyIso T).symm ≪≫ ShortComplex.homologyMapIso (κ F)) (by
        intro F G f
        refine OMA_Helpers.nat_aux T (D.cplx.map f) (κ F) (κ G) (E.cplx.map (T.map f)) ?_
        apply ShortComplex.hom_ext
        · exact s.hom.naturality f
        · exact OMA_Helpers.map_aux T (x.app F) (x.app G) (D.Xi.map f) f (E.Xi.map (T.map f))
            (x.hom.naturality f)
        · exact t.hom.naturality f)
    have key : ∀ F, ∃ z : T.obj (D.cplx.obj F).cycles ⟶ (E.cplx.obj (T.obj F)).cycles,
          z ≫ (E.cplx.obj (T.obj F)).iCycles =
            T.map (D.cplx.obj F).iCycles ≫
              biprod.lift (T.map biprod.fst ≫ x.hom.app F) (T.map biprod.snd) ∧
          T.map (D.cplx.obj F).homologyπ ≫ θ.hom.app F =
            z ≫ (E.cplx.obj (T.obj F)).homologyπ :=
      fun F => OMA_Helpers.key_aux T (D.cplx.obj F) (E.cplx.obj (T.obj F)) (κ F)
    refine ⟨θ, key, ?_⟩
    intro θ' h
    ext F
    obtain ⟨z', h1', h2'⟩ := h F
    obtain ⟨z, h1, h2⟩ := key F
    have hz : z' = z :=
      (cancel_mono (E.cplx.obj (T.obj F)).iCycles).1 (h1'.trans h1.symm)
    subst hz
    exact (cancel_epi (T.map (D.cplx.obj F).homologyπ)).1 (h2'.trans h2.symm)
  · intro X h1 h2 h3
    have h := OMA_Helpers.isZero_part E (T.obj X) h1 h2 h3
    refine ⟨h, ?_⟩
    rintro hz hn ⟨i⟩
    obtain ⟨j⟩ := h
    exact hn (hz.of_iso (i ≪≫ j).symm)
