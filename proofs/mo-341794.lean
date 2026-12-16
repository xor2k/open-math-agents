import OMAStatements.S_mo_341794

open Set
open scoped ComplexConjugate
open OMA.S_mo_341794

namespace OMA.S_mo_341794_Proof

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private lemma conjHomeo_apply (z : ℂ) : conjHomeo z = star z := rfl

private lemma conjHomeo_symm_apply (z : ℂ) : conjHomeo.symm z = star z := rfl

private lemma mirrorChart_involutive (e : Chart X) :
    mirrorChart (mirrorChart e) = e := by
  ext x
  · simp [mirrorChart, conjHomeo_apply]
  · simp [mirrorChart, conjHomeo_symm_apply]
  · simp [mirrorChart]

private lemma mirrorCharts_involutive (A : Set (Chart X)) :
    mirrorCharts (mirrorCharts A) = A := by
  ext e
  simp only [mirrorCharts, mem_image]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    simpa [mirrorChart_involutive] using hd
  · intro he
    exact ⟨mirrorChart e, ⟨e, he, rfl⟩, mirrorChart_involutive e⟩

private noncomputable def mirrorAtlas (B : ComplexAtlas X) : ComplexAtlas X where
  charts := mirrorCharts B.charts
  covers x := by
    obtain ⟨e, he, hx⟩ := B.covers x
    exact ⟨mirrorChart e, ⟨e, he, rfl⟩, by simpa [mirrorChart] using hx⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩ z hz
    have hz' : star z ∈ domain e d id := by
      simpa [domain, mirrorChart, conjHomeo_apply, conjHomeo_symm_apply] using hz
    change DifferentiableAt ℂ (conj ∘ coord e d id ∘ conj) z
    exact differentiableAt_conj_conj_iff.mpr (B.compatible e he d hd (star z) hz')

private noncomputable def pushChart (f : X ≃ₜ Y) (d : Chart X) : Chart Y :=
  f.symm.toOpenPartialHomeomorph.trans d

private lemma coord_pushChart_right (f : Y ≃ₜ Z) (e : Chart X) (d : Chart Y) (g : X → Z) :
    coord e (pushChart f d) g = coord e d (f.symm ∘ g) := rfl

private lemma domain_pushChart_right (f : Y ≃ₜ Z) (e : Chart X) (d : Chart Y) (g : X → Z) :
    domain e (pushChart f d) g = domain e d (f.symm ∘ g) := by
  ext z
  simp [domain, pushChart]

private lemma coord_pushChart_left (f : X ≃ₜ Y) (e : Chart X) (d : Chart Z) (g : Y → Z) :
    coord (pushChart f e) d g = coord e d (g ∘ f) := rfl

private lemma domain_pushChart_left (f : X ≃ₜ Y) (e : Chart X) (d : Chart Z) (g : Y → Z) :
    domain (pushChart f e) d g = domain e d (g ∘ f) := by
  ext z
  simp [domain, pushChart]

private noncomputable def pushAtlas (f : X ≃ₜ Y) (A : ComplexAtlas X) : ComplexAtlas Y where
  charts := pushChart f '' A.charts
  covers y := by
    obtain ⟨d, hd, hy⟩ := A.covers (f.symm y)
    exact ⟨pushChart f d, ⟨d, hd, rfl⟩, by simpa [pushChart] using hy⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩ z hz
    rw [domain_pushChart_left, domain_pushChart_right] at hz
    rw [coord_pushChart_left, coord_pushChart_right]
    have hcomp : f.symm ∘ (id ∘ f) = id := funext f.symm_apply_apply
    rw [hcomp] at hz ⊢
    exact A.compatible e he d hd z hz

end OMA.S_mo_341794_Proof

open OMA.S_mo_341794_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_341794.main := by
  intro S T _ _ _ _ _ _ _ _ A B f ⟨m, hm⟩
  refine ⟨mirrorAtlas B, pushAtlas f A, m, (mirrorCharts_involutive B.charts).symm, ?_,
    f, Homeomorph.refl T, ?_, ?_, ?_⟩
  · rintro e he _ ⟨d, hd, rfl⟩
    rw [coord_pushChart_right, domain_pushChart_right]
    exact hm e he d hd
  · have hcomp : f.symm ∘ f = id := funext f.symm_apply_apply
    constructor
    · rintro e he _ ⟨d, hd, rfl⟩ z hz
      rw [domain_pushChart_right, hcomp] at hz
      rw [coord_pushChart_right, hcomp]
      exact A.compatible e he d hd z hz
    · rintro _ ⟨e, he, rfl⟩ d hd z hz
      rw [domain_pushChart_left, hcomp] at hz
      rw [coord_pushChart_left, hcomp]
      exact A.compatible e he d hd z hz
  · exact ⟨B.compatible, B.compatible⟩
  · have hEq : (⟨(f.symm.trans f).trans (Homeomorph.refl T),
        ((f.symm.trans f).trans (Homeomorph.refl T)).continuous⟩ : C(T, T)) =
        ContinuousMap.id T := by
      ext x
      simp
    rw [hEq]
