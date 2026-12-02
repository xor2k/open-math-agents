import OMAStatements.S_mo_250188

namespace OMA.S_mo_250188

variable {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]
variable {φ : G →* MulAut A}

private def toSection (f : Cocycles φ) : Sections φ :=
  ⟨MonoidHom.mk' (fun g => ⟨f.val g, g⟩) (fun g h =>
    SemidirectProduct.ext (f.property.2 g h) rfl),
    fun _ => rfl, f.property.1⟩

private def toCocycle (s : Sections φ) : Cocycles φ :=
  ⟨fun g => (s.val g).left, s.property.2, fun g h => by
    simpa only [SemidirectProduct.mul_left, s.property.1 g] using
      congrArg SemidirectProduct.left (map_mul s.val g h)⟩

private theorem section_eq_of_left {s t : Sections φ}
    (h : ∀ g, (s.val g).left = (t.val g).left) : s = t := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  exact SemidirectProduct.ext (h g) ((s.property.1 g).trans (t.property.1 g).symm)

private theorem related_iff (s t : Sections φ) :
    CocycleRelated φ (toCocycle s) (toCocycle t) ↔ SectionRelated φ s t := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun g => SemidirectProduct.ext ?_ ?_⟩
    · simpa [toCocycle, s.property.1 g] using ha g
    · simp [s.property.1 g, t.property.1 g]
  · rintro ⟨a, ha⟩
    exact ⟨a, fun g => by
      simpa [toCocycle, s.property.1 g] using congrArg SemidirectProduct.left (ha g)⟩

private def quotientEquiv (φ : G →* MulAut A) :
    Quot (CocycleRelated φ) ≃ Quot (SectionRelated φ) where
  toFun := Quot.lift (fun f => Quot.mk _ (toSection f))
    (fun _ _ h => Quot.sound ((related_iff _ _).mp h))
  invFun := Quot.lift (fun s => Quot.mk _ (toCocycle s))
    (fun _ _ h => Quot.sound ((related_iff _ _).mpr h))
  left_inv := Quot.ind (fun _ => rfl)
  right_inv := Quot.ind (fun _ => congrArg (Quot.mk _) (section_eq_of_left fun _ => rfl))

end OMA.S_mo_250188

open OMA.S_mo_250188 in
theorem OMA.solution : type_of% @OMA.S_mo_250188.main := by
  intro A G _ _ _ _ φ
  refine ⟨quotientEquiv φ, ?_, ?_⟩
  · exact congrArg (Quot.mk _) (section_eq_of_left fun _ => rfl)
  · intro f s h
    exact congrArg (Quot.mk _) (section_eq_of_left fun g => (h g).symm)
