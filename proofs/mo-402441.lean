import OMAStatements.S_mo_402441

open OMA.S_mo_402441

namespace OMA_Helpers

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {σ τ : K →+* ℂ}

noncomputable def conjugate (h : ∀ k, τ k = star (σ k)) (x : Points σ A) :
    Points τ A := by
  refine ⟨fun a => star (x.val a), ?_⟩
  obtain ⟨z, o, s, m, k⟩ := x.property
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [z]
  · simp [o]
  · intro a b
    simp [s]
  · intro a b
    simp [m]
  · intro a
    simp [k, h]

theorem continuous_conjugate (h : ∀ k, τ k = star (σ k)) :
    Continuous (conjugate (A := A) h) := by
  have hc : Continuous (fun x : Points σ A => fun a : A => star (x.val a)) := by
    apply continuous_pi
    intro a
    exact ((continuous_apply a).comp continuous_subtype_val).star
  exact hc.subtype_mk (fun x => (conjugate h x).property)

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_402441.main := by
  intro K _ σ τ h
  have h' : ∀ k, σ k = star (τ k) := by
    intro k
    rw [h, star_star]
  refine ⟨fun A _ _ => {
    toFun := conjugate h
    invFun := conjugate h'
    left_inv := fun x => Subtype.ext (funext fun a => star_star (x.val a))
    right_inv := fun x => Subtype.ext (funext fun a => star_star (x.val a))
    continuous_toFun := continuous_conjugate h
    continuous_invFun := continuous_conjugate h'
  }, ?_, ?_⟩
  · intros
    rfl
  · intros
    rfl
