import OMAStatements.S_mo_477774

namespace OMA.S_mo_477774.Solution

private lemma parBij_ext {X Y : Type} {R S : ParBij X Y}
    (h : ∀ x y, R.rel x y ↔ S.rel x y) : R = S := by
  cases R
  cases S
  simp only [ParBij.mk.injEq]
  funext x y
  exact propext (h x y)

end OMA.S_mo_477774.Solution

open OMA.S_mo_477774.Solution

theorem OMA.solution : type_of% @OMA.S_mo_477774.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y R
    apply parBij_ext
    intro x y
    exact ⟨fun ⟨z, hz, hzy⟩ => hz ▸ hzy, fun hxy => ⟨x, rfl, hxy⟩⟩
  · intro X Y R
    apply parBij_ext
    intro x y
    exact ⟨fun ⟨z, hxz, hz⟩ => hz ▸ hxz, fun hxy => ⟨y, hxy, rfl⟩⟩
  · intro W X Y Z R S T
    apply parBij_ext
    intro w z
    exact ⟨fun ⟨y, ⟨x, hwx, hxy⟩, hyz⟩ => ⟨x, hwx, ⟨y, hxy, hyz⟩⟩,
           fun ⟨x, hwx, ⟨y, hxy, hyz⟩⟩ => ⟨y, ⟨x, hwx, hxy⟩, hyz⟩⟩
  · intro X Y R
    rfl
  · intro X
    apply parBij_ext
    intro x y
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · intro X Y Z R S
    apply parBij_ext
    intro z x
    exact ⟨fun ⟨y, hxy, hyz⟩ => ⟨y, hyz, hxy⟩,
           fun ⟨y, hyz, hxy⟩ => ⟨y, hxy, hyz⟩⟩
  · intro X Y R
    apply parBij_ext
    intro x y
    constructor
    · rintro ⟨x', ⟨y', hxy', hx'y'⟩, hx'y⟩
      have hxx' : x = x' := R.injective x x' y' hxy' hx'y'
      exact hxx' ▸ hx'y
    · intro hxy
      exact ⟨x, ⟨y, hxy, hxy⟩, hxy⟩
  · intro X Y Z R S
    apply parBij_ext
    intro x₁ x₃
    constructor
    · rintro ⟨x₂, ⟨y, hx₁y, hx₂y⟩, ⟨z, hx₂z, hx₃z⟩⟩
      have h12 : x₁ = x₂ := R.injective x₁ x₂ y hx₁y hx₂y
      have h23 : x₂ = x₃ := S.injective x₂ x₃ z hx₂z hx₃z
      subst h12
      subst h23
      exact ⟨x₁, ⟨z, hx₂z, hx₂z⟩, ⟨y, hx₁y, hx₁y⟩⟩
    · rintro ⟨x₂, ⟨z, hx₁z, hx₂z⟩, ⟨y, hx₂y, hx₃y⟩⟩
      have h12 : x₁ = x₂ := S.injective x₁ x₂ z hx₁z hx₂z
      have h23 : x₂ = x₃ := R.injective x₂ x₃ y hx₂y hx₃y
      subst h12
      subst h23
      exact ⟨x₁, ⟨y, hx₂y, hx₂y⟩, ⟨z, hx₁z, hx₁z⟩⟩
