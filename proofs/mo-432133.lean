import OMAStatements.S_mo_432133

open OMA.S_mo_432133
open scoped BigOperators

lemma OMA.mo432133_scalar_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  change Fin 2 at z
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma OMA.mo432133_vector_cases (v : V) :
    v = ![0, 0] ∨ v = ![0, 1] ∨ v = ![1, 0] ∨ v = ![1, 1] := by
  rcases OMA.mo432133_scalar_cases (v 0) with h0 | h0 <;>
    rcases OMA.mo432133_scalar_cases (v 1) with h1 | h1
  · left
    funext i
    fin_cases i <;> assumption
  · right
    left
    funext i
    fin_cases i <;> assumption
  · right
    right
    left
    funext i
    fin_cases i <;> assumption
  · right
    right
    right
    funext i
    fin_cases i <;> assumption

lemma OMA.mo432133_nonzero (u : V) (i : Fin 2) (h : u i = 1) : u ≠ 0 := by
  intro hu
  have hz : u i = 0 := congrFun hu i
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  exact hne (h.symm.trans hz)

def OMA.mo432133_property (v u w : V) : Prop :=
  ∀ x y : V, (∑ i, u i * x i) = 1 →
    (∑ i, w i * y i) = 1 → x = v ∨ y = v ∨ x + y = v

set_option maxHeartbeats 2000000 in
lemma OMA.mo432133_certificates :
    OMA.mo432133_property ![0, 1] ![0, 1] ![1, 1] ∧
    OMA.mo432133_property ![1, 0] ![1, 0] ![1, 1] ∧
    OMA.mo432133_property ![1, 1] ![1, 0] ![0, 1] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    unfold OMA.mo432133_property
    intro x y hx hy
    rcases OMA.mo432133_vector_cases x with rfl | rfl | rfl | rfl <;>
      rcases OMA.mo432133_vector_cases y with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exfalso
      revert hx
      rw [Fin.sum_univ_two] <;> decide
    | exfalso
      revert hy
      rw [Fin.sum_univ_two] <;> decide
    | apply Or.inr
      apply Or.inr
      funext i
      fin_cases i <;> decide

lemma OMA.mo432133_pair (v : V) :
    v = 0 ∨ ∃ u w : V, u ≠ 0 ∧ w ≠ 0 ∧ OMA.mo432133_property v u w := by
  rcases OMA.mo432133_certificates with ⟨h01, h10, h11⟩
  rcases OMA.mo432133_vector_cases v with rfl | rfl | rfl | rfl
  · left
    funext i
    fin_cases i <;> decide
  · exact Or.inr ⟨![0, 1], ![1, 1],
      OMA.mo432133_nonzero _ 1 rfl, OMA.mo432133_nonzero _ 0 rfl, h01⟩
  · exact Or.inr ⟨![1, 0], ![1, 1],
      OMA.mo432133_nonzero _ 0 rfl, OMA.mo432133_nonzero _ 0 rfl, h10⟩
  · exact Or.inr ⟨![1, 0], ![0, 1],
      OMA.mo432133_nonzero _ 0 rfl, OMA.mo432133_nonzero _ 1 rfl, h11⟩

theorem OMA.solution : type_of% @OMA.S_mo_432133.main := by
  intro A hA v
  rcases OMA.mo432133_pair v with hv | ⟨u, w, hu, hw, hpair⟩
  · exact Or.inl hv
  · obtain ⟨x, hx, hux⟩ := hA u hu 1
    obtain ⟨y, hy, hwy⟩ := hA w hw 1
    rcases hpair x y hux hwy with h | h | h
    · exact Or.inr (Or.inl (h ▸ hx))
    · exact Or.inr (Or.inl (h ▸ hy))
    · exact Or.inr (Or.inr ⟨x, hx, y, hy, h⟩)
