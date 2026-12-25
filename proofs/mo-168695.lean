import OMAStatements.S_mo_168695

open OMA.S_mo_168695 CategoryTheory

/- Spin d₂ propagation on mod-two homology classes lifting to integral homology. Assume compatibility with multiplication by eta, the row-zero pairing formula and a separating pairing. The row-one differential agrees with the transpose of Sq² on all lifts, hence everywhere for surjective reduction. No row-zero calculation or general lifting assertion. -/

theorem OMA.solution : type_of% @OMA.S_mo_168695.main := by
  intro I H K V W red eta d₀ d₁ sq low high sep coeff prod base
  have lift : ∀ x ∈ Set.range red, ∀ v, low (d₁ x) v = high x (sq v) := by
    rintro _ ⟨a, rfl⟩ v
    rw [prod, coeff, base]
  refine ⟨lift, ?_⟩
  intro sur
  refine ⟨d₁, fun x => lift x (sur x), ?_⟩
  intro d hd
  funext x
  apply sep
  intro v
  exact (hd x v).trans (lift x (sur x) v).symm
