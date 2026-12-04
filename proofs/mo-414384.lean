import OMAStatements.S_mo_414384

open OMA.S_mo_414384

private def truth : F → Prop
  | .atom _ => False
  | .bot => False
  | .top => True
  | .neg a => ¬ truth a
  | .conj a b => truth a ∧ truth b
  | .disj a b => truth a ∨ truth b

private lemma sound {Γ Δ : List F} (h : PK Γ Δ) :
    (∀ a ∈ Γ, truth a) → (∀ a ∈ Δ, ¬ truth a) → False := by
  classical
  induction h
  case exL p _ ih =>
    exact fun hl hr => ih (fun a ha => hl a (p.mem_iff.mp ha)) hr
  case exR p _ ih =>
    exact fun hl hr => ih hl (fun a ha => hr a (p.mem_iff.mp ha))
  all_goals
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, false_implies,
      implies_true, or_imp, forall_and, forall_eq, truth] at *
    tauto

theorem OMA.solution : type_of% @OMA.S_mo_414384.main := by
  intro h
  exact sound h (by simp) (by simp)
