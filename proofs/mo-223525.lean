import OMAStatements.S_mo_223525

open OMA.S_mo_223525

namespace OMA.P_mo_223525

/-- At world `n`, a box quantifies over the worlds strictly below `n`. -/
private def holds : Formula → ℕ → Prop
  | .atom _, _ => False
  | .falsum, _ => False
  | .imp p q, n => holds p n → holds q n
  | .conj p q, n => holds p n ∧ holds q n
  | .box p, n => ∀ m < n, holds p m

private theorem propositionalValue_holds (p : Formula) (n : ℕ) :
    propositionalValue (fun q => holds q n) p = holds p n := by
  induction p with
  | atom | falsum | box => rfl
  | imp p q ihp ihq => simp only [propositionalValue, holds, ihp, ihq]
  | conj p q ihp ihq => simp only [propositionalValue, holds, ihp, ihq]

/-- Löb's axiom follows by strong induction below the given world. -/
private theorem holds_loeb (p : Formula) (n : ℕ) :
    holds (.imp (.box (.imp (.box p) p)) (.box p)) n := by
  intro h m
  refine Nat.strong_induction_on m (p := fun k => k < n → holds p k) ?_
  intro k ih hkn
  exact h k hkn (fun j hjk => ih j hjk (Nat.lt_trans hjk hkn))

/-- Co-necessitation preserves global truth because every world is accessible from its successor. -/
private theorem sound {b : Bool} {p : Formula} (h : Derivable b p) :
    ∀ n, holds p n := by
  induction h with
  | tautology p hp =>
    intro n
    rw [← propositionalValue_holds p n]
    exact hp _
  | distribution p q =>
    intro n himp hp m hm
    exact himp m hm (hp m hm)
  | loeb p => exact holds_loeb p
  | modusPonens _ _ ihimp ihp => exact fun n => ihimp n (ihp n)
  | necessitation _ ih => exact fun _ m _ => ih m
  | coNecessitation _ _ ih => exact fun n => ih (n + 1) n (Nat.lt_succ_self n)

end OMA.P_mo_223525

open OMA.P_mo_223525

/-- The fixed point is false at the terminal world and true at its successor. -/
theorem OMA.solution : type_of% @OMA.S_mo_223525.main := by
  intro Γ hΓ
  have fixed (n : ℕ) : holds Γ n ↔ ¬ holds Γ.box n :=
    ⟨(sound hΓ n).1, (sound hΓ n).2⟩
  have falseAtZero : ¬ holds Γ 0 := fun h =>
    (fixed 0).mp h (fun m hm => (Nat.not_lt_zero m hm).elim)
  have trueAtOne : holds Γ 1 :=
    (fixed 1).mpr (fun h => falseAtZero (h 0 (Nat.lt_succ_self 0)))
  constructor
  · exact fun h => falseAtZero (sound h 0)
  · exact fun h => sound h 1 trueAtOne
