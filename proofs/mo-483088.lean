import OMAStatements.S_mo_483088

open OMA.S_mo_483088
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_483088.main := by
  classical
  intro I rank A closed
  let s := fun r => Nat.rec (motive := fun _ => SeqN) (fun _ => 0) (advance (A r))
  refine ⟨fun r i => s r (i+1) i, ?_⟩
  intro x hx
  let r := rank x
  have good : ∀ n, ExtendsTo (A r) (s r n) n := by
    intro n
    induction n with
    | zero =>
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, hy, fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨y, hy, he⟩ := ih
      have ex : ∃ d, ExtendsTo (A r) (Function.update (s r n) n d) (n+1) := by
        refine ⟨y n, y, hy, ?_⟩
        intro i hi
        by_cases e : i = n
        · simp [e]
        · rw [Function.update_of_ne e]
          exact he i (by omega)
      change ExtendsTo (A r) (advance (A r) n (s r n)) (n+1)
      unfold advance
      simp only [dif_pos ex]
      exact Nat.find_spec ex
  have stable : ∀ n i, i < n → s r n i = s r (i+1) i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      by_cases e : i = n
      · subst i; rfl
      change advance (A r) n (s r n) i = _
      unfold advance
      rw [Function.update_of_ne e]
      exact ih i (by omega)
  apply closed
  intro n
  obtain ⟨y, hy, he⟩ := good n
  exact ⟨y, hy, fun i hi => (he i hi).trans (stable n i hi)⟩
