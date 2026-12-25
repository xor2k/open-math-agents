import OMAStatements.S_mo_253866

/-!
Source: https://mathoverflow.net/questions/253866
Credit: @Kay0k1

Degree zero of the proposed fixed point construction for an ordinary
associative algebra with a discrete group acting by ring automorphisms.
Evaluation at one identifies equivariant bimodule endomorphisms with the
fixed center. The inverse and the composition law are computed explicitly.
This is the algebraic degree-zero model only, without higher operations,
derived fixed points or a topological rotation group.
-/

open OMA.S_mo_253866

theorem OMA.solution : type_of% @OMA.S_mo_253866.main := by
  intro R G _ _ ρ End Z
  have act (f : End) (x : R) : f.val x = x * f.val 1 := by
    simpa using f.property.2.1 x 1 1
  let ev : End → Z := fun f => ⟨f.val 1, by
    constructor
    · intro x
      rw [← act]
      simpa using f.property.2.1 1 1 x
    · intro g
      simpa using (f.property.2.2 g 1).symm⟩
  let back : Z → End := fun z => ⟨fun x => x*z.val, by
    refine ⟨fun x y => add_mul x y _, ?_, ?_⟩
    · intro a x b
      simp only [mul_assoc]
      rw [z.property.1 b]
    · intro g x
      rw [map_mul,z.property.2]⟩
  let e : End ≃ Z := ⟨ev,back,by
    intro f
    exact Subtype.ext (funext fun x => (act f x).symm),by
    intro z
    exact Subtype.ext (one_mul z.val)⟩
  refine ⟨e,fun _ => rfl,fun _ _ => rfl,?_⟩
  intro f k x
  change f.val (k.val x) = x * (k.val 1 * f.val 1)
  rw [act f,act k,mul_assoc]
