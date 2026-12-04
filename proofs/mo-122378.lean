import OMAStatements.S_mo_122378

open OMA.S_mo_122378

def OMA.mo122378Label {X : Type} (f : X → ℝ × X × X) : List Bool → X → ℝ
  | [], x => (f x).1
  | false :: path, x => OMA.mo122378Label f path (f x).2.1
  | true :: path, x => OMA.mo122378Label f path (f x).2.2

theorem OMA.solution : type_of% @OMA.S_mo_122378.main := by
  intro X f
  refine ⟨fun x path => OMA.mo122378Label f path x, ?_, ?_⟩
  · intro x
    rfl
  · intro g hg
    funext x path
    induction path generalizing x with
    | nil =>
        exact congrArg (fun p : ℝ × adouble2Tree × adouble2Tree => p.1) (hg x)
    | cons b path ih =>
        cases b
        · change g x (false :: path) = OMA.mo122378Label f path (f x).2.1
          rw [← ih (f x).2.1]
          exact congrArg (fun p : ℝ × adouble2Tree × adouble2Tree => p.2.1 path) (hg x)
        · change g x (true :: path) = OMA.mo122378Label f path (f x).2.2
          rw [← ih (f x).2.2]
          exact congrArg (fun p : ℝ × adouble2Tree × adouble2Tree => p.2.2 path) (hg x)
