import OMAStatements.S_mo_455424

open OMA.S_mo_455424

theorem OMA.solution : type_of% @OMA.S_mo_455424.main := by
  intro X act
  constructor
  · rintro ⟨F, ⟨⟨hid, hcomp, hprod⟩, hact⟩, _⟩
    refine ⟨⟨F (A := .unit) (B := .nat) (fun _ => 0) ()⟩, ?_⟩
    rw [← hact]
    exact ⟨hid .nat, hcomp .nat .nat .nat, hprod⟩
  · rintro ⟨⟨x₀⟩, hid, hcomp, hprod⟩
    -- Both projections of a pair give the same result under any constant action.
    have constantAction (n : ℕ) (x y : X) :
        act (Function.const ℕ n) x = act (Function.const ℕ n) y := by
      obtain ⟨z, hz⟩ := hprod.2 (x, y)
      have hx : act fstCode z = x := congrArg Prod.fst hz
      have hy : act sndCode z = y := congrArg Prod.snd hz
      have onImage (f : ℕ → ℕ) :
          act (Function.const ℕ n) (act f z) = act (Function.const ℕ n) z :=
        (congrFun (hcomp f (Function.const ℕ n)) z).symm
      rw [← hx, ← hy]
      exact (onImage fstCode).trans (onImage sndCode).symm
    let point (n : ℕ) := act (Function.const ℕ n) x₀
    have mapPoint (g : ℕ → ℕ) (n : ℕ) : point (g n) = act g (point n) :=
      congrFun (hcomp (Function.const ℕ n) g) x₀
    let F : Maps X := fun {A B} =>
      match A, B with
      | .unit, .unit => fun _ _ => ()
      | .unit, .nat => fun f _ => point (f ())
      | .nat, .unit => fun _ _ => ()
      | .nat, .nat => act
    refine ⟨F, ⟨⟨?_, ?_, hprod⟩, rfl⟩, ?_⟩
    · intro A
      cases A
      · exact Subsingleton.elim _ _
      · exact hid
    · intro A B C f g
      cases C
      · exact Subsingleton.elim _ _
      · cases A <;> cases B
        · funext u
          change point (g (f ())) = point (g ())
          rw [Subsingleton.elim (f ()) ()]
        · funext u
          exact mapPoint g (f ())
        · have hf : g ∘ f = Function.const ℕ (g ()) := by
            funext n
            exact congrArg g (Subsingleton.elim (f n) ())
          rw [hf]
          funext x
          exact constantAction (g ()) x x₀
        · exact hcomp f g
    · intro G hG
      funext A B f
      cases A <;> cases B
      · exact Subsingleton.elim _ _
      · funext u
        -- Factor a constant endomorphism through the singleton to recover its point.
        have hfactor := congrFun (hG.1.2.1 .nat .unit .nat (fun _ => ()) f) x₀
        change G (A := .nat) (B := .nat) (Function.const ℕ (f ())) x₀ =
          G (A := .unit) (B := .nat) f (G (A := .nat) (B := .unit) (fun _ => ()) x₀) at hfactor
        rw [hG.2, Subsingleton.elim (G (A := .nat) (B := .unit) (fun _ => ()) x₀) u] at hfactor
        exact hfactor.symm
      · exact Subsingleton.elim _ _
      · exact congrFun hG.2 f
