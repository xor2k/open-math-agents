import OMAStatements.S_arxiv_2012_15478

open Function OMA.S_arxiv_2012_15478

/-- A two-letter action fixing `c` commutes with the action by `c`. -/
private theorem commute_word {Q : Type} [Rack Q] (u v c : Q)
    (h : ex (ex c u) v = c) :
    Function.Commute (fun x => ex (ex x u) v) (fun x => ex x c) := by
  have distrib (x y z : Q) : ex (ex x y) z = ex (ex x z) (ex y z) :=
    Shelf.self_distrib
  intro x
  change ex (ex (ex x c) u) v = ex (ex (ex x u) v) c
  rw [distrib x c u, distrib (ex x u) (ex c u) v, h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478.main := by
  intro Q _ a b c t ha hb R1 R2 R3
  let A := fun x : Q => ex x a
  let B := fun x : Q => ex x b
  let C := fun x : Q => ex x c
  let U := A ∘ B
  let V := B ∘ A
  change V c = c at R1
  change C (B (U^[t] a)) = b at R2
  change C (V^[t] b) = a at R3
  change U^[t] (exInv a c) = b ∧ exInv (U^[t] a) c = b ∧
    C (A (C a)) = a ∧ C (B (C b)) = b
  have undoWord : LeftInverse U V := by
    intro x
    change ex (ex (ex (ex x a) b) b) a = x
    rw [hb, ha]
  have undoC (x : Q) : exInv (C x) c = x := Rack.invAct_act_eq c x
  have redoC (x : Q) : C (exInv x c) = x := Rack.act_invAct_eq c x
  have commuteU : Function.Commute U C :=
    commute_word b a c ((congrArg U R1).symm.trans (undoWord c))
  have commuteV : Function.Commute V C := commute_word a b c R1
  have fromR3 : V^[t] b = exInv a c :=
    (undoC _).symm.trans (congrArg (fun x => exInv x c) R3)
  have P1 : U^[t] (exInv a c) = b := by
    rw [← fromR3]
    exact undoWord.iterate t b
  have shiftP1 : U^[t] a = C b := by
    calc
      U^[t] a = U^[t] (C (exInv a c)) := congrArg (U^[t]) (redoC a).symm
      _ = C (U^[t] (exInv a c)) := commuteU.iterate_left t _
      _ = C b := congrArg C P1
  have P2 : exInv (U^[t] a) c = b := by
    rw [shiftP1, undoC]
  have moveB : Semiconj B U V := fun _ => rfl
  have moveA : Semiconj A V U := fun _ => rfl
  -- Idempotence at a turns the word in R2 into a power of the action by ab.
  have rotatedR2 : V^[t + 1] (C a) = b := by
    calc
      V^[t + 1] (C a) = C (V^[t + 1] a) := commuteV.iterate_left (t + 1) a
      _ = C (V^[t] (B a)) := by
        rw [iterate_succ_apply]
        change C (V^[t] (B (ex a a))) = _
        rw [show ex a a = a from Quandle.fix]
      _ = C (B (U^[t] a)) := congrArg C ((moveB.iterate_right t a).symm)
      _ = b := R2
  have P3 : C (A (C a)) = a := by
    have h : C a = A (exInv a c) := calc
      C a = U^[t + 1] (V^[t + 1] (C a)) := (undoWord.iterate (t + 1) (C a)).symm
      _ = U^[t + 1] b := congrArg (U^[t + 1]) rotatedR2
      _ = U^[t] (A b) := by
        rw [iterate_succ_apply]
        change U^[t] (A (ex b b)) = _
        rw [show ex b b = b from Quandle.fix]
      _ = A (V^[t] b) := (moveA.iterate_right t b).symm
      _ = A (exInv a c) := congrArg A fromR3
    have involA : Involutive A := ha
    rw [h, involA _, redoC]
  have P4 : C (B (C b)) = b := by
    rw [← shiftP1]
    exact R2
  exact ⟨P1, P2, P3, P4⟩
