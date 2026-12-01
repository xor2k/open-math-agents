import OMAStatements.S_mo_27763

open OMA.S_mo_27763

private theorem dispatch_eq (k : ℕ) (b : Bool) :
    dispatch k b =
      (k / 2 + (if b then 0 else k % 2),
        k / 2 + (if b then k % 2 else 0),
        if k % 2 = 0 then b else !b) := by
  induction k using Nat.twoStepInduction generalizing b with
  | zero => cases b <;> rfl
  | one => cases b <;> rfl
  | more k ih _ =>
    have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
    have hmod : (k + 2) % 2 = k % 2 := by omega
    cases b <;> simp [dispatch, ih, hdiv, hmod, Nat.add_right_comm]

theorem OMA.solution : type_of% @OMA.S_mo_27763.main := by
  intro fresh coin c d t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [routed, split, ih]
    rcases split fresh coin c d t with ⟨p, q⟩
    simp [dispatch_eq]
