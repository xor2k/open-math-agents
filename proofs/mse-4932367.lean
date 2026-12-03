import OMAStatements.S_mse_4932367
import Mathlib

open OMA.S_mse_4932367

lemma extend_castSucc (n : ℕ) (M : Rule n) (q : Fin n) (b : Bool) :
    extend M (Fin.castSucc q) b =
      let (color, right, s) := M q b
      (color, right, s.map Fin.castSucc) := by
  have hlt : (Fin.castSucc q).val < n := by
    simp
  have hq : (⟨(Fin.castSucc q).val, hlt⟩ : Fin n) = q := by
    apply Fin.ext
    simp
  dsimp only [extend]
  rw [dif_pos hlt]
  change (let (color, right, s) := M ⟨(Fin.castSucc q).val, hlt⟩ b
      (color, right, s.map Fin.castSucc)) =
    let (color, right, s) := M q b
    (color, right, s.map Fin.castSucc)
  rw [hq]

lemma step_lift (n : ℕ) (M : Rule n) (c : Configuration n) :
    step (extend M) (lift c) = lift (step M c) := by
  cases c with
  | mk tape head state =>
    cases state with
    | none => rfl
    | some q =>
      change step (extend M) ⟨tape, head, some (Fin.castSucc q)⟩ =
        lift (step M ⟨tape, head, some q⟩)
      dsimp only [step]
      rw [extend_castSucc]
      rcases M q (tape head) with ⟨color, right, newState⟩
      rfl

lemma run_lift (n : ℕ) (M : Rule n) (c : Configuration n) (t : ℕ) :
    run (extend M) (lift c) t = lift (run M c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (extend M) (run (extend M) (lift c) t) = lift (step M (run M c t))
    rw [ih, step_lift]

lemma lift_state_eq_none (n : ℕ) (d : Configuration n) :
    (lift d).state = none ↔ d.state = none := by
  cases d with
  | mk tape head state =>
    cases state with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some q =>
      change some (Fin.castSucc q) = none ↔ some q = none
      constructor <;> intro h <;> cases h

theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := by
  intro n M c t
  refine ⟨run_lift n M c t, ?_⟩
  rw [run_lift n M c t]
  exact lift_state_eq_none n (run M c t)
