import OMAStatements.S_mo_258066

namespace OMA.Mo258066

open OMA.S_mo_258066

-- Extend the table (4, m, 7) by adding three every period.
private def lift (m a : ℕ) : ℕ :=
  3 * (a / 3) + (if a % 3 = 0 then 4 else if a % 3 = 1 then m else 7)

private theorem kup_lift {m : ℕ} (hmin : 4 ≤ m) (hmax : m ≤ 7) :
    Kup 3 (lift m) := by
  refine ⟨?_, monotone_nat_of_le_succ ?_, ?_, rfl⟩
  · intro a
    unfold lift
    split_ifs <;> omega
  · intro a
    unfold lift
    split_ifs <;> omega
  · intro a
    unfold lift
    split_ifs <;> omega

private theorem lift_mod {m : ℕ} (hm : m % 3 = 1) (a : ℕ) :
    lift m a % 3 = 1 := by
  unfold lift
  split_ifs <;> omega

private theorem pd_zero_end {H : ℕ → ℕ} {a b : ℕ} (h : PD H a b 0) : b = H a := by
  cases h
  rfl

private theorem pd_one_end {H : ℕ → ℕ} {a b : ℕ} (h : PD H a b 1) : H a = H b := by
  cases h with
  | step _ _ h => exact pd_zero_end h

-- In the table (4, 7, 7), the function increases at every input congruent to one.
private theorem lift_seven_lt {b c : ℕ} (hbc : b < c) (hc : c % 3 = 1) :
    lift 7 b < lift 7 c := by
  unfold lift
  split_ifs <;> omega

private theorem bound_lift_seven : Bound (lift 7) 1 := by
  intro a b k h
  induction h with
  | proj => omega
  | @step a b k _ hb h ih =>
    have hk : k ≠ 1 := by
      intro he
      subst k
      exact (ne_of_lt (lift_seven_lt hb (lift_mod (by decide) a))) (pd_one_end h)
    omega

private theorem not_bound_lift_four : ¬ Bound (lift 4) 1 := by
  intro h
  -- The successive intervals are [0, 2), [2, 4), and the projective [4, 7).
  have hp : PD (lift 4) 0 2 2 := by
    refine PD.step (by decide) (by decide) ?_
    change PD (lift 4) 2 4 1
    refine PD.step (by decide) (by decide) ?_
    exact PD.proj 4
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (h 0 2 2 hp)

end OMA.Mo258066

open OMA.Mo258066 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258066.main) := by
  intro h
  have hmod (a : ℕ) : lift 7 a % 3 = lift 4 a % 3 :=
    (lift_mod (by decide) a).trans (lift_mod (by decide) a).symm
  exact not_bound_lift_four
    ((h 3 (by decide) (lift 7) (lift 4)
      (kup_lift (by decide) (by decide)) (kup_lift (by decide) (by decide)) hmod 1).mp
      bound_lift_seven)
