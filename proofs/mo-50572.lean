import OMAStatements.S_mo_50572

open OMA.S_mo_50572

namespace OMA.Mo50572Proof

def graph : SwitchGraph (Fin 3) where
  edges x := if x = 2 then {2} else {x, x + 1}
  weights x y := if y = x then 1 else 0
  switches := {0, 1}
  next x b := if b then x + 1 else x
  target := 2
  weights_nonneg := by
    intro x y
    split <;> norm_num
  weights_zero := by
    intro x y hy
    by_cases h : y = x
    · subst y
      exfalso
      apply hy
      split <;> simp_all
    · simp [h]
  weights_sum := by
    intro x
    simp
  target_edges := by simp
  target_not_switch := by decide
  switch_edges := by
    intro x
    fin_cases x <;> decide

def stay : Policy (Fin 3) := fun _ => ⟨0, by constructor <;> norm_num⟩

def advance : Policy (Fin 3) := fun _ => ⟨1, by constructor <;> norm_num⟩

lemma initial_zero (r : Policy (Fin 3)) : hitWithin graph r 0 0 = 0 := by
  rfl

lemma initial_one (r : Policy (Fin 3)) : hitWithin graph r 0 1 = 0 := by
  rfl

lemma target_hit (r : Policy (Fin 3)) (n : ℕ) : hitWithin graph r n 2 = 1 := by
  cases n <;> rfl

lemma step_zero (r : Policy (Fin 3)) (n : ℕ) :
    hitWithin graph r (n + 1) 0 =
      (1 - (r 0 : ℝ)) * hitWithin graph r n 0 + (r 0 : ℝ) * hitWithin graph r n 1 := by
  rfl

lemma step_one (r : Policy (Fin 3)) (n : ℕ) :
    hitWithin graph r (n + 1) 1 =
      (1 - (r 1 : ℝ)) * hitWithin graph r n 1 + (r 1 : ℝ) * hitWithin graph r n 2 := by
  rfl

lemma stop_at_one (r : Policy (Fin 3)) (h : (r 1 : ℝ) = 0) (n : ℕ) :
    hitWithin graph r n 1 = 0 := by
  induction n with
  | zero => exact initial_one r
  | succ n ih => simp [step_one, h, ih]

lemma zero_reach (r : Policy (Fin 3)) (h : (r 0 : ℝ) = 0 ∨ (r 1 : ℝ) = 0) :
    reach graph r 0 = 0 := by
  have hn (n : ℕ) : hitWithin graph r n 0 = 0 := by
    induction n with
    | zero => exact initial_zero r
    | succ n ih =>
      rw [step_zero, ih]
      rcases h with h | h
      · simp [h]
      · simp [stop_at_one r h n]
  simp [reach, hn]

lemma advance_hit (n : ℕ) : hitWithin graph advance (n + 2) 0 = 1 := by
  rw [step_zero, step_one]
  simp [advance, target_hit]

lemma advance_reach : 1 ≤ reach graph advance 0 := by
  have hb : BddAbove (Set.range fun n => hitWithin graph advance n 0) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    change hitWithin graph advance n 0 ≤ 1
    rcases n with _ | _ | n
    · rw [initial_zero]
      exact zero_le_one
    · rw [step_zero, initial_zero, initial_one]
      simp
    · rw [advance_hit]
  calc
    1 = hitWithin graph advance 2 0 := (advance_hit 0).symm
    _ ≤ reach graph advance 0 := le_ciSup hb 2

lemma connected (x : Fin 3) :
    Relation.ReflTransGen (fun a b => b ∈ graph.edges a) 0 x ∧
      Relation.ReflTransGen (fun a b => b ∈ graph.edges a) x graph.target := by
  have h01 : (1 : Fin 3) ∈ graph.edges 0 := by decide
  have h12 : (2 : Fin 3) ∈ graph.edges 1 := by decide
  have r01 : Relation.ReflTransGen (fun a b => b ∈ graph.edges a) 0 1 := .single h01
  have r12 : Relation.ReflTransGen (fun a b => b ∈ graph.edges a) 1 2 := .single h12
  fin_cases x
  · exact ⟨.refl, r01.trans r12⟩
  · exact ⟨r01, r12⟩
  · exact ⟨r01.trans r12, .refl⟩

end OMA.Mo50572Proof

open OMA.Mo50572Proof

theorem OMA.solution : type_of% @OMA.S_mo_50572.main := by
  have hp : reach graph stay 0 = 0 := zero_reach stay (Or.inl rfl)
  refine ⟨Fin 3, inferInstance, inferInstance, graph, 0, connected, stay, advance, ?_, ?_⟩
  · intro x _ r hr
    have h : (r 0 : ℝ) = 0 ∨ (r 1 : ℝ) = 0 := by
      by_cases he : (0 : Fin 3) = x
      · right
        have hne : (1 : Fin 3) ≠ x := by rw [← he]; decide
        exact congrArg Subtype.val (hr 1 (by decide) hne)
      · left
        exact congrArg Subtype.val (hr 0 (by decide) he)
    rw [zero_reach r h, hp]
  · rw [hp]
    exact lt_of_lt_of_le zero_lt_one advance_reach
