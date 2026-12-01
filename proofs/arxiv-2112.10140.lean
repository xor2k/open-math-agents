import OMAStatements.S_arxiv_2112_10140

open OMA.S_arxiv_2112_10140

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  obtain ⟨N, hb⟩ := hb
  let a : ℕ → V := Nat.rec v (fun n x => step A α n x + b n)
  have ha0 : a 0 = v := rfl
  have ha (n : ℕ) : a (n + 1) = step A α n (a n) + b n := rfl

  have step_period (m r : ℕ) : step A α (m * p + r) = step A α r := by
    simp only [step, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero k p, mul_zero, zero_add]
  have cutoff_le_mul (m : ℕ) (hm : N ≤ m) : N ≤ m * p :=
    hm.trans (Nat.le_mul_of_pos_right m hp)
  have block (m : ℕ) (hm : N ≤ m) (r : ℕ) :
      a (m * p + r) = transition A α r (a (m * p)) := by
    induction r with
    | zero => rw [Nat.add_zero, transition, Module.End.one_apply]
    | succ r ih =>
      rw [← Nat.add_assoc, ha, hb _ ((cutoff_le_mul m hm).trans (Nat.le_add_right _ _)),
        add_zero, step_period, ih, transition, Module.End.mul_apply]
  have blocks (j : ℕ) :
      a ((N + j) * p) = (transition A α p ^ j) (a (N * p)) := by
    induction j with
    | zero => rw [Nat.add_zero, pow_zero, Module.End.one_apply]
    | succ j ih =>
      rw [← Nat.add_assoc, Nat.add_mul, one_mul, block (N + j) (Nat.le_add_right _ _) p,
        ih, pow_succ', Module.End.mul_apply]

  obtain ⟨j, hj⟩ := hnil
  have haZero : a ((N + j) * p) = 0 := by
    rw [blocks, hj, LinearMap.zero_apply]
  have haEventually : eventuallyZero a := by
    refine ⟨(N + j) * p, ?_⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact haZero
    | succ n hn ih =>
      have hN : N ≤ n := (cutoff_le_mul (N + j) (Nat.le_add_right _ _)).trans hn
      rw [ha, ih, hb n hN, map_zero, add_zero]

  refine ⟨a, ⟨haEventually, ha0, ha⟩, ?_⟩
  rintro c ⟨_, hc0, hc⟩
  funext n
  induction n with
  | zero => exact hc0.trans ha0.symm
  | succ n ih => rw [hc, ha, ih]
