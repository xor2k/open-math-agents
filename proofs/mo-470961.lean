import OMAStatements.S_mo_470961

open OMA.S_mo_470961

private noncomputable def mixture (p : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ s ∈ (Finset.range n).powerset, p ^ s.card * (1 - p) ^ (n - s.card) * f s.card

/-- Split the move-time subsets according to whether the new time is a move. -/
private lemma mixture_succ (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    mixture p (n + 1) f =
      (1 - p) * mixture p n f + p * mixture p n (fun k => f (k + 1)) := by
  unfold mixture
  rw [Finset.range_add_one, Finset.sum_powerset_insert (by simp)]
  simp only [Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro s hs
    have hc : s.card ≤ n := by
      simpa using Finset.card_le_card (Finset.mem_powerset.mp hs)
    have hsub : n + 1 - s.card = (n - s.card) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro s hs
    have hn : n ∉ s := fun h => Finset.notMem_range_self (Finset.mem_powerset.mp hs h)
    rw [Finset.card_insert_of_notMem hn, Nat.add_sub_add_right, pow_succ]
    ring

/-- At the target both moves are replaced by staying at the target. -/
private lemma hit_step (p q : ℝ) (T : ℤ) (n : ℕ) (x : ℤ) :
    hit p q T (n + 1) x =
      (1 - p) * hit p q T n x +
      ((p + q) / 2) * hit p q T n (if x = T then x else x + 1) +
      ((p - q) / 2) * hit p q T n (if x = T then x else x - 1) := by
  by_cases hx : x = T
  · subst x
    have h : hit p q T n T = 1 := by cases n <;> simp [hit]
    simp [hit, h]
    ring
  · simp [hit, hx]

private lemma hit_mixture (p q : ℝ) (hp : p ≠ 0) (T : ℤ) (n : ℕ) (x : ℤ) :
    hit p q T n x = mixture p n (fun k => hit 1 (q / p) T k x) := by
  induction n generalizing x with
  | zero => simp [mixture, hit]
  | succ n ih =>
    rw [hit_step, mixture_succ, ih x, ih (if x = T then x else x + 1),
      ih (if x = T then x else x - 1)]
    rw [add_assoc]
    congr 1
    unfold mixture
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [hit_step 1 (q / p)]
    simp only [sub_self, zero_mul, zero_add]
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_470961.main := by
  intro p q hp _ _ T _ n
  exact hit_mixture p q hp.ne' T n 0
