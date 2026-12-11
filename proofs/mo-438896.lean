import OMAStatements.S_mo_438896
import Mathlib.Tactic.Ring

namespace OMA.Mo438896Proof

open OMA.S_mo_438896

private theorem scan_sum (n s k : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range k, (1 + Nat.dist ((i + s) % n) ((i + 1 + s) % n))) +
      ((k + s) % n) ≤ s % n + 3 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hn' := Nat.mod_lt (k + s) hn
    have hr : (k + 1 + s) % n = ((k + s) % n + 1) % n := by
      rw [Nat.mod_add_mod, Nat.add_right_comm]
    have hs : Nat.dist ((k + s) % n) ((k + 1 + s) % n) + ((k + 1 + s) % n) ≤
        (k + s) % n + 2 := by
      rw [hr]
      by_cases h : (k + s) % n + 1 < n
      · rw [Nat.mod_eq_of_lt h]
        simp [Nat.dist]
        omega
      · have he : (k + s) % n + 1 = n := by omega
        simp [he, Nat.dist]
    omega

private theorem scan_bound (m s : ℕ) : scanCost (m + 1) s ≤ 7 * (m + 1) := by
  have hs := scan_sum (m + 1) s m (by omega)
  have hr := Nat.mod_lt s (show 0 < m + 1 by omega)
  unfold scanCost
  rw [Nat.add_sub_cancel]
  omega

private theorem run_formula {n : ℕ} (a : ℕ) (s : Bool) (x : ZMod n) (d : ℕ) :
    run a (s, x) d =
      (s, x + if s then -((a % 2^d : ℕ) : ZMod n) else ((a % 2^d : ℕ) : ZMod n)) := by
  induction d with
  | zero => cases s <;> simp [run, Nat.mod_one]
  | succ d ih =>
    rw [run, ih, pow_succ, Nat.mod_mul]
    by_cases h : a / 2^d % 2 = 1
    · cases s <;> simp [h, cross, Nat.cast_add, Nat.cast_pow] <;> ring
    · have h0 : a / 2^d % 2 = 0 := by omega
      simp [h0]

private theorem arrive_formula {n d : ℕ} [NeZero n] (hd : n ≤ 2^d)
    (s : Bool) (x a : ZMod n) (b : Bool) :
    arrive d (s, x) (a, b) = (s.xor b, x + if s then -a else a) := by
  have ha := Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt a) hd)
  cases s <;> cases b <;> simp [arrive, run_formula, ha, cross, Bool.xor]

private theorem arrive_strips {n d : ℕ} [NeZero n] (hd : n ≤ 2^d)
    (p : Pos n) : Function.Bijective (arrive d p) := by
  obtain ⟨s, x⟩ := p
  let inv : Pos n → ZMod n × Bool := fun q =>
    (if s then -(q.2 - x) else q.2 - x, s.xor q.1)
  have hl : Function.LeftInverse inv (arrive d (s, x)) := by
    rintro ⟨a, b⟩
    rw [arrive_formula hd]
    cases s <;> cases b <;> simp [inv, Bool.xor]
  have hr : Function.RightInverse inv (arrive d (s, x)) := by
    rintro ⟨t, y⟩
    change arrive d (s, x) (_, _) = (t, y)
    rw [arrive_formula hd]
    cases s <;> cases t <;> simp [Bool.xor]
  exact ⟨hl.injective, hr.surjective⟩

private theorem cross_bijective {n : ℕ} (a : ZMod n) :
    Function.Bijective (cross a) := by
  apply Function.Involutive.bijective
  rintro ⟨s, x⟩
  cases s <;> simp [cross]

private theorem run_bijective {n : ℕ} (a : ℕ) (d : ℕ) :
    Function.Bijective (fun p : Pos n => run a p d) := by
  induction d with
  | zero => exact Function.bijective_id
  | succ d ih =>
    by_cases h : a / 2^d % 2 = 1
    · simpa [run, h, Function.comp_def] using
        (cross_bijective (0 : ZMod n)).comp ((cross_bijective (2^d : ZMod n)).comp ih)
    · simpa [run, h] using ih

private theorem arrive_positions {n d : ℕ} (u : ZMod n × Bool) :
    Function.Bijective (fun p : Pos n => arrive d p u) := by
  obtain ⟨a, b⟩ := u
  cases b
  · exact run_bijective a.val d
  · exact (cross_bijective (0 : ZMod n)).comp (run_bijective a.val d)

end OMA.Mo438896Proof

open OMA.S_mo_438896 OMA.Mo438896Proof in
theorem OMA.solution : type_of% @OMA.S_mo_438896.main := by
  intro m d hd
  refine ⟨fun s _ => scan_bound m s, arrive_strips hd, arrive_positions, ?_, ?_, ?_⟩
  · intro x y s t
    obtain ⟨u, hu⟩ := (arrive_strips hd (s, x)).surjective (t, y)
    exact ⟨u, hu, fun v hv => (arrive_strips hd (s, x)).injective (hv.trans hu.symm)⟩
  · intro passes i j
    unfold visitCost
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_of_lt i.isLt) (Nat.le_of_lt j.isLt))
  · intro passes
    unfold visitBudget visitCost
    ring
