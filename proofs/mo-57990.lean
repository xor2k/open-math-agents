import OMAStatements.S_mo_57990

open scoped BigOperators RealInnerProductSpace
open OMA.S_mo_57990

namespace OMA.Mo57990Proof

variable {i j k : ℕ}

private theorem row_sq (x : Triple i j k) : ‖row x‖ ^ 2 = 3 := by
  classical
  have hc : (pairs x).card = 3 := by
    simp [pairs, Finset.card_insert_of_notMem]
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ z : PairIndex i j k, ‖(if z ∈ pairs x then (1 : ℝ) else 0)‖ ^ 2) = 3
  calc
    _ = ∑ z : PairIndex i j k, if z ∈ pairs x then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      split <;> simp
    _ = ((pairs x).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    _ = 3 := by simp [hc]

private theorem pick_sq_le (v : Tables i j k) (p : Triple i j k → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    let cost := fun x => ‖v + row x‖ ^ 2
    cost (pick cost) ≤ ‖v + ∑ x, p x • row x‖ ^ 2 + 3 := by
  classical
  let cost := fun x : Triple i j k => ‖v + row x‖ ^ 2
  change cost (pick cost) ≤ _
  have hmin (x : Triple i j k) : cost (pick cost) ≤ cost x :=
    (Finset.exists_min_image Finset.univ cost Finset.univ_nonempty).choose_spec.2
      x (Finset.mem_univ x)
  calc
    cost (pick cost) = ∑ x, p x * cost (pick cost) := by
      rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ x, p x * cost x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmin x) (hp x)
    _ = (‖v‖ ^ 2 + 3) + 2 * ⟪v, ∑ x, p x • row x⟫ := by
      simp only [inner_sum, real_inner_smul_right]
      calc
        _ = ∑ x, (p x * (‖v‖ ^ 2 + 3) + 2 * (p x * ⟪v, row x⟫)) := by
          apply Finset.sum_congr rfl
          intro x _
          dsimp [cost]
          rw [norm_add_sq_real, row_sq]
          ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs, one_mul]
    _ ≤ _ := by
      rw [norm_add_sq_real]
      linarith [sq_nonneg ‖∑ x, p x • row x‖]

end OMA.Mo57990Proof

open OMA.Mo57990Proof in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_57990.main := by
  intro i j k N a p hp hs
  let u : Tables i j k := ∑ x, p x • row x
  let d := ‖u - a‖
  change (sample a N).length = N ∧ ‖counts (sample a N) - (N : ℝ) • a‖ ≤
    (N : ℝ) * d + Real.sqrt (3 * (N : ℝ))
  induction N with
  | zero => simp [sample, counts]
  | succ n ih =>
    refine ⟨by simp only [sample, List.length_cons, ih.1], ?_⟩
    let e := counts (sample a n) - (n : ℝ) • a
    let v := counts (sample a n) - ((n : ℝ) + 1) • a
    let cost := fun x : Triple i j k => ‖v + row x‖ ^ 2
    have he : v + u = e + (u - a) := by
      dsimp [v, e]
      rw [add_smul, one_smul]
      abel
    have hcount : counts (sample a (n+1)) - ((n+1 : ℕ) : ℝ) • a =
        v + row (pick cost) := by
      rw [sample]
      change row (pick cost) + counts (sample a n) - ((n+1 : ℕ) : ℝ) • a =
        v + row (pick cost)
      rw [Nat.cast_succ]
      dsimp [v]
      abel
    let s := Real.sqrt (3 * (n : ℝ))
    let t := Real.sqrt (3 * ((n : ℝ) + 1))
    let b := ((n : ℝ) + 1) * d
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hb : 0 ≤ b := mul_nonneg (by positivity) (norm_nonneg _)
    have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
    have hs2 : s ^ 2 = 3 * (n : ℝ) := Real.sq_sqrt (by positivity)
    have ht2 : t ^ 2 = 3 * ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
    have htri : ‖v + u‖ ≤ b + s := by
      rw [he]
      calc
        _ ≤ ‖e‖ + ‖u - a‖ := norm_add_le _ _
        _ ≤ ((n : ℝ) * d + s) + d := add_le_add_left ih.2 d
        _ = b + s := by dsimp [b]; ring
    rw [hcount, Nat.cast_succ]
    change ‖v + row (pick cost)‖ ≤ b + t
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hb (Real.sqrt_nonneg _))).mp
    calc
      _ ≤ ‖v + u‖ ^ 2 + 3 := pick_sq_le v p hp hs
      _ ≤ (b + s) ^ 2 + 3 :=
        add_le_add_left ((sq_le_sq₀ (norm_nonneg (v + u))
          (add_nonneg hb (Real.sqrt_nonneg _))).mpr htri) 3
      _ ≤ (b + t) ^ 2 := by nlinarith only [hs2, ht2, mul_nonneg hb (sub_nonneg.mpr hst)]
