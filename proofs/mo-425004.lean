import OMAStatements.S_mo_425004

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_425004

private def coeff (k x : ℝ) : ℝ :=
  x ^ 3 + (x - 1) ^ 3 + 2 * k * (k - 1) * (2 * x - 1)

private noncomputable def num (k : ℝ) (n : ℕ) : ℝ := (parts (coeff k) n).1
private noncomputable def den (k : ℝ) (n : ℕ) : ℝ := (parts (coeff k) n).2

private def Recurs (k : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, u (n + 2) =
    coeff k ((n : ℝ) + 2) * u (n + 1) - ((n : ℝ) + 1) ^ 6 * u n

private theorem numRec (k : ℝ) : Recurs k (num k) := by
  intro n
  simp only [num, parts]

private theorem denRec (k : ℝ) : Recurs k (den k) := by
  intro n
  simp only [den, parts]

private theorem recurs_unique {k : ℝ} {u v : ℕ → ℝ} (hu : Recurs k u) (hv : Recurs k v)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : ∀ n, u n = v n
  | 0 => h0
  | 1 => h1
  | n + 2 => by
    rw [hu n, hv n, recurs_unique hu hv h0 h1 (n + 1), recurs_unique hu hv h0 h1 n]

private theorem recurs_linear {k : ℝ} {u v : ℕ → ℝ} (hu : Recurs k u)
    (hv : Recurs k v) (c d : ℝ) : Recurs k (fun n => c * u n + d * v n) := by
  intro n
  dsimp
  rw [hu n, hv n]
  ring

/-- A modification of the continuants raises the tail index by one. -/
private def modifier (k x : ℝ) : ℝ := -x ^ 3 + 2 * k * x ^ 2 - 2 * k ^ 2 * x + k ^ 3

private def modified (k : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  u (n + 1) + modifier k ((n : ℝ) + 1) * u n

private theorem modified_recurs {k : ℝ} {u : ℕ → ℝ} (hu : Recurs k u) :
    Recurs (k + 1) (modified k u) := by
  intro n
  have h₂ := hu (n + 1)
  push_cast at h₂
  simp only [modified, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [h₂, hu n]
  unfold coeff modifier
  ring

private theorem modified_initial {k : ℝ} {u : ℕ → ℝ} (hu : Recurs k u) :
    modified k u 1 = coeff (k + 1) 1 * modified k u 0 +
      k ^ 3 * (modified k u 0 - k ^ 3 * u 0) := by
  simp only [modified, Nat.cast_zero, Nat.cast_one, zero_add]
  rw [hu 0]
  simp only [Nat.cast_zero, zero_add]
  unfold coeff modifier
  ring

private theorem modified_num (k : ℝ) (n : ℕ) :
    modified k (num k) n = k ^ 3 * num (k + 1) n := by
  have h := recurs_unique (modified_recurs (numRec k))
    (recurs_linear (numRec (k + 1)) (denRec (k + 1)) (k ^ 3) 0)
  have h0 : modified k (num k) 0 = k ^ 3 := by
    simp only [modified, num, parts, Nat.cast_zero, zero_add, mul_one]
    unfold coeff modifier
    ring
  have h1 := modified_initial (numRec k)
  simp only [h0, num, parts, mul_one, sub_self, mul_zero, add_zero] at h1
  simpa using h
    (by simpa [num, parts] using h0)
    (by simpa [num, parts, mul_comm] using h1) n

private theorem modified_den (k : ℝ) (n : ℕ) :
    modified k (den k) n = num (k + 1) n + k ^ 3 * den (k + 1) n := by
  have h := recurs_unique (modified_recurs (denRec k))
    (recurs_linear (numRec (k + 1)) (denRec (k + 1)) 1 (k ^ 3))
  have h0 : modified k (den k) 0 = 1 := by simp [modified, den, parts]
  have h1 := modified_initial (denRec k)
  simp only [h0, den, parts, mul_zero, sub_zero, mul_one] at h1
  simpa only [one_mul] using h
    (by simpa [num, den, parts] using h0)
    (by simpa [num, den, parts] using h1) n

private theorem num_growth {k : ℝ} (hk : 1 ≤ k) :
    ∀ n : ℕ, 0 < num k n ∧ ((n : ℝ) + 1) ^ 3 * num k n ≤ num k (n + 1)
  | 0 => by
    have h : 0 ≤ 2 * k * (k - 1) := by positivity
    simp only [num, parts, Nat.cast_zero, zero_add, one_pow, one_mul]
    constructor
    · norm_num
    · unfold coeff
      norm_num
      linarith
  | n + 1 => by
    obtain ⟨hp, hstep⟩ := num_growth hk n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hc : 0 < ((n : ℝ) + 1) ^ 3 := by positivity
    have hnext := mul_pos hc hp
    have hcost := mul_le_mul_of_nonneg_left hstep hc.le
    have hbonus : 0 ≤
        (2 * k * (k - 1) * (2 * ((n : ℝ) + 2) - 1)) * num k (n + 1) := by
      apply mul_nonneg _ (hnext.le.trans hstep)
      apply mul_nonneg (by positivity)
      linarith
    refine ⟨hnext.trans_le hstep, ?_⟩
    rw [numRec k n]
    push_cast
    unfold coeff
    linear_combination hcost + hbonus

private noncomputable def determinant (k : ℝ) (n : ℕ) : ℝ :=
  den k (n + 1) * num k n - den k n * num k (n + 1)

private theorem determinant_step (k : ℝ) (n : ℕ) :
    determinant k (n + 1) = ((n : ℝ) + 1) ^ 6 * determinant k n := by
  unfold determinant
  rw [numRec k n, denRec k n]
  ring

private theorem determinant_bounds {k : ℝ} (hk : 1 ≤ k) :
    ∀ n, 0 ≤ determinant k n ∧ determinant k n ≤ num k n ^ 2
  | 0 => by norm_num [determinant, num, den, parts]
  | n + 1 => by
    obtain ⟨h₀, h₁⟩ := determinant_bounds hk n
    obtain ⟨hp, hg⟩ := num_growth hk n
    have hm := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ((n : ℝ) + 1) ^ 6 by positivity)
    have hs := pow_le_pow_left₀ (show 0 ≤ ((n : ℝ) + 1) ^ 3 * num k n by positivity) hg 2
    rw [determinant_step]
    exact ⟨by positivity, hm.trans (by simpa only [mul_pow, ← pow_mul] using hs)⟩

private theorem base_growth :
    ∀ n : ℕ, num 1 (n + 1) = ((n : ℝ) + 1) ^ 3 * num 1 n
  | 0 => by norm_num [num, parts, coeff]
  | n + 1 => by
    have h := base_growth n
    rw [numRec 1 n]
    push_cast
    unfold coeff
    linear_combination ((n : ℝ) + 1) ^ 3 * h

private theorem base_determinant : ∀ n, determinant 1 n = num 1 n ^ 2
  | 0 => by norm_num [determinant, num, den, parts]
  | n + 1 => by
    rw [determinant_step, base_determinant n, base_growth n]
    ring

private noncomputable def ratio (k : ℝ) (n : ℕ) : ℝ := den k n / num k n

private theorem base_ratio (n : ℕ) :
    ratio 1 n = ∑ j ∈ Finset.range n, (((j : ℝ) + 1) ^ 3)⁻¹ := by
  induction n with
  | zero => norm_num [ratio, num, den, parts]
  | succ n =>
    rename_i ih
    have hp := ((num_growth (k := 1) le_rfl n).1).ne'
    have hq := ((num_growth (k := 1) le_rfl (n + 1)).1).ne'
    have hn : ((n : ℝ) + 1) ^ 3 ≠ 0 := by positivity
    have hd := base_determinant n
    unfold determinant at hd
    rw [Finset.sum_range_succ, ← ih]
    have hg := base_growth n
    calc
      ratio 1 (n + 1) = ratio 1 n + num 1 n ^ 2 / (num 1 n * num 1 (n + 1)) := by
        unfold ratio
        field_simp
        linear_combination hd
      _ = _ := by
        rw [hg]
        field_simp

-- adapted from `hsum_inv_cube` in proofs/RiemannZetaValues.irrational_three.lean
private theorem summable_cubes : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 3)⁻¹) := by
  simpa [Nat.cast_add, add_comm, one_div] using
    ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 3) 1).2
      ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num)))

private noncomputable def tail (k : ℝ) : ℝ := ∑' n : ℕ, ((k + (n : ℝ)) ^ 3)⁻¹

private theorem summable_tail (k : ℕ) :
    Summable (fun n : ℕ => ((((k : ℝ) + (n : ℝ)) ^ 3)⁻¹)) := by
  simpa [Nat.cast_add, add_comm, one_div] using
    ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 3) k).2
      ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num)))

private theorem tail_step (k : ℕ) :
    tail ((k : ℝ) + 1) = tail k - ((k : ℝ) ^ 3)⁻¹ := by
  have h := (summable_tail k).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one] at h
  unfold tail
  rw [← h, add_sub_cancel_left]
  congr 1
  ext n
  ring_nf

private theorem tail_pos (k : ℕ) (hk : 1 ≤ k) : 0 < tail (k : ℝ) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply (summable_tail k).tsum_pos (i := 0)
  · intro n
    positivity
  · positivity

private theorem modified_lower {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 * num k n ≤ modified k (num k) n := by
  obtain ⟨hp, hg⟩ := num_growth hk n
  have hfactor : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 + modifier k ((n : ℝ) + 1) := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg ((n : ℝ) + 1))
    have h₂ := mul_nonneg (show 0 ≤ k by linarith) (sq_nonneg (((n : ℝ) + 1) - k))
    unfold modifier
    linear_combination h₁ + h₂
  unfold modified
  have h := mul_le_mul_of_nonneg_right hfactor hp.le
  rw [add_mul] at h
  exact h.trans (add_le_add_left hg _)

private noncomputable def err (k : ℝ) (n : ℕ) : ℝ :=
  determinant k n / (num k n * modified k (num k) n)

private theorem err_bounds {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ err k n ∧ err k n ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have hp := (num_growth hk n).1
  have hx : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  have hl := modified_lower hk n
  have hm := (mul_pos hx hp).trans_le hl
  have hd := determinant_bounds hk n
  unfold err
  refine ⟨div_nonneg hd.1 (mul_pos hp hm).le, ?_⟩
  rw [← one_div]
  apply (div_le_div_iff₀ (mul_pos hp hm) hx).2
  calc
    determinant k n * ((n : ℝ) + 1) ^ 2 ≤ num k n ^ 2 * ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hd.2 hx.le
    _ = num k n * (((n : ℝ) + 1) ^ 2 * num k n) := by ring
    _ ≤ 1 * (num k n * modified k (num k) n) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left hl hp.le

private theorem ratio_step {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    ratio (k + 1) n = ratio k n - (k ^ 3)⁻¹ + err k n := by
  have hp := (num_growth hk n).1
  have hp' := (num_growth (k := k + 1) (by linarith) n).1
  have hk' : k ≠ 0 := by linarith
  have hm : modified k (num k) n ≠ 0 := by
    rw [modified_num]
    positivity
  have hcross :
      modified k (den k) n / modified k (num k) n = ratio k n + err k n := by
    unfold err ratio
    field_simp [hp.ne', hm]
    unfold modified determinant
    ring
  rw [modified_num, modified_den] at hcross
  have hsplit :
      (num (k + 1) n + k ^ 3 * den (k + 1) n) / (k ^ 3 * num (k + 1) n) =
        (k ^ 3)⁻¹ + ratio (k + 1) n := by
    unfold ratio
    field_simp [hk', hp'.ne']
  rw [hsplit] at hcross
  linarith

private theorem err_limit {k : ℝ} (hk : 1 ≤ k) : Tendsto (err k) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  simp only [one_div, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (err_bounds hk n).1) (fun n => (err_bounds hk n).2)

private theorem ratio_limit (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (ratio k) atTop (𝓝 (tail k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa only [Nat.zero_add, Nat.cast_succ, Nat.cast_zero, zero_add,
        tail, add_comm (1 : ℝ)] using
          summable_cubes.hasSum.tendsto_sum_nat.congr (fun n => (base_ratio n).symm)
    · have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk'
      have h := ((ih hk').sub_const (((k : ℝ) ^ 3)⁻¹)).add (err_limit hkR)
      simp only [add_zero] at h
      rw [Nat.cast_succ, tail_step]
      exact h.congr (fun n => (ratio_step hkR n).symm)

private theorem tail_eq (k : ℕ) (hk : 1 ≤ k) :
    tail k = tail 1 - ∑ j ∈ Finset.range (k - 1), (((j : ℝ) + 1) ^ 3)⁻¹ := by
  have h := summable_cubes.sum_add_tsum_nat_add (k - 1)
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hk)
  simp only [tail, add_comm (1 : ℝ)]
  rw [← h, add_sub_cancel_left]
  congr 1
  ext n
  rw [← hcast, Nat.cast_add]
  ring_nf

private theorem inv_ratio_limit (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => num k n / den k n) atTop (𝓝 (tail k)⁻¹) := by
  simpa only [ratio, inv_div] using (ratio_limit k hk).inv₀ (tail_pos k hk).ne'

end OMA.S_mo_425004

open OMA.S_mo_425004

theorem OMA.solution : type_of% @OMA.S_mo_425004.main := by
  intro k hk
  have hk' : 1 ≤ k := by omega
  dsimp only
  change (tail (k : ℝ))⁻¹ = _ ∧ _ ∧ _
  have h := inv_ratio_limit k hk'
  refine ⟨?_, h, ?_⟩
  · rw [tail_eq k hk']
    unfold tail
    simp only [add_comm (1 : ℝ)]
  · have heq : (fun x : ℝ => (2 * x - 1) *
        (x * (x - 1) + (k : ℝ) ^ 2 + ((k : ℝ) - 1) ^ 2)) = coeff k := by
      funext x
      unfold coeff
      ring
    rw [heq]
    exact h
