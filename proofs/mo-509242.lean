import OMAStatements.S_mo_509242
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

open Filter MeasureTheory

private lemma exponent_bound {a b A B C : ℝ} (hB : 0 < B)
    (h : ∀ n : ℕ, 1 ≤ n → B * (n : ℝ) ^ a ≤ C * (A * (n : ℝ) ^ b)) :
    a ≤ b := by
  by_contra! hab
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (a - b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hlarge⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (ht.eventually (eventually_gt_atTop (C * A / B)))).exists
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change C * A / B < (n : ℝ) ^ (a - b) at hlarge
  rw [Real.rpow_sub hn', lt_div_iff₀ (Real.rpow_pos_of_pos hn' b),
    div_mul_eq_mul_div, div_lt_iff₀ hB] at hlarge
  rw [mul_comm _ B, mul_assoc C] at hlarge
  exact hlarge.not_ge (h n hn)

theorem OMA.solution : type_of% @OMA.S_mo_509242.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d s t p q A B C _ hB _ h
    exact exponent_bound hB (fun n hn => h n (by exact_mod_cast hn))
  · intro X m μ N r I f hr hI hd hi he
    have pointwise : (fun x => |∑ i, f i x| ^ r) =
        (fun x => ∑ i, |f i x| ^ r) := by
      funext x
      by_cases hx : ∃ i, f i x ≠ 0
      · obtain ⟨i, hi'⟩ := hx
        have hz : ∀ j, j ≠ i → f j x = 0 := by
          intro j hji
          by_contra hj
          exact Set.disjoint_left.mp (hd j i hji) (show x ∈ Function.support (f j) from hj) hi'
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => hz j hj),
          Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => by
            simp [hz j hj, Real.zero_rpow hr.ne'])]
      · push Not at hx
        simp [hx, Real.zero_rpow hr.ne']
    rw [pointwise, integral_finsetSum _ (fun i _ => hi i)]
    simp [he, Real.mul_rpow (Nat.cast_nonneg N) hI]
  · intro p q A B C hp hq _ hB _ h
    by_contra! hlt
    exact (one_div_lt_one_div_of_lt hq hlt).not_ge (exponent_bound hB h)
  · intro d s t p q hp hpq h
    linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) d) hp hpq]
