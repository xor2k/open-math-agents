import OMAStatements.S_mo_81223
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

namespace OMA.EntropyMinimization

open OMA.S_mo_81223

private noncomputable def gap (a b : ℝ) : ℝ :=
  entropyTerm a - entropyTerm b - (a - b) * (Real.log b + 1)

private lemma gap_formula {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gap a b = a * (b / a - 1 - Real.log (b / a)) := by
  rw [Real.log_div hb.ne' ha.ne']
  unfold gap entropyTerm
  calc
    _ = b - a - a * (Real.log b - Real.log a) := by ring
    _ = _ := by
      have h : a * (b / a) = b := by
        rw [mul_comm, div_mul_cancel₀ _ ha.ne']
      rw [mul_sub a (b / a - 1), mul_sub a (b / a) 1, h, mul_one]

private lemma gap_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ gap a b := by
  rw [gap_formula ha hb]
  exact mul_nonneg ha.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hb ha)))

private lemma eq_of_gap_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : gap a b = 0) : a = b := by
  by_contra hab
  have hratio : b / a ≠ 1 := by
    intro he
    exact hab (by simpa using ((div_eq_iff ha.ne').mp he).symm)
  have hpos : 0 < gap a b := by
    rw [gap_formula ha hb]
    exact mul_pos ha (sub_pos.mpr (Real.log_lt_sub_one_of_pos (div_pos hb ha) hratio))
  exact hpos.ne' h

end OMA.EntropyMinimization

open scoped BigOperators
open OMA.S_mo_81223 OMA.EntropyMinimization

theorem OMA.solution : type_of% @OMA.S_mo_81223.main := by
  classical
  intro I _ _ m hmNat
  have hm : ∀ i, 0 < (m i : ℝ) := fun i => by exact_mod_cast hmNat i
  have hs : ∀ i, 0 < Real.sqrt (m i : ℝ) := fun i => Real.sqrt_pos.2 (hm i)
  have hT : 0 < total m := by
    unfold total
    exact Finset.sum_pos (fun i _ => hs i) Finset.univ_nonempty
  have hp : ∀ i, 0 < primary m i := fun i => div_pos (hs i) hT
  have hq : ∀ i j, 0 < secondary m i j := fun i _ => div_pos (hp i) (hm i)
  have hpSum : ∑ i, primary m i = 1 := by
    simp only [primary, ← Finset.sum_div]
    exact div_self hT.ne'
  have hqSum (i : I) : ∑ j, secondary m i j = primary m i := by
    simp [secondary, nsmul_eq_mul, mul_div_cancel₀, (hm i).ne']
  have hlog (i : I) :
      Real.log (primary m i) + Real.log (primary m i / (m i : ℝ)) =
        -(2 * Real.log (total m)) := by
    have hmLog : Real.log (m i : ℝ) =
        Real.log (Real.sqrt (m i : ℝ)) + Real.log (Real.sqrt (m i : ℝ)) := by
      rw [← Real.log_mul (hs i).ne' (hs i).ne', Real.mul_self_sqrt (hm i).le]
    rw [Real.log_div (hp i).ne' (hm i).ne', primary,
      Real.log_div (hs i).ne' hT.ne', hmLog]
    ring
  refine ⟨⟨hp, hq, hpSum, hqSum⟩, ?_⟩
  intro x y ⟨hx, hy, hxSum, hySum⟩
  let G (i : I) := gap (x i) (primary m i) + ∑ j, gap (y i j) (secondary m i j)
  have hG (i : I) : 0 ≤ G i :=
    add_nonneg (gap_nonneg (hx i) (hp i))
      (Finset.sum_nonneg fun j _ => gap_nonneg (hy i j) (hq i j))
  have hblock (i : I) :
      G i = (entropyTerm (x i) + ∑ j, entropyTerm (y i j)) -
        (entropyTerm (primary m i) + ∑ j, entropyTerm (secondary m i j)) -
        (x i - primary m i) * (2 - 2 * Real.log (total m)) := by
    have hdiff : ∑ j, (y i j - secondary m i j) = x i - primary m i := by
      rw [Finset.sum_sub_distrib, hySum i, hqSum i]
    have hsec :
        (∑ j, (y i j - secondary m i j) * (Real.log (primary m i / (m i : ℝ)) + 1)) =
          (x i - primary m i) * (Real.log (primary m i / (m i : ℝ)) + 1) := by
      rw [← Finset.sum_mul, hdiff]
    change gap (x i) (primary m i) + ∑ j, gap (y i j) (secondary m i j) = _
    simp only [gap, Finset.sum_sub_distrib]
    change _ + (_ - ∑ j, (y i j - secondary m i j) *
      (Real.log (primary m i / (m i : ℝ)) + 1)) = _
    rw [hsec]
    linear_combination -(x i - primary m i) * hlog i
  have hsum : ∑ i, G i =
      objective x y - objective (primary m) (secondary m) := by
    simp only [hblock, Finset.sum_sub_distrib, ← Finset.sum_mul, hxSum, hpSum,
      sub_self, zero_mul, sub_zero, objective]
  constructor
  · have h : 0 ≤ ∑ i, G i := Finset.sum_nonneg (fun i _ => hG i)
    exact sub_nonneg.mp (hsum ▸ h)
  · constructor
    · intro heq
      have hz : ∑ i, G i = 0 := by rw [hsum, heq, sub_self]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hG i)).mp hz
      have hparts (i : I) :
          gap (x i) (primary m i) = 0 ∧
            (∑ j, gap (y i j) (secondary m i j)) = 0 := by
        have hgi := hzero i (Finset.mem_univ i)
        change gap (x i) (primary m i) + ∑ j, gap (y i j) (secondary m i j) = 0 at hgi
        have ha := gap_nonneg (hx i) (hp i)
        have hb : 0 ≤ ∑ j, gap (y i j) (secondary m i j) :=
          Finset.sum_nonneg fun j _ => gap_nonneg (hy i j) (hq i j)
        exact (add_eq_zero_iff_of_nonneg ha hb).mp hgi
      refine ⟨funext fun i => eq_of_gap_zero (hx i) (hp i) (hparts i).1, ?_⟩
      funext i j
      exact eq_of_gap_zero (hy i j) (hq i j)
        ((Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => gap_nonneg (hy i j) (hq i j))).mp (hparts i).2 j (Finset.mem_univ j))
    · rintro ⟨rfl, rfl⟩
      rfl
