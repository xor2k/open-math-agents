import OMAStatements.S_mo_466844
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.P_mo_466844

open Finset S_mo_466844

private theorem successProbability_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (m : ℕ) (event : (Fin m → Bool) → Bool) :
    successProbability p m event ∈ Set.Icc 0 1 := by
  induction m with
  | zero =>
      cases h : event Fin.elim0 <;> simp [successProbability, h]
  | succ m ih =>
      rw [successProbability]
      have hfalse := ih (fun flips => event (Fin.cons false flips))
      have htrue := ih (fun flips => event (Fin.cons true flips))
      have hn : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
      refine ⟨add_nonneg (mul_nonneg hn hfalse.1) (mul_nonneg hp.1 htrue.1), ?_⟩
      calc
        _ ≤ (1 - p) * 1 + p * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hfalse.2 hn)
            (mul_le_mul_of_nonneg_left htrue.2 hp.1)
        _ = 1 := by ring

private theorem successProbability_bound_of_le {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hpq : p ≤ q)
    (m : ℕ) (event : (Fin m → Bool) → Bool) :
    |successProbability p m event - successProbability q m event| ≤
      1 - (1 - (q - p)) ^ m := by
  induction m with
  | zero => simp [successProbability]
  | succ m ih =>
      let eventFalse := fun flips => event (Fin.cons false flips)
      let eventTrue := fun flips => event (Fin.cons true flips)
      let pf := successProbability p m eventFalse
      let pt := successProbability p m eventTrue
      let qf := successProbability q m eventFalse
      let qt := successProbability q m eventTrue
      let bound := 1 - (1 - (q - p)) ^ m
      have hfalse : |pf - qf| ≤ bound := ih eventFalse
      have htrue : |pt - qt| ≤ bound := ih eventTrue
      have hmismatch : |pf - qt| ≤ 1 := by
        have hf : pf ∈ Set.Icc 0 1 := successProbability_mem_Icc hp m eventFalse
        have ht : qt ∈ Set.Icc 0 1 := successProbability_mem_Icc hq m eventTrue
        exact abs_sub_le_iff.mpr ⟨by linarith [hf.2, ht.1], by linarith [ht.2, hf.1]⟩
      have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
      have hdiff : 0 ≤ q - p := sub_nonneg.mpr hpq
      -- The shared mass is `1 - q` on false and `p` on true.
      have hsplit : (1 - p) * pf + p * pt - ((1 - q) * qf + q * qt) =
          (1 - q) * (pf - qf) + p * (pt - qt) + (q - p) * (pf - qt) := by ring
      change |(1 - p) * pf + p * pt - ((1 - q) * qf + q * qt)| ≤ _
      rw [hsplit]
      calc
        _ ≤ |(1 - q) * (pf - qf)| + |p * (pt - qt)| + |(q - p) * (pf - qt)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (1 - q) * bound + p * bound + (q - p) * 1 := by
          simp only [abs_mul, abs_of_nonneg hq', abs_of_nonneg hp.1, abs_of_nonneg hdiff]
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hfalse hq')
              (mul_le_mul_of_nonneg_left htrue hp.1))
            (mul_le_mul_of_nonneg_left hmismatch hdiff)
        _ = _ := by
          dsimp [bound]
          rw [pow_succ]
          ring

private theorem successProbability_bound {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (m : ℕ) (event : (Fin m → Bool) → Bool) :
    |successProbability p m event - successProbability q m event| ≤ 1 - (1 - |p - q|) ^ m := by
  rcases le_total p q with hpq | hqp
  · rw [abs_sub_comm p q, abs_of_nonneg (sub_nonneg.mpr hpq)]
    exact successProbability_bound_of_le hp hq hpq m event
  · rw [abs_of_nonneg (sub_nonneg.mpr hqp), abs_sub_comm (successProbability p m event)]
    exact successProbability_bound_of_le hq hp hqp m event

private theorem inf'_le_add {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {d : ℝ} (h : ∀ i ∈ s, f i ≤ g i + d) :
    s.inf' hs f ≤ s.inf' hs g + d := by
  obtain ⟨i, hi, hgi⟩ := exists_mem_eq_inf' hs g
  rw [hgi]
  exact (inf'_le f hi).trans (h i hi)

private theorem sup'_le_add {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {d : ℝ} (h : ∀ i ∈ s, f i ≤ g i + d) :
    s.sup' hs f ≤ s.sup' hs g + d := by
  refine sup'_le hs f fun i hi => (h i hi).trans ?_
  exact add_le_add (le_sup' g hi) le_rfl

end OMA.P_mo_466844

open OMA.S_mo_466844 OMA.P_mo_466844 in
theorem OMA.solution : type_of% @OMA.S_mo_466844.main := by
  intro m Target Simulator Input _ _ _ _ _ _ target simulate p q hp hq
  have oneSided (r s : ℝ) (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
      minimaxValue target simulate r ≤ minimaxValue target simulate s + (1 - (1 - |r - s|) ^ m) := by
    unfold minimaxValue
    apply inf'_le_add
    intro a _
    apply sup'_le_add
    intro b _
    apply inf'_le_add
    intro x _
    exact sub_le_iff_le_add'.mp (le_of_abs_le (successProbability_bound hr hs m _))
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (oneSided p q hp hq), ?_⟩
  rw [abs_sub_comm p q]
  exact sub_le_iff_le_add'.mpr (oneSided q p hq hp)
