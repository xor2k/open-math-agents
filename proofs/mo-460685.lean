import OMAStatements.S_mo_460685
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open OMA.S_mo_460685

theorem OMA.solution : type_of% @OMA.S_mo_460685.main := by
  intro c hc p a ⟨hp, hUnemployed, hMax⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hMem (w f : Fin 2) : w ∈ hired a f ↔ a w = some f := by
    simp [hired]
  have hVal₀Empty : val c 0 ∅ = 0 := by
    have h : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
    simp [val, h]
  have hVal₀Full : val c 0 Finset.univ = 6 := by simp [val]
  have hVal₁Empty : val c 1 ∅ = 0 := by simp [val, h10]
  have hSingleton (w : Fin 2) : ({w} : Finset (Fin 2)) ≠ Finset.univ := by
    intro h
    have hCard := congrArg Finset.card h
    simp at hCard
  by_cases hBoth : hired a 0 = Finset.univ
  · -- Firm 1 can afford both workers only if their wages sum to at most six.
    have hEmpty : hired a 1 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hw₀ : w ∈ hired a 0 := hBoth ▸ Finset.mem_univ w
      have hEq : (1 : Fin 2) = 0 :=
        Option.some.inj (((hMem w 1).mp hw).symm.trans ((hMem w 0).mp hw₀))
      exact h10 hEq
    have hBudget : p 0 + p 1 ≤ 6 := by
      have h := hMax 0 ∅
      simp only [hBoth, hVal₀Empty, hVal₀Full, Finset.sum_empty, sub_zero,
        Fin.sum_univ_two] at h
      linarith
    -- Firm 2 must prefer no workers to either singleton, so each wage is at least four.
    have hWage (w : Fin 2) : 4 ≤ p w := by
      have h := hMax 1 {w}
      simp [hEmpty, val, h10, hSingleton] at h
      linarith
    linarith [hWage 0, hWage 1]
  · -- Firm 1 values every proper bundle at zero, so any workers it hires have zero wages.
    have hVal₀ : val c 0 (hired a 0) = 0 := by simp [val, hBoth]
    have hSum₀ : (∑ w ∈ hired a 0, p w) ≤ 0 := by
      simpa only [hVal₀Empty, hVal₀, Finset.sum_empty, sub_zero, zero_sub,
        neg_nonneg] using hMax 0 ∅
    have hZero (w : Fin 2) (hw : w ∉ hired a 1) : p w = 0 := by
      cases hAssign : a w with
      | none => exact hUnemployed w hAssign
      | some f =>
        have hf : f ≠ 1 := by
          intro h
          exact hw ((hMem w 1).mpr (hAssign.trans (congrArg some h)))
        have hf₀ : f = 0 := by
          by_contra h
          exact hf (Fin.eq_one_of_ne_zero f h)
        have hw₀ : w ∈ hired a 0 := (hMem w 0).mpr (hf₀ ▸ hAssign)
        have hLe := Finset.single_le_sum (fun v _ => hp v) hw₀
        exact le_antisymm (hLe.trans hSum₀) (hp w)
    -- All wages are paid by firm 2, whose valuation of any bundle is at most four.
    have hSum : (∑ w ∈ hired a 1, p w) = ∑ w, p w :=
      Finset.sum_subset (Finset.subset_univ _) (fun w _ hw => hZero w hw)
    have hVal : val c 1 (hired a 1) ≤ 4 := by
      simp only [val, if_neg h10]
      split
      · norm_num
      · split
        · exact hc
        · exact le_rfl
    have hBudget : (∑ w, p w) ≤ 4 := by
      have h := hMax 1 ∅
      simp only [hVal₁Empty, Finset.sum_empty, sub_zero, hSum] at h
      linarith only [h, hVal]
    have hDemand : 6 ≤ ∑ w, p w := by
      have h := hMax 0 Finset.univ
      simp only [hVal₀Full, hVal₀, zero_sub] at h
      linarith only [h, Finset.sum_nonneg (s := hired a 0) (fun w _ => hp w)]
    linarith only [hBudget, hDemand]
