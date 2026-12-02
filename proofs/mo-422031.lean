import OMAStatements.S_mo_422031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  intro h
  let g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) := ⟨!![1, 1; 0, 1], by decide⟩
  have hg : g ∈ {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) | ∀ s ∈ OMA.S_mo_422031.Sk, g * s = s * g} := by
    intro s ⟨t, ht⟩
    have t1 : t = 1 := (by decide : ∀ u : (ZMod 2)ˣ, u = 1) t
    subst t1
    have : s = 1 := by
      apply Subtype.ext
      rw [ht]
      simp only [OMA.S_mo_422031.diag, inv_one, Units.val_one]
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [this, one_mul, mul_one]
  rw [← h] at hg
  obtain ⟨x, hx0, hx1⟩ : ∃ x : OMA.S_mo_422031.K, x ≠ 0 ∧ x ≠ 1 := by
    classical
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset OMA.S_mo_422031.K)
    exact ⟨x, by simp at hx; tauto⟩
  have e := congrFun (congrFun (hg (Units.mk0 x hx0)) 0) 1
  simp [OMA.S_mo_422031.diag, g, Matrix.mul_apply, Fin.sum_univ_two] at e
  have : x * x = 1 := by
    have := congrArg (· * x) e
    simp [hx0] at this
    rw [← this]
  have h2 : (x - 1) * (x - 1) = 0 := by
    have c : (2 : OMA.S_mo_422031.K) = 0 := by
      have := CharP.cast_eq_zero OMA.S_mo_422031.K 2
      simpa using this
    linear_combination this - x * c + c
  exact hx1 (sub_eq_zero.mp (mul_self_eq_zero.mp h2))
