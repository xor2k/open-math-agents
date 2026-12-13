import OMAStatements.S_mo_353737
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353737.main) := by
  intro H
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  let f : ℕ → Fin 2 × ℝ → Fin 3 → ℝ :=
    fun n x => ![x.2, if x.1 = 0 then 0 else d n, 0]
  let g : Fin 2 × ℝ → Fin 3 → ℝ := fun x => ![x.2, 0, 0]
  have hi (n : ℕ) : Function.Injective (f n) := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have h₀ : s = t := congrFun h 0
    have h₁ := congrFun h 1
    subst t
    fin_cases i <;> fin_cases j <;>
      simp [f, (hd n).ne, (hd n).ne'] at h₁ ⊢
  have hg : Function.Injective g := by
    apply H f g hi
    · intro n i
      refine ⟨![0, if i = 0 then 0 else d n, 0], ![1, 0, 0], ?_, ?_⟩
      · simp [Fin.sum_univ_succ]
      · intro t
        funext k
        fin_cases k <;> simp [f]
    · apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      have ht : Filter.Tendsto d Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
      intro x
      apply (dist_pi_lt_iff hε).mpr
      intro k
      fin_cases k <;> by_cases hx : x.1 = 0 <;>
        simp [f, g, hx, Real.dist_eq, abs_of_pos (hd n), hε, hn]
  exact absurd (congrArg Prod.fst (hg (a₁ := (0, 0)) (a₂ := (1, 0)) rfl)) (by decide)
