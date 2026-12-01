import OMAStatements.S_mo_23556

namespace OMA.P_mo_23556

open OMA.S_mo_23556

private noncomputable def columns : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 0]]

private theorem columns_independent : LinearIndependent ℝ columns := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h₁ := congrFun hg (1 : Fin 2)
  have h₀ := congrFun hg (0 : Fin 2)
  simp [columns, Pi.add_apply, smul_eq_mul] at h₁ h₀
  rw [Fin.forall_fin_two]
  exact ⟨h₁, by simpa [h₁] using h₀⟩

private theorem fixed_points :
    (∀ i, coefficient columns ![4, 0] 3 (1 / 2) ![1, 0] i = ![1, 0] i) ∧
    (∀ i, coefficient columns ![4, 0] 3 (1 / 2) ![0, 2] i = ![0, 2] i) := by
  have sqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [Fin.forall_fin_two, Fin.forall_fin_two]
  constructor <;> constructor <;>
    norm_num [coefficient, columns, Fin.sum_univ_two, Finset.univ_fin2,
      ← Real.sqrt_eq_rpow, sqrt_quarter]

end OMA.P_mo_23556

open OMA.P_mo_23556 in
/-- The two columns `(1, 1)` and `(1, 0)` give distinct fixed points `(1, 0)` and `(0, 2)`
for response `(4, 0)`, threshold `3`, and exponent `1/2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_23556.main) := by
  intro h
  have unique := (h 2 1 columns ![4, 0] 3 (1 / 2) columns_independent
    (by norm_num) (by norm_num)).2
  have heq := unique ![1, 0] ![0, 2] fixed_points.1 fixed_points.2
  have h₀ := congrFun heq (0 : Fin 2)
  norm_num at h₀
