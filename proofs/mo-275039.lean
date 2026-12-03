import OMAStatements.S_mo_275039
import Mathlib

open OMA.S_mo_275039

lemma id_symplectomorphism (n : Type) [Fintype n] [DecidableEq n] (A : Set (E n)) :
    IsSymplectomorphism A Set.univ (fun y => y) (fun y => y) := by
  refine ⟨(contDiff_id : ContDiff ℝ ⊤ (id : E n → E n)).contDiffOn,
    (contDiff_id : ContDiff ℝ ⊤ (id : E n → E n)).contDiffOn,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro x _
  have hfd : fderiv ℝ (fun y : E n => y) x = ContinuousLinearMap.id ℝ (E n) := by simp
  have h1 : (fderiv ℝ (fun y : E n => y) x).toLinearMap =
      (LinearMap.id : ((n ⊕ n) → ℝ) →ₗ[ℝ] ((n ⊕ n) → ℝ)) := by
    rw [hfd]
    exact LinearMap.ext fun _ => by simp
  have h2 : LinearMap.toMatrix' (fderiv ℝ (fun y : E n => y) x).toLinearMap = 1 := by
    rw [h1]
    exact Matrix.ext fun i j => by simp [Matrix.one_apply, Pi.single_apply]
  rw [h2]
  exact one_mem (Matrix.symplecticGroup n ℝ)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275039.main) := by
  rintro ⟨n, hFin, hDec, _, A, _, _, _, h⟩
  have hStar : StarConvex ℝ (0 : E n) Set.univ := by simp [StarConvex]
  exact h Set.univ 0 (fun y => y) (fun y => y) isOpen_univ hStar
    (@id_symplectomorphism n hFin hDec A)
