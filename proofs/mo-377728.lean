import OMAStatements.S_mo_377728
import Mathlib

open OMA.S_mo_377728

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377728.main) := by
  intro hmain
  let coords : E2 → Fin 3 → ℝ := fun x =>
    Fin.snoc (α := fun _ : Fin 3 => ℝ) (fun i : Fin 2 => x i) 0
  let embed : E2 → E3 := fun x =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (coords x)
  have hcast (x : E2) (i : Fin 2) : embed x i.castSucc = x i := by
    change coords x i.castSucc = x i
    simp only [coords, Fin.snoc_castSucc]
  have hlast (x : E2) : embed x (Fin.last 2) = 0 := by
    change coords x (Fin.last 2) = 0
    simp only [coords, Fin.snoc_last]
  let L : E2 →ₗ[ℝ] E3 :=
    { toFun := embed
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [PiLp.add_apply, hlast, add_zero]
        · simp only [PiLp.add_apply, hcast]
      map_smul' := by
        intro c x
        change embed (c • x) = c • embed x
        apply PiLp.ext
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [PiLp.smul_apply, hlast, smul_zero]
        · simp only [PiLp.smul_apply, hcast] }
  let F : E2 →L[ℝ] E3 := L.toContinuousLinearMap
  have hF (x : E2) : F x = embed x := rfl
  have hinj : Function.Injective (F : E2 → E3) := by
    intro x y hxy
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z : E3 => z i.castSucc) hxy
    simpa only [hF, hcast] using hi
  let n : E3 := EuclideanSpace.single (Fin.last 2) (1 : ℝ)
  let N : E2 → E3 := fun _ => n
  have hone {k : ℕ} (i : Fin k) :
      ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin k)).norm_eq_one i
  have hderivN (p : E2) : fderiv ℝ N p = 0 := fderiv_const_apply n
  have hsecond (p u v : E2) : second F N p u v = 0 := by
    simp only [second, hderivN, ContinuousLinearMap.zero_apply, inner_zero_left, neg_zero]
  obtain ⟨r, hr, hisolated⟩ :=
    hmain F N F.contDiff (by exact contDiff_const) hinj
      (by
        intro p u v
        simp only [ContinuousLinearMap.fderiv, hF, PiLp.inner_apply]
        rw [Fin.sum_univ_castSucc (n := 2)]
        simp only [hcast, hlast, inner_zero_left, add_zero])
      (fun _ => hone (Fin.last 2))
      (by
        intro p u
        rw [ContinuousLinearMap.fderiv, hF]
        change inner ℝ (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) (embed u) = 0
        rw [EuclideanSpace.inner_single_left, hlast, mul_zero])
      (by
        intro p
        simp only [hsecond, Finset.sum_const_zero])
      0 (hsecond 0)
  let q : E2 := (r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hq : ‖q‖ = r / 2 := by
    change ‖(r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = r / 2
    rw [norm_smul, hone, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  have hdist : dist q (0 : E2) < r := by
    rw [dist_zero_right, hq]
    linarith only [hr]
  have hzero : q = 0 := hisolated q hdist (hsecond q)
  rw [hzero, norm_zero] at hq
  linarith only [hr, hq]
