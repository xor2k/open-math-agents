import OMAStatements.S_mo_437030

namespace OMA.Mo437030Counterexample

open Matrix
open OMA.S_mo_437030

private abbrev M := Matrix (Fin 6) (Fin 6) ℝ

private def a : M :=
  !![0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]
private def b : M :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]
private def c : M :=
  !![0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]
private def b' : M :=
  !![0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0]
private def c' : M :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0]

private noncomputable def q (x : ℝ) : M :=
  !![x, 0, 0, x, 0, 0;
     0, x, x, 0, 0, 0;
     x / 2, -x / 2, x / 2, -x / 2, x, 0;
     -x / 2, x / 2, -x / 2, x / 2, x, 0;
     x / 2, x / 2, -x / 2, -x / 2, 0, x;
     -x / 2, -x / 2, x / 2, x / 2, 0, x]

private def d (t : ℝ) : M :=
  Matrix.diagonal ![1, 1, 1, 1, 1, t]

set_option maxHeartbeats 0 in
private theorem q_orthogonal (x : ℝ) (hx : x * x = 1 / 2) :
    (q x)ᵀ * q x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [q, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
    nlinarith

set_option maxHeartbeats 0 in
private theorem q_intertwines (x : ℝ) :
    q x * a = a * q x ∧ q x * b = b' * q x ∧ q x * c = c' * q x := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [q, a, b, c, b', c', Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 0 in
private theorem d_commutes (t : ℝ) :
    d t * a = a * d t ∧ d t * b = b * d t ∧ d t * c = c * d t := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [d, a, b, c, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]

private theorem det_d (t : ℝ) : (d t).det = t := by
  rw [d, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

set_option maxHeartbeats 0 in
private theorem d_orthogonal (t : ℝ) (ht : t * t = 1) :
    (d t)ᵀ * d t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [d, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Fin.sum_univ_succ, ht]

private theorem conjugates (g u v : M) (h : IsUnit g.det)
    (huv : g * u = v * g) : g * u * g⁻¹ = v := by
  rw [huv, mul_assoc, Matrix.mul_nonsing_inv g h, mul_one]

private theorem conjugacy :
    ∃ g ∈ Matrix.specialOrthogonalGroup (Fin 6) ℝ,
      (fun h => g * h * g⁻¹) '' H₁ = H₂ := by
  let x := Real.sqrt 2 / 2
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : x * x = 1 / 2 := by dsimp [x]; nlinarith
  let t := (q x).det
  have ht : t * t = 1 := by
    have hh := congrArg Matrix.det (q_orthogonal x hx)
    simpa [t, Matrix.det_mul, Matrix.det_transpose] using hh
  let g := q x * d t
  have hg : gᵀ * g = 1 := by
    calc
      gᵀ * g = (d t)ᵀ * ((q x)ᵀ * q x) * d t := by
        simp only [g, Matrix.transpose_mul, mul_assoc]
      _ = 1 := by rw [q_orthogonal x hx, mul_one, d_orthogonal t ht]
  have hgdet : g.det = 1 := by
    dsimp only [g]
    rw [Matrix.det_mul, det_d]
    exact ht
  have hunit : IsUnit g.det := by rw [hgdet]; exact isUnit_one
  obtain ⟨ha, hb, hc⟩ := q_intertwines x
  obtain ⟨hda, hdb, hdc⟩ := d_commutes t
  have lift_eq (u v : M) (hu : d t * u = u * d t)
      (hv : q x * u = v * q x) : g * u = v * g := by
    dsimp [g]
    rw [mul_assoc, hu, ← mul_assoc, hv, mul_assoc]
  refine ⟨g, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, hgdet⟩, ?_⟩
  · change g ∈ Matrix.unitaryGroup (Fin 6) ℝ
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  · change (fun h : M => g * h * g⁻¹) '' ({1, a, b, c} : Set M) = {1, a, b', c'}
    have h1 : g * (1 : M) * g⁻¹ = 1 :=
      conjugates g 1 1 hunit (by simp)
    simp only [Set.image_insert_eq, Set.image_singleton, h1,
      conjugates g a a hunit (lift_eq a a hda ha),
      conjugates g b b' hunit (lift_eq b b' hdb hb),
      conjugates g c c' hunit (lift_eq c c' hdc hc)]

end OMA.Mo437030Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437030.main) :=
  fun h => h.2 OMA.Mo437030Counterexample.conjugacy
