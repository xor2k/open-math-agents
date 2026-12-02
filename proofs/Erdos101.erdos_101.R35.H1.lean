import OMAReductions.R_Erdos101_erdos_101_R35
import Mathlib

/-!
# Radial heights and normal-tangent coordinates in the plane

A perpendicular bisector meets the parabola `t ↦ (t, t ^ 2)` at finitely many points.
This gives a center with distinct radial heights on any finite set.
-/

open EuclideanGeometry

namespace OMA.R_Erdos101_erdos_101_R35

private lemma plane_ext {p q : ℝ²} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i <;> assumption

open Polynomial in
/-- On the parabola of candidate centers, each pair excludes the roots of a nonzero polynomial. -/
private lemma exists_radial_center (S : Finset ℝ²) :
    ∃ o : ℝ², Set.InjOn (fun p : ℝ² => (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)
      (S : Set ℝ²) := by
  let difference (p q : ℝ²) : ℝ[X] :=
    C (p 0 ^ 2 + p 1 ^ 2 - (q 0 ^ 2 + q 1 ^ 2)) +
      C (2 * (q 0 - p 0)) * X + C (2 * (q 1 - p 1)) * X ^ 2
  let bad (pq : ℝ² × ℝ²) : Set ℝ := {t | (difference pq.1 pq.2).IsRoot t}
  have hfinite : (⋃ pq ∈ (S.offDiag : Set (ℝ² × ℝ²)), bad pq).Finite := by
    apply S.offDiag.finite_toSet.biUnion
    intro pq hpq
    obtain ⟨p, q⟩ := pq
    have hne : p ≠ q := (Finset.mem_offDiag.mp (Finset.mem_coe.mp hpq)).2.2
    apply Polynomial.finite_setOfPred_isRoot
    intro hzero
    apply hne
    have h₀ := congrArg (fun P : ℝ[X] => P.coeff 1) hzero
    have h₁ := congrArg (fun P : ℝ[X] => P.coeff 2) hzero
    norm_num only [difference, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow,
      coeff_zero, if_true, if_false, zero_add, add_zero] at h₀ h₁
    exact plane_ext (by linarith [h₀]) (by linarith [h₁])
  obtain ⟨t, ht⟩ := hfinite.exists_notMem
  refine ⟨WithLp.toLp 2 ![t, t ^ 2], ?_⟩
  intro p hp q hq he
  by_contra hpq
  have hpairs : (p, q) ∈ (S.offDiag : Set (ℝ² × ℝ²)) :=
    Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩)
  apply ht
  refine Set.mem_iUnion₂.mpr ⟨(p, q), hpairs, ?_⟩
  change (difference p q).IsRoot t
  rw [Polynomial.IsRoot.def]
  simp only [difference, eval_add, eval_C, eval_mul, eval_X, eval_pow]
  change (p 0 - t) ^ 2 + (p 1 - t ^ 2) ^ 2 = (q 0 - t) ^ 2 + (q 1 - t ^ 2) ^ 2 at he
  linear_combination he

/-- Rotating a direction vector gives a normal, and the two projections determine the point. -/
private lemma line_parameters (o : ℝ²) {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) :
    ∃ A Bc C : ℝ, 0 < A ^ 2 + Bc ^ 2 ∧
      (∀ p : ℝ², p ∈ L ↔ A * (p 0 - o 0) + Bc * (p 1 - o 1) = C) ∧
      Set.InjOn (fun p : ℝ² => Bc * (p 0 - o 0) - A * (p 1 - o 1)) (L : Set ℝ²) ∧
      (∀ p ∈ L,
        (A ^ 2 + Bc ^ 2) * ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) =
          C ^ 2 + (Bc * (p 0 - o 0) - A * (p 1 - o 1)) ^ 2) := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  let A := a 1 - b 1
  let Bc := b 0 - a 0
  let normal (p : ℝ²) := A * (p 0 - o 0) + Bc * (p 1 - o 1)
  let tangent (p : ℝ²) := Bc * (p 0 - o 0) - A * (p 1 - o 1)
  have hD : 0 < A ^ 2 + Bc ^ 2 := by
    by_cases hA : A = 0
    · have hBc : Bc ≠ 0 := by
        intro hBc
        exact hab (plane_ext (sub_eq_zero.mp hBc).symm (sub_eq_zero.mp hA))
      simpa [hA] using sq_pos_of_ne_zero hBc
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hA) (sq_nonneg Bc)
  have point_eq {p q : ℝ²} (hn : normal p = normal q) (ht : tangent p = tangent q) :
      p = q := by
    dsimp only [normal, tangent] at hn ht
    apply plane_ext
    · have h : (A ^ 2 + Bc ^ 2) * (p 0 - q 0) = 0 := by
        linear_combination A * hn + Bc * ht
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD.ne')
    · have h : (A ^ 2 + Bc ^ 2) * (p 1 - q 1) = 0 := by
        linear_combination Bc * hn - A * ht
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD.ne')
  have line_coord (t : ℝ) (i : Fin 2) : AffineMap.lineMap a b t i = t * (b i - a i) + a i := by
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
  have normal_line (t : ℝ) : normal (AffineMap.lineMap a b t) = normal a := by
    simp only [normal, A, Bc, line_coord]
    ring
  have tangent_line (t : ℝ) :
      tangent (AffineMap.lineMap a b t) = tangent a + t * (A ^ 2 + Bc ^ 2) := by
    simp only [tangent, A, Bc, line_coord]
    ring
  have hnormal (p : ℝ²) : p ∈ line[ℝ, a, b] ↔ normal p = normal a := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      exact normal_line t
    · intro hp
      let t := (tangent p - tangent a) / (A ^ 2 + Bc ^ 2)
      refine ⟨t, point_eq ((normal_line t).trans hp.symm) ?_⟩
      rw [tangent_line, show t * (A ^ 2 + Bc ^ 2) = tangent p - tangent a from
        div_mul_cancel₀ _ hD.ne']
      ring
  refine ⟨A, Bc, normal a, hD, hnormal, ?_, ?_⟩
  · intro p hp q hq ht
    exact point_eq (((hnormal p).mp hp).trans ((hnormal q).mp hq).symm) ht
  · intro p hp
    change (A ^ 2 + Bc ^ 2) * ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) =
      (normal a) ^ 2 + (tangent p) ^ 2
    rw [← (hnormal p).mp hp]
    dsimp only [normal, tangent]
    ring

end OMA.R_Erdos101_erdos_101_R35

open OMA.R_Erdos101_erdos_101_R35 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R35.H1 := by
  classical
  intro S B hB
  obtain ⟨o, ho⟩ := exists_radial_center S
  have hparams (L : AffineSubspace ℝ ℝ²) (hL : L ∈ B) := line_parameters o (hB L hL)
  choose! A Bc C hcoeff using hparams
  exact ⟨o, A, Bc, C, ho, hcoeff⟩
