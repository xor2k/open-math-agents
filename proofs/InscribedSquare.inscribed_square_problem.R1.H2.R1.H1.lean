import OMAReductions.R_InscribedSquare_inscribed_square_problem_R1_H2_R1
import Mathlib

/-! An affine similarity normalizes the curve, and rounding a base point and a side
vector transfers the resulting square approximations to arbitrarily fine lattices. -/

open MeasureTheory Set Topology
open scoped EuclideanGeometry Pointwise

private noncomputable def mesh (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

private def latticePoint (h : ℝ) (i j : ℤ) : ℝ² := !₂[(i : ℝ) * h, (j : ℝ) * h]

private def quarterTurn (b : ℝ²) : ℝ² := !₂[-b 1, b 0]

private def vertices (a b : ℝ²) : Fin 4 → ℝ² :=
  ![a, a + b, a + b + quarterTurn b, a + quarterTurn b]

private lemma quarterTurn_latticePoint (h : ℝ) (u v : ℤ) :
    quarterTurn (latticePoint h u v) = latticePoint h (-v) u := by
  ext k
  fin_cases k <;> simp [quarterTurn, latticePoint, neg_mul]

private lemma quarterTurn_smul (c : ℝ) (b : ℝ²) :
    quarterTurn (c • b) = c • quarterTurn b := by
  ext k
  fin_cases k <;> simp [quarterTurn, PiLp.smul_apply]

-- adapted from `square_identities` in InscribedSquare.inscribed_square_problem.R1.lean
private lemma quarterTurn_dist (b b' : ℝ²) :
    dist (quarterTurn b) (quarterTurn b') = dist b b' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, quarterTurn, Real.dist_eq, sq_abs]
  ring

private lemma vertices_similarity (c : ℝ) (p a b : ℝ²) (k : Fin 4) :
    vertices (c • a + p) (c • b) k = c • vertices a b k + p := by
  fin_cases k <;> simp [vertices, quarterTurn_smul, smul_add, add_assoc, add_left_comm, add_comm]

private lemma vertices_side (a b : ℝ²) : dist (vertices a b 0) (vertices a b 1) = ‖b‖ := by
  change dist a (a + b) = ‖b‖
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left]

private lemma round_coordinate {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |x - (round (x / h) : ℝ) * h| ≤ h / 2 := by
  have he : (x / h - (round (x / h) : ℝ)) * h = x - (round (x / h) : ℝ) * h := by
    rw [sub_mul, div_mul_cancel₀ _ hh.ne']
  rw [← he, abs_mul, abs_of_pos hh]
  calc
    _ ≤ (1 / 2) * h := mul_le_mul_of_nonneg_right (abs_sub_round (x / h)) hh.le
    _ = _ := by ring

private lemma round_point {h : ℝ} (hh : 0 < h) (p : ℝ²) :
    dist (latticePoint h (round (p 0 / h)) (round (p 1 / h))) p ≤ h := by
  apply (sq_le_sq₀ dist_nonneg hh.le).mp
  rw [dist_comm, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, latticePoint, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h₀ := (sq_le_sq₀ (abs_nonneg _) (half_pos hh).le).mpr (round_coordinate hh (p 0))
  have h₁ := (sq_le_sq₀ (abs_nonneg _) (half_pos hh).le).mpr (round_coordinate hh (p 1))
  nlinarith [sq_nonneg h]

private lemma vertices_dist {a a' b b' : ℝ²} {h : ℝ} (hh : 0 ≤ h)
    (ha : dist a' a ≤ h) (hb : dist b' b ≤ h) (k : Fin 4) :
    dist (vertices a' b' k) (vertices a b k) ≤ 3 * h := by
  have hd : dist (quarterTurn b') (quarterTurn b) ≤ h := by rwa [quarterTurn_dist]
  have hab := dist_add_add_le a' b' a b
  have had := dist_add_add_le a' (quarterTurn b') a (quarterTurn b)
  have habd := dist_add_add_le (a' + b') (quarterTurn b') (a + b) (quarterTurn b)
  fin_cases k
  · change dist a' a ≤ _
    linarith
  · change dist (a' + b') (a + b) ≤ _
    linarith
  · change dist (a' + b' + quarterTurn b') (a + b + quarterTurn b) ≤ _
    linarith
  · change dist (a' + quarterTurn b') (a + quarterTurn b) ≤ _
    linarith

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1.H1 := by
  intro normalized γ hγ hnull
  let p := γ 1
  let c := dist (γ 1) (γ (-1))
  have hc : 0 < c := by
    apply dist_pos.mpr
    intro he
    have h := congrArg (fun z : Circle => (z : ℂ)) (hγ.injective he)
    norm_num [Circle.coe_neg, Circle.coe_one] at h
  let γ' (t : Circle) := c⁻¹ • (γ t - p)
  have hemb : IsEmbedding γ' :=
    (Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc.ne')).isEmbedding.comp
      ((Homeomorph.subRight p).isEmbedding.comp hγ)
  have hnull' : volume (Set.range γ') = 0 := by
    have hr : Set.range γ' = c⁻¹ • ((-p) +ᵥ Set.range γ) := by
      rw [← Set.image_smul, ← Set.image_vadd, Set.image_image]
      simpa only [γ', vadd_eq_add, sub_eq_add_neg, add_comm] using
        (Set.range_comp' (fun x : ℝ² => c⁻¹ • (-p +ᵥ x)) γ)
    rw [hr, Measure.addHaar_smul, measure_vadd, hnull, mul_zero]
  have hbase : γ' 1 = 0 := by simp [γ', p]
  have hunit : dist (γ' 1) (γ' (-1)) = 1 := by
    rw [show dist (γ' 1) (γ' (-1)) = ‖c⁻¹‖ * c by
      dsimp only [γ', c]
      rw [dist_smul₀, dist_sub_right]]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
  obtain ⟨K, hK⟩ := normalized γ' hemb hnull' hbase hunit
  let L := c * mesh K
  have hL : 0 < L := mul_pos hc (by unfold mesh; positivity)
  refine ⟨L / 2, half_pos hL, ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (div_pos hε (by norm_num : (0 : ℝ) < 4)) (half_pos hL))
  let h := mesh m
  have hh : 0 < h := by unfold h mesh; positivity
  change h < min (ε / 4) (L / 2) at hm
  have hmesh : 4 * h ≤ ε := by linarith [hm.trans_le (min_le_left _ _)]
  have hsmall : h ≤ L / 2 := (hm.trans_le (min_le_right _ _)).le
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hh hc)
  change mesh N < h / c at hN
  obtain ⟨n, i, j, u, v, hn, hside, hnear⟩ := hK N
  let a := latticePoint (mesh n) i j
  let b := latticePoint (mesh n) u v
  change 4 * mesh n ≤ mesh N at hn
  have herror : c * (4 * mesh n) ≤ h :=
    (mul_le_mul_of_nonneg_left hn hc.le).trans (by rw [mul_comm]; exact (le_div_iff₀ hc).mp hN.le)
  have hbound : mesh K ≤ ‖b‖ := by
    change mesh K ≤ dist a (a + b) at hside
    simpa only [vertices_side] using
      (show mesh K ≤ dist (vertices a b 0) (vertices a b 1) from hside)
  have hnear' (k : Fin 4) : ∃ t, dist (vertices a b k) (γ' t) ≤ 4 * mesh n := by
    rw [vertices, show quarterTurn b = latticePoint (mesh n) (-v) u from
      quarterTurn_latticePoint _ _ _]
    exact hnear k
  let A := c • a + p
  let B := c • b
  let I := round (A 0 / h)
  let J := round (A 1 / h)
  let U := round (B 0 / h)
  let V := round (B 1 / h)
  let A' := latticePoint h I J
  let B' := latticePoint h U V
  have hA : dist A' A ≤ h := round_point hh A
  have hB : dist B' B ≤ h := round_point hh B
  have hBnorm : L ≤ ‖B‖ := by
    change L ≤ ‖c • b‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hbound hc.le
  have hrounded : L / 2 ≤ ‖B'‖ := by
    have hdiff := norm_sub_norm_le B B'
    rw [← dist_eq_norm, dist_comm] at hdiff
    linarith
  have hclose (k : Fin 4) : ∃ t, dist (vertices A' B' k) (γ t) ≤ 4 * h := by
    obtain ⟨t, ht⟩ := hnear' k
    refine ⟨t, (dist_triangle _ (vertices A B k) _).trans ?_⟩
    have hscaled : dist (vertices A B k) (γ t) ≤ h := by
      have hinv : c • γ' t + p = γ t := by
        simp [γ', smul_smul, hc.ne']
      change dist (vertices (c • a + p) (c • b) k) (γ t) ≤ h
      rw [vertices_similarity, ← hinv, dist_add_right, dist_smul₀,
        Real.norm_eq_abs, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left ht hc.le).trans herror
    linarith [vertices_dist hh.le hA hB k]
  refine ⟨m, I, J, U, V, hmesh, ?_, ?_⟩
  · change L / 2 ≤ dist A' (A' + B')
    exact (vertices_side A' B') ▸ hrounded
  · intro k
    have hk := hclose k
    rw [vertices, show quarterTurn B' = latticePoint h (-V) U from
      quarterTurn_latticePoint _ _ _] at hk
    exact hk
