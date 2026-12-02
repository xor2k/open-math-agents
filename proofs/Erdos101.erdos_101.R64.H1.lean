import OMAReductions.R_Erdos101_erdos_101_R64
import Mathlib

/-! The Apollonius locus, harmonic division, and pole identity in the Euclidean plane. -/

open EuclideanGeometry
open AffineMap (lineMap)

private lemma lineMap_coord (A B : ℝ²) (t : ℝ) (i : Fin 2) :
    lineMap A B t i = A i + t * (B i - A i) := by
  simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, add_comm]

private lemma lineMap_half_coord (A B : ℝ²) (i : Fin 2) :
    lineMap A B (1 / 2 : ℝ) i = (A i + B i) / 2 := by
  rw [lineMap_coord]
  ring

private def squaredDist (P Q : ℝ²) : ℝ :=
  (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2

private lemma squaredDist_lineMap (A B : ℝ²) (s t : ℝ) :
    squaredDist (lineMap A B s) (lineMap A B t) = (s - t) ^ 2 * squaredDist A B := by
  simp only [squaredDist, lineMap_coord]
  ring

private lemma ratio_coord {r : ℝ} (hplus : 1 + r ≠ 0) (hminus : r - 1 ≠ 0) (a b x : ℝ) :
    (x - a) ^ 2 - r ^ 2 * (x - b) ^ 2 =
      (1 - r ^ 2) * ((x - (a + r / (1 + r) * (b - a))) * (x - (a + r / (r - 1) * (b - a)))) := by
  field_simp [hplus, hminus]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R64.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R64.H1
  intro _ _ _ A B₀ r hr hr_ne
  let u := r / (1 + r)
  let v := r / (r - 1)
  let c := r ^ 2 / (r ^ 2 - 1)
  let D := lineMap A B₀ u
  let E := lineMap A B₀ v
  let O := lineMap D E (1 / 2 : ℝ)
  have hplus : 1 + r ≠ 0 := by positivity
  have hminus : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
  have hfactor : r ^ 2 - 1 = (1 + r) * (r - 1) := by ring
  have hne : 1 - r ^ 2 ≠ 0 := by
    rw [← neg_sub, hfactor]
    exact neg_ne_zero.mpr (mul_ne_zero hplus hminus)
  have hsum : u + v = 2 * c := by
    dsimp only [u, v, c]
    rw [hfactor, div_add_div _ _ hplus hminus, ← mul_div_assoc]
    congr 1
    ring
  have hprod : u * v = c := by
    dsimp only [u, v, c]
    rw [hfactor, div_mul_div_comm, pow_two]
  have hcenter : O = lineMap A B₀ c := by
    apply PiLp.ext
    intro i
    simp only [O, D, E, lineMap_coord]
    linear_combination ((B₀ i - A i) / 2) * hsum
  refine ⟨hcenter, ?_, ?_, ?_, ?_⟩
  · change dist A D * dist B₀ E = dist B₀ D * dist A E
    have hharmonic : u * (1 - v) = -((1 - u) * v) := by
      linear_combination hsum - 2 * hprod
    simp only [D, E, dist_left_lineMap, dist_right_lineMap, Real.norm_eq_abs]
    calc
      (|u| * dist A B₀) * (|1 - v| * dist A B₀) =
          |u * (1 - v)| * dist A B₀ ^ 2 := by
        rw [abs_mul]
        ring
      _ = (|1 - u| * dist A B₀) * (|v| * dist A B₀) := by
        rw [hharmonic, abs_neg, abs_mul]
        ring
  · change squaredDist O A * squaredDist O B₀ = squaredDist D O ^ 2
    have hscale : c * (c - 1) = (u - c) ^ 2 := by
      linear_combination hprod - u * hsum
    have hpole :
        squaredDist (lineMap A B₀ c) (lineMap A B₀ (0 : ℝ)) *
          squaredDist (lineMap A B₀ c) (lineMap A B₀ (1 : ℝ)) =
        squaredDist (lineMap A B₀ u) (lineMap A B₀ c) ^ 2 := by
      simp only [squaredDist_lineMap, sub_zero]
      calc
        c ^ 2 * squaredDist A B₀ * ((c - 1) ^ 2 * squaredDist A B₀) =
            (c * (c - 1)) ^ 2 * squaredDist A B₀ ^ 2 := by ring
        _ = _ := by
          rw [hscale]
          ring
    rw [hcenter]
    simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using hpole
  · intro X
    let dot : ℝ := (X 0 - D 0) * (X 0 - E 0) + (X 1 - D 1) * (X 1 - E 1)
    have hratio (i : Fin 2) :
        (X i - A i) ^ 2 - r ^ 2 * (X i - B₀ i) ^ 2 =
          (1 - r ^ 2) * ((X i - D i) * (X i - E i)) := by
      simpa only [D, E, lineMap_coord, u, v] using ratio_coord hplus hminus (A i) (B₀ i) (X i)
    have hweighted : squaredDist X A - r ^ 2 * squaredDist X B₀ = (1 - r ^ 2) * dot := by
      dsimp only [squaredDist, dot]
      linear_combination hratio 0 + hratio 1
    have horth : squaredDist X A = r ^ 2 * squaredDist X B₀ ↔ dot = 0 := by
      rw [← sub_eq_zero, hweighted, mul_eq_zero]
      exact or_iff_right hne
    have hmid (i : Fin 2) :
        (X i - O i) ^ 2 - (D i - O i) ^ 2 = (X i - D i) * (X i - E i) := by
      simp only [O, lineMap_half_coord]
      ring
    have hcircle : squaredDist X O - squaredDist D O = dot := by
      dsimp only [squaredDist, dot]
      linear_combination hmid 0 + hmid 1
    have hdiameter : dot = 0 ↔ squaredDist X O = squaredDist D O := by
      rw [← hcircle, sub_eq_zero]
    exact ⟨horth, horth.trans hdiameter⟩
  · intro L _ hA hB
    have hD : D ∈ L := AffineMap.lineMap_mem u hA hB
    have hE : E ∈ L := AffineMap.lineMap_mem v hA hB
    exact ⟨hD, hE, AffineMap.lineMap_mem (1 / 2 : ℝ) hD hE⟩
