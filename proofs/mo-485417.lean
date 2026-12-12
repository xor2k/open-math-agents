import OMAStatements.S_mo_485417
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace OMA.Mo485417Proof

open OMA.S_mo_485417

private theorem comparison (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hab : c ≤ a + b) (hac : a - b ≤ c) (hbc : b - a ≤ c) :
    -1 ≤ compCos a b c ∧ compCos a b c ≤ 1 ∧
    0 ≤ compAngle a b c ∧ compAngle a b c ≤ Real.pi ∧
    ∃ P Q : ℝ × ℝ, euclidDist2 (0, 0) P = a ∧
      euclidDist2 (0, 0) Q = b ∧ euclidDist2 P Q = c := by
  let t := compCos a b c
  have hd : 0 < 2 * a * b := by positivity
  have hlo : -1 ≤ t := by
    change -1 ≤ (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)
    apply (le_div_iff₀ hd).2
    have h := (sq_le_sq₀ hc (by positivity : 0 ≤ a + b)).2 hab
    nlinarith only [h]
  have hhi : t ≤ 1 := by
    change (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) ≤ 1
    apply (div_le_iff₀ hd).2
    have h : (a - b) ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith only [hbc]) hac
    nlinarith only [h]
  let s := Real.sqrt (1 - t ^ 2)
  have hs : s ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by simpa using sq_le_sq' hlo hhi))
  have ht : t * (2 * a * b) = a ^ 2 + b ^ 2 - c ^ 2 :=
    div_mul_cancel₀ _ hd.ne'
  refine ⟨hlo, hhi, Real.arccos_nonneg t, Real.arccos_le_pi t,
    (a, 0), (b * t, b * s), ?_, ?_, ?_⟩
  · simpa [euclidDist2] using Real.sqrt_sq ha.le
  · change Real.sqrt ((0 - b * t) ^ 2 + (0 - b * s) ^ 2) = b
    rw [show (0 - b * t) ^ 2 + (0 - b * s) ^ 2 = b ^ 2 by
          linear_combination b ^ 2 * hs, Real.sqrt_sq hb.le]
  · change Real.sqrt ((a - b * t) ^ 2 + (0 - b * s) ^ 2) = c
    rw [show (a - b * t) ^ 2 + (0 - b * s) ^ 2 = c ^ 2 by
          linear_combination b ^ 2 * hs - ht, Real.sqrt_sq hc]

private theorem dot_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ dot3 u u := by
  simp only [dot3, ← sq]
  positivity

private theorem sphere_comparison (u v : Fin 3 → ℝ)
    (hu : euclidNorm3 u = 1) (hv : euclidNorm3 v = 1) :
    -1 ≤ dot3 u v ∧ dot3 u v ≤ 1 ∧
    euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (sphereDist u v / 2) ∧
    0 ≤ sphereDist u v - euclidNorm3 (fun i => u i - v i) ∧
    sphereDist u v - euclidNorm3 (fun i => u i - v i) ≤ sphereDist u v ^ 3 / 24 := by
  have hu' := Real.sq_sqrt (dot_self_nonneg u)
  have hv' := Real.sq_sqrt (dot_self_nonneg v)
  rw [← euclidNorm3, hu, one_pow] at hu'
  rw [← euclidNorm3, hv, one_pow] at hv'
  have hsum : dot3 (fun i => u i + v i) (fun i => u i + v i) = 2 + 2 * dot3 u v := by
    simp only [dot3] at hu' hv' ⊢
    nlinarith only [hu', hv']
  have hdiff : dot3 (fun i => u i - v i) (fun i => u i - v i) = 2 - 2 * dot3 u v := by
    simp only [dot3] at hu' hv' ⊢
    nlinarith only [hu', hv']
  have hlo : -1 ≤ dot3 u v := by
    have h := dot_self_nonneg (fun i => u i + v i)
    rw [hsum] at h
    linarith only [h]
  have hhi : dot3 u v ≤ 1 := by
    have h := dot_self_nonneg (fun i => u i - v i)
    rw [hdiff] at h
    linarith only [h]
  let d := sphereDist u v
  have hd : 0 ≤ d := Real.arccos_nonneg _
  have hdpi : d ≤ Real.pi := Real.arccos_le_pi _
  have hhalf : 0 ≤ d / 2 := by positivity
  have hsin : 0 ≤ Real.sin (d / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hhalf (by linarith only [hd, hdpi])
  have hcos : Real.cos (2 * (d / 2)) = dot3 u v := by
    rw [show 2 * (d / 2) = d by ring]
    exact Real.cos_arccos hlo hhi
  rw [Real.cos_two_mul_eq_one_sub] at hcos
  have hchord : euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (d / 2) := by
    rw [euclidNorm3, hdiff,
      show 2 - 2 * dot3 u v = (2 * Real.sin (d / 2)) ^ 2 by nlinarith only [hcos],
      Real.sqrt_sq (by positivity)]
  refine ⟨hlo, hhi, hchord, ?_, ?_⟩
  · change 0 ≤ d - euclidNorm3 (fun i => u i - v i)
    rw [hchord]
    linarith only [Real.sin_le hhalf]
  · change d - euclidNorm3 (fun i => u i - v i) ≤ d ^ 3 / 24
    rw [hchord]
    nlinarith only [Real.sin_ge_sub_cube hhalf]

end OMA.Mo485417Proof

open OMA.S_mo_485417 OMA.Mo485417Proof

theorem OMA.solution : type_of% @OMA.S_mo_485417.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, sphere_comparison⟩
  · intro X _ x y z hxy hxz
    apply comparison (dist x y) (dist x z) (dist y z)
      (dist_pos.mpr hxy) (dist_pos.mpr hxz) dist_nonneg
    · exact dist_triangle_left y z x
    · linarith only [dist_triangle_right x y z]
    · have h := dist_triangle_right x z y
      rw [dist_comm z y] at h
      linarith only [h]
  · intro a b c' c ha hb hc' hcc
    have hd : 0 < 2 * a * b := by positivity
    have hs : c' ^ 2 ≤ c ^ 2 := (sq_le_sq₀ hc' (hc'.trans hcc)).2 hcc
    have hcos : compCos a b c ≤ compCos a b c' := by
      unfold compCos
      exact div_le_div_of_nonneg_right (by linarith only [hs]) hd.le
    unfold compAngle
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
    exact sub_le_sub_left (Real.monotone_arcsin hcos) _
  · intro X _ k hk o p α hα hsum
    exact sub_nonneg.mpr ((Finset.sum_le_sum fun i _ => hα i).trans hsum)
  · intro X V _ _ ι ε η hε _ hnet hmetric
    refine ⟨{q | dist q.1 (ι q.2) ≤ ε}, hnet, ?_, ?_⟩
    · intro v
      exact ⟨ι v, by simpa using hε⟩
    · intro x x' y y' hy hy'
      change dist x (ι y) ≤ ε at hy
      change dist x' (ι y') ≤ ε at hy'
      have hforward := dist_triangle4 x (ι y) (ι y') x'
      have hbackward := dist_triangle4 (ι y) x x' (ι y')
      rw [dist_comm (ι y') x'] at hforward
      rw [dist_comm (ι y) x] at hbackward
      obtain ⟨hl, hh⟩ := abs_le.mp (hmetric y y')
      exact abs_le.mpr ⟨by linarith only [hbackward, hy, hy', hh],
        by linarith only [hforward, hy, hy', hl]⟩
