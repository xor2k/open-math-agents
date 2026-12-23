import OMAStatements.S_mo_168577
import Mathlib

open OMA.S_mo_168577

namespace OMA_Helpers

lemma bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (n : ℤ) (h : x = n * y) : y ≤ x := by
  have hn : (0 : ℝ) < n := by
    by_contra! hle
    exact hx.not_ge (h ▸ mul_nonpos_of_nonpos_of_nonneg hle hy.le)
  have hn' : 0 < n := by exact_mod_cast hn
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [h]
  exact le_mul_of_one_le_left hy.le hone

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_168577.main := by
  intro F P Q hp hq hf ht hs hg he hl ha
  have hi : (F 0).im = 0 := by
    have h := congrArg Complex.im (hs 0)
    simp at h
    linarith
  have h2 := he 0
  norm_num at h2
  have h3 := hg 4 1 11 3 (by decide) (by decide) (-1/3) 0 (by norm_num) (by norm_num)
  norm_num at h3
  have ht2 := ht (-1/2)
  norm_num at ht2
  have hs3 := hs (1/3)
  norm_num at hs3
  have hr := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  have hr3 := congrArg Complex.re h3
  have hc := congrArg Complex.re hs3
  norm_num at hr him hr3 hc
  have u : (second F).re = -(5 * (F 0).re) / 2 := by
    norm_num [second]
    linarith
  have v : (third F).re = -(5 * (F 0).re) / 2 := by
    norm_num [third, ← ht2]
    linarith
  have w : (second F).im = -(third F).im := by
    norm_num [second, third, ← ht2]
    linarith
  rw [u, v, w] at ha
  have htpos : 0 < (third F).im := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hf.le h]
  have hpos : 0 < 5 * (F 0).re := by positivity
  unfold periodLattice at hl
  rw [u, v, w] at hl
  have hp' : 5 * (F 0).re = P := by
    apply le_antisymm
    · obtain ⟨m, n, hm, hn⟩ := (hl P 0).mpr ⟨1, 0, by simp⟩
      have heq : (n : ℝ) = m := by
        apply mul_right_cancel₀ htpos.ne'
        linarith
      rw [heq] at hm
      apply bound hp hpos (-m)
      push_cast
      linarith
    · obtain ⟨m, n, hm, hn⟩ := (hl (5 * (F 0).re) 0).mp
        ⟨-1, -1, by push_cast; ring, by push_cast; ring⟩
      have hz : (n : ℝ) = 0 := (mul_eq_zero.mp hn.symm).resolve_right hq.ne'
      rw [hz, zero_mul, add_zero] at hm
      exact bound hpos hp m hm
  have hq' : (third F).im = Q := by
    apply le_antisymm
    · obtain ⟨m, n, _, hn⟩ := (hl (P / 2) Q).mpr ⟨0, 1, by simp⟩
      apply bound hq htpos (n - m)
      push_cast
      linarith
    · obtain ⟨m, n, _, hn⟩ := (hl (-(5 * (F 0).re) / 2) (third F).im).mp
        ⟨0, 1, by simp⟩
      exact bound htpos hq n hn
  rw [hp'] at u v
  rw [hq'] at w
  have h0 : (F 0).re = P / 5 := by linarith
  refine ⟨h0, hi, u, w, v, hq', ?_, ?_, ?_⟩
  · rw [normalized, h0, hi, zero_div, add_zero]
    field_simp
  · rw [normalized, u, w]
    field_simp
    ring
  · rw [normalized, v, hq']
    field_simp
    ring
