import OMAStatements.S_mo_457054
import Mathlib

namespace H457054

theorem bound (y : ℝ → ℝ)
    (hy : ∀ s, 0 ≤ s → HasDerivWithinAt y (-(y s) ^ 3) (Set.Ici 0) s) (t : ℝ) (ht : 0 < t) :
    y t ^ 2 ≤ 1 / (2 * t) := by
  have hd2 : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => y s ^ 2)
      (2 * y s * (-(y s) ^ 3)) (Set.Ici 0) s := by
    intro s hs
    have := (hy s hs).fun_pow 2
    exact this.congr_deriv (by norm_num)
  have hu : AntitoneOn (fun s => y s ^ 2) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => 2 * y s * (-(y s) ^ 3)) (convex_Ici 0)
      (fun s hs => (hd2 s hs).continuousWithinAt) (fun s hs => ?_) (fun s _ => ?_)
    · rw [interior_Ici] at hs ⊢
      exact (hd2 s (le_of_lt hs)).mono Set.Ioi_subset_Ici_self
    · nlinarith [pow_two_nonneg (y s ^ 2)]
  by_cases h0 : y t = 0
  · rw [h0]; norm_num; positivity
  have pos : ∀ s ∈ Set.Icc 0 t, 0 < y s ^ 2 := fun s hs =>
    lt_of_lt_of_le (by positivity) (hu hs.1 (le_of_lt ht) hs.2)
  have hdv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt (fun s => (y s ^ 2)⁻¹ - 2 * s) 0 (Set.Icc 0 t) s := by
    intro s hs
    have h1 := ((hd2 s hs.1).mono (Set.Icc_subset_Ici_self : Set.Icc (0:ℝ) t ⊆ Set.Ici 0)).fun_inv (ne_of_gt (pos s hs))
    have h2 := (h1.fun_sub ((hasDerivWithinAt_id s (Set.Icc 0 t)).const_mul 2))
    have hp := pos s hs
    have hne : y s ≠ 0 := by rintro h; rw [h] at hp; norm_num at hp
    refine h2.congr_deriv ?_
    field_simp
    ring
  have hm : MonotoneOn (fun s => (y s ^ 2)⁻¹ - 2 * s) (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ => 0) (convex_Icc 0 t)
      (fun s hs => (hdv s hs).continuousWithinAt) (fun s hs => ?_) (fun s _ => le_refl 0)
    exact (hdv s (interior_subset hs)).mono interior_subset
  have := hm ⟨le_refl 0, le_of_lt ht⟩ ⟨le_of_lt ht, le_refl t⟩ (le_of_lt ht)
  simp only at this
  have p0 := pos 0 ⟨le_refl 0, le_of_lt ht⟩
  have pt := pos t ⟨le_of_lt ht, le_refl t⟩
  have : 2 * t ≤ 1 / y t ^ 2 := by
    have : 0 < (y 0 ^ 2)⁻¹ := by positivity
    rw [one_div]
    linarith
  rw [le_div_iff₀ pt] at this
  rw [le_div_iff₀ (by positivity)]
  linarith

end H457054

theorem OMA.solution : type_of% @OMA.S_mo_457054.main := by
  intro X hX hd t ht
  refine ⟨fun y => 1 / (1 + y ^ 2), by fun_prop (disch := intro; positivity), ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun r : ℝ => 1 + r ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop two_ne_zero)
    have h2 := (tendsto_inv_atTop_zero.comp h1).comp (tendsto_norm_cocompact_atTop (E := ℝ))
    refine h2.congr (fun y => ?_)
    simp [Function.comp, one_div, Real.norm_eq_abs, sq_abs]
  · intro hT
    have hb : ∀ x, 1 / (1 + 1 / (2 * t)) ≤ 1 / (1 + X x t ^ 2) := by
      intro x
      have := H457054.bound (X x) (hd x) t ht
      gcongr
    have hc : (0:ℝ) < 1 / (1 + 1 / (2 * t)) := by positivity
    have := hT.eventually (gt_mem_nhds hc)
    obtain ⟨x, hx⟩ := this.exists
    linarith [hb x]
