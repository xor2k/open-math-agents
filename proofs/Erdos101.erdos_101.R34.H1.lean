import OMAReductions.R_Erdos101_erdos_101_R34
import Mathlib

/-! Pappus's theorem in homogeneous coordinates given by three affine line equations. -/

namespace OMA.R_Erdos101_erdos_101_R34

open EuclideanGeometry

private abbrev Triple := ℝ × ℝ × ℝ

private def detRows (u v w : Triple) : ℝ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

private def area (a b p : ℝ²) : ℝ :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

private lemma lineMap_coord (a b : ℝ²) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap a b t i = t * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply_module']
  rfl

private lemma area_eq_zero_of_mem {a b p : ℝ²} (hp : p ∈ line[ℝ, a, b]) :
    area a b p = 0 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  simp only [area, lineMap_coord]
  ring

private lemma mem_of_area_eq_zero {a b p : ℝ²} (hab : a ≠ b) (h : area a b p = 0) :
    p ∈ line[ℝ, a, b] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  by_cases hx : b 0 - a 0 = 0
  · have hy : b 1 - a 1 ≠ 0 := by
      intro hy
      apply hab
      apply PiLp.ext
      exact Fin.forall_fin_two.mpr ⟨(sub_eq_zero.mp hx).symm, (sub_eq_zero.mp hy).symm⟩
    have hp : p 0 - a 0 = 0 := by
      rw [area, hx, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left hy
    refine ⟨(p 1 - a 1) / (b 1 - a 1), PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · rw [lineMap_coord, hx, mul_zero, zero_add, sub_eq_zero.mp hp]
    · rw [lineMap_coord, div_mul_cancel₀ _ hy, sub_add_cancel]
  · have ht : (p 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) = p 1 - a 1 := by
      rw [div_mul_eq_mul_div, div_eq_iff hx]
      unfold area at h
      linear_combination -h
    refine ⟨(p 0 - a 0) / (b 0 - a 0), PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · rw [lineMap_coord, div_mul_cancel₀ _ hx, sub_add_cancel]
    · rw [lineMap_coord, ht, sub_add_cancel]

/-- Coefficients of an affine equation through `a` and `b`. -/
private def lineForm (a b : ℝ²) : Triple :=
  (a 1 - b 1, b 0 - a 0, (b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)

private def evalForm (f : Triple) (p : ℝ²) : ℝ :=
  f.1 * p 0 + f.2.1 * p 1 + f.2.2

private lemma evalForm_lineForm (a b p : ℝ²) : evalForm (lineForm a b) p = area a b p := by
  simp only [evalForm, lineForm, area]
  ring

private lemma evalForm_lineMap (f : Triple) (a b : ℝ²) (t : ℝ) :
    evalForm f (AffineMap.lineMap a b t) = (1 - t) * evalForm f a + t * evalForm f b := by
  simp only [evalForm, lineMap_coord]
  ring

private def coords (f g h : Triple) (p : ℝ²) : Triple :=
  (evalForm f p, evalForm g p, evalForm h p)

private lemma det_coords (f g h : Triple) (p q r : ℝ²) :
    detRows (coords f g h p) (coords f g h q) (coords f g h r) =
      detRows f g h * area p q r := by
  simp only [detRows, coords, evalForm, area]
  ring

private lemma join_equation {f g h : Triple} {a b p : ℝ²} {α β : ℝ}
    (ha : evalForm g a = 0) (hb : evalForm f b = 0)
    (hα : evalForm h a = α * evalForm f a) (hβ : evalForm h b = β * evalForm g b)
    (hp : p ∈ line[ℝ, a, b]) : evalForm h p = α * evalForm f p + β * evalForm g p := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  simp only [evalForm_lineMap, ha, hb, hα, hβ]
  ring

/-- The two cross-join equations give a multiple of the difference of the triples
`(β, α, α * β)` and `(β', α', α' * β')`. -/
private lemma intersection_coords {α α' β β' : ℝ} {v : Triple} (hne : α ≠ α')
    (h₁ : v.2.2 = α * v.1 + β' * v.2.1) (h₂ : v.2.2 = α' * v.1 + β * v.2.1) :
    ∃ t : ℝ, v = (t * (β - β'), t * (α - α'), t * (α * β - α' * β')) := by
  rcases v with ⟨x, y, z⟩
  change z = α * x + β' * y at h₁
  change z = α' * x + β * y at h₂
  let t := y / (α - α')
  have hy : t * (α - α') = y := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  have hx : x = t * (β - β') := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h₂ - h₁ - (β - β') * hy
  have hz : z = t * (α * β - α' * β') := by
    rw [h₁, hx, ← hy]
    ring
  exact ⟨t, by rw [← hx, hy, ← hz]⟩

private theorem pappus (a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ : ℝ²)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) (hb₁₂ : b₁ ≠ b₂)
    (ha₃ : a₃ ∈ line[ℝ, a₁, a₂]) (hb₃ : b₃ ∈ line[ℝ, b₁, b₂])
    (ha₁off : a₁ ∉ line[ℝ, b₁, b₂]) (ha₂off : a₂ ∉ line[ℝ, b₁, b₂])
    (ha₃off : a₃ ∉ line[ℝ, b₁, b₂]) (hb₁off : b₁ ∉ line[ℝ, a₁, a₂])
    (hb₂off : b₂ ∉ line[ℝ, a₁, a₂]) (hb₃off : b₃ ∉ line[ℝ, a₁, a₂])
    (hp₁₂ : p₁₂ ∈ line[ℝ, a₁, b₂]) (hp₂₁ : p₁₂ ∈ line[ℝ, a₂, b₁])
    (hp₁₃ : p₁₃ ∈ line[ℝ, a₁, b₃]) (hp₃₁ : p₁₃ ∈ line[ℝ, a₃, b₁])
    (hp₂₃ : p₂₃ ∈ line[ℝ, a₂, b₃]) (hp₃₂ : p₂₃ ∈ line[ℝ, a₃, b₂]) :
    Collinear ℝ ({p₁₂, p₁₃, p₂₃} : Set ℝ²) := by
  let f := lineForm b₁ b₂
  let g := lineForm a₁ a₂
  let h := lineForm a₁ b₁
  have ha₁ : a₁ ∈ line[ℝ, a₁, a₂] := left_mem_affineSpan_pair ℝ a₁ a₂
  have ha₂ : a₂ ∈ line[ℝ, a₁, a₂] := right_mem_affineSpan_pair ℝ a₁ a₂
  have hb₁ : b₁ ∈ line[ℝ, b₁, b₂] := left_mem_affineSpan_pair ℝ b₁ b₂
  have hb₂ : b₂ ∈ line[ℝ, b₁, b₂] := right_mem_affineSpan_pair ℝ b₁ b₂
  have f_zero {b : ℝ²} (hb : b ∈ line[ℝ, b₁, b₂]) : evalForm f b = 0 :=
    (evalForm_lineForm _ _ _).trans (area_eq_zero_of_mem hb)
  have g_zero {a : ℝ²} (ha : a ∈ line[ℝ, a₁, a₂]) : evalForm g a = 0 :=
    (evalForm_lineForm _ _ _).trans (area_eq_zero_of_mem ha)
  have f_ne {a : ℝ²} (ha : a ∉ line[ℝ, b₁, b₂]) : evalForm f a ≠ 0 :=
    fun hz => ha (mem_of_area_eq_zero hb₁₂ ((evalForm_lineForm _ _ _).symm.trans hz))
  have g_ne {b : ℝ²} (hb : b ∉ line[ℝ, a₁, a₂]) : evalForm g b ≠ 0 :=
    fun hz => hb (mem_of_area_eq_zero ha₁₂ ((evalForm_lineForm _ _ _).symm.trans hz))
  have h_a₁ : evalForm h a₁ = 0 := (evalForm_lineForm _ _ _).trans
    (area_eq_zero_of_mem (left_mem_affineSpan_pair ℝ a₁ b₁))
  have h_b₁ : evalForm h b₁ = 0 := (evalForm_lineForm _ _ _).trans
    (area_eq_zero_of_mem (right_mem_affineSpan_pair ℝ a₁ b₁))
  have ha₁b₁ : a₁ ≠ b₁ := by
    intro he
    exact hb₁off (by simpa only [← he] using ha₁)
  have h_a₂ : evalForm h a₂ ≠ 0 := by
    intro hz
    have hm := mem_of_area_eq_zero ha₁b₁ ((evalForm_lineForm _ _ _).symm.trans hz)
    have hl := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a₁ b₁) hm ha₁₂
    exact hb₁off (hl ▸ right_mem_affineSpan_pair ℝ a₁ b₁)
  -- The coordinates of `a₁`, `b₁`, `a₂` form a triangular matrix with nonzero diagonal.
  have hdet : detRows f g h ≠ 0 := by
    intro hz
    apply mul_ne_zero (f_ne ha₁off) (mul_ne_zero (g_ne hb₁off) h_a₂)
    have hd := det_coords f g h a₁ b₁ a₂
    rw [hz, zero_mul] at hd
    simpa only [coords, detRows, g_zero ha₁, f_zero hb₁, h_a₁, h_b₁, g_zero ha₂,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add] using hd
  have area_zero {p q r : ℝ²}
      (hd : detRows (coords f g h p) (coords f g h q) (coords f g h r) = 0) :
      area p q r = 0 :=
    (mul_eq_zero.mp ((det_coords f g h p q r).symm.trans hd)).resolve_left hdet
  let α (a : ℝ²) := evalForm h a / evalForm f a
  let β (b : ℝ²) := evalForm h b / evalForm g b
  have alpha_mul {a : ℝ²} (ha : a ∉ line[ℝ, b₁, b₂]) :
      evalForm h a = α a * evalForm f a := (div_mul_cancel₀ _ (f_ne ha)).symm
  have beta_mul {b : ℝ²} (hb : b ∉ line[ℝ, a₁, a₂]) :
      evalForm h b = β b * evalForm g b := (div_mul_cancel₀ _ (g_ne hb)).symm
  have alpha_ne {a a' : ℝ²} (ha : a ∈ line[ℝ, a₁, a₂]) (ha' : a' ∈ line[ℝ, a₁, a₂])
      (haoff : a ∉ line[ℝ, b₁, b₂]) (ha'off : a' ∉ line[ℝ, b₁, b₂]) (hne : a ≠ a') :
      α a ≠ α a' := by
    intro he
    have hd : detRows (coords f g h a) (coords f g h a') (coords f g h b₁) = 0 := by
      simp only [coords, detRows, g_zero ha, g_zero ha', f_zero hb₁, h_b₁,
        alpha_mul haoff, alpha_mul ha'off, he]
      ring
    have hm := mem_of_area_eq_zero hne (area_zero hd)
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne ha ha' hne] at hm
    exact hb₁off hm
  have join {a b p : ℝ²} (ha : a ∈ line[ℝ, a₁, a₂]) (hb : b ∈ line[ℝ, b₁, b₂])
      (haoff : a ∉ line[ℝ, b₁, b₂]) (hboff : b ∉ line[ℝ, a₁, a₂])
      (hp : p ∈ line[ℝ, a, b]) :
      (coords f g h p).2.2 = α a * (coords f g h p).1 + β b * (coords f g h p).2.1 :=
    join_equation (g_zero ha) (f_zero hb) (alpha_mul haoff) (beta_mul hboff) hp
  obtain ⟨t₁₂, ht₁₂⟩ := intersection_coords (alpha_ne ha₁ ha₂ ha₁off ha₂off ha₁₂)
    (join ha₁ hb₂ ha₁off hb₂off hp₁₂) (join ha₂ hb₁ ha₂off hb₁off hp₂₁)
  obtain ⟨t₁₃, ht₁₃⟩ := intersection_coords (alpha_ne ha₁ ha₃ ha₁off ha₃off ha₁₃)
    (join ha₁ hb₃ ha₁off hb₃off hp₁₃) (join ha₃ hb₁ ha₃off hb₁off hp₃₁)
  obtain ⟨t₂₃, ht₂₃⟩ := intersection_coords (alpha_ne ha₂ ha₃ ha₂off ha₃off ha₂₃)
    (join ha₂ hb₃ ha₂off hb₃off hp₂₃) (join ha₃ hb₂ ha₃off hb₂off hp₃₂)
  -- The three differences are linearly dependent since the first and third add to the second.
  have hd : detRows (coords f g h p₁₂) (coords f g h p₁₃) (coords f g h p₂₃) = 0 := by
    rw [ht₁₂, ht₁₃, ht₂₃]
    unfold detRows
    ring
  by_cases he : p₁₂ = p₁₃
  · simpa [he] using collinear_pair ℝ p₁₃ p₂₃
  · have hc := collinear_insert_of_mem_affineSpan_pair (mem_of_area_eq_zero he (area_zero hd))
    rwa [Set.insert_comm p₂₃ p₁₂, Set.pair_comm p₂₃ p₁₃] at hc

end OMA.R_Erdos101_erdos_101_R34

open EuclideanGeometry
open scoped Classical

open OMA.R_Erdos101_erdos_101_R34 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R34.H1 := by
  constructor
  · intro a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ ha₁₂ ha₁₃ ha₂₃ hb₁₂ _ _
    exact pappus a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ ha₁₂ ha₁₃ ha₂₃ hb₁₂
  · intro S L₁ L₂ hL₁ hL₂ _ hdis a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃
      ha₁S ha₁L ha₂S ha₂L ha₃S ha₃L hb₁S hb₁L hb₂S hb₂L hb₃S hb₃L
      ha₁₂ ha₁₃ ha₂₃ hb₁₂ _ _ hp₁₂ hp₂₁ hp₁₃ hp₃₁ hp₂₃ hp₃₂
    have no_common {p : ℝ²} (hpS : p ∈ S) (hp₁ : p ∈ L₁) (hp₂ : p ∈ L₂) : False :=
      Finset.disjoint_left.mp hdis (Finset.mem_filter.mpr ⟨hpS, hp₁⟩)
        (Finset.mem_filter.mpr ⟨hpS, hp₂⟩)
    have line_a := line_through hL₁ ha₁L ha₂L ha₁₂
    have line_b := line_through hL₂ hb₁L hb₂L hb₁₂
    refine pappus a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ ha₁₂ ha₁₃ ha₂₃ hb₁₂
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp₁₂ hp₂₁ hp₁₃ hp₃₁ hp₂₃ hp₃₂
    · simpa only [line_a] using ha₃L
    · simpa only [line_b] using hb₃L
    · rw [line_b]
      exact no_common ha₁S ha₁L
    · rw [line_b]
      exact no_common ha₂S ha₂L
    · rw [line_b]
      exact no_common ha₃S ha₃L
    · rw [line_a]
      exact fun hp => no_common hb₁S hp hb₁L
    · rw [line_a]
      exact fun hp => no_common hb₂S hp hb₂L
    · rw [line_a]
      exact fun hp => no_common hb₃S hp hb₃L
