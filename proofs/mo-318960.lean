import OMAStatements.S_mo_318960

open OMA.S_mo_318960 in
theorem OMA.solution : type_of% @OMA.S_mo_318960.main := by
  intro k _ l h2 hl0 hl1 c a b x y hy hx0 hx1 hxl
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hxl' : x - l ≠ 0 := sub_ne_zero.mpr hxl
  have e0 : translatedX l 0 x y = l / x := by
    simp only [translatedX, legendre, WeierstrassCurve.Affine.addX]
    field_simp
    linear_combination x * hy
  have e1 : translatedX l 1 x y = (x - l) / (x - 1) := by
    simp only [translatedX, legendre, WeierstrassCurve.Affine.addX]
    field_simp
    linear_combination hy
  have el : translatedX l l x y = l * (x - 1) / (x - l) := by
    simp only [translatedX, legendre, WeierstrassCurve.Affine.addX]
    field_simp
    linear_combination hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sectionValue]; field_simp
  · simp only [weighted, sectionValue, e0]; field_simp; ring
  · simp only [weighted, sectionValue, e1]; field_simp; ring
  · simp only [weighted, sectionValue, el]; field_simp; ring
