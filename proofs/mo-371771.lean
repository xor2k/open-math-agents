import OMAStatements.S_mo_371771

theorem OMA.solution : type_of% @OMA.S_mo_371771.main := by
  intro k _ _ X Y E F G L M N _ hΔ Δ a b c d e f u v w z A B flat
  -- The Gauss equation comes from the tangential block of ambient flatness.
  have h01 := flat 0 1
  have h11 := flat 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at h01 h11
  change X e - Y c + (a * e + c * f + (-u) * N) -
    (c * c + e * d + (-w) * M) = 0 at h01
  change X f - Y d + (b * e + d * f + (-v) * N) -
    (d * c + f * d + (-z) * M) = 0 at h11
  -- Contracting an inverse-metric column with the first metric row cancels the inverse.
  have hdet : Δ ≠ 0 := hΔ
  have contract (P Q : k) :
      E * ((G * P - F * Q) / Δ) + F * ((E * Q - F * P) / Δ) = P := by
    field_simp [hdet]
    dsimp only [Δ]
    ring
  have hL : E * u + F * v = L := contract L M
  have hM : E * w + F * z = M := contract M N
  apply congrArg (fun t : k => t / Δ)
  linear_combination E * h01 + F * h11 + N * hL - M * hM
