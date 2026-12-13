import OMAStatements.S_mo_383363

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383363.main) := by
  rintro ⟨k, hk, hnt, hsurj⟩
  letI : CommRing k := hk
  letI : Nontrivial k := hnt
  let g : PowerSeries (LaurentPolynomial k) :=
    PowerSeries.mk fun n => AddMonoidAlgebra.single (-(n : ℤ)) 1
  obtain ⟨f, hf⟩ := hsurj g
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (f.coeff.support.image Int.natAbs)
  have hmem : -(n : ℤ) ∉ f.coeff.support := by
    intro hm
    apply hn
    exact Finset.mem_image.mpr ⟨-(n : ℤ), hm, by simp⟩
  have hz := Finsupp.notMem_support_iff.mp hmem
  have he := congrArg (fun p : PowerSeries (LaurentPolynomial k) =>
    (PowerSeries.coeff n p).coeff (-(n : ℤ))) hf
  change (PowerSeries.coeff n (OMA.S_mo_383363.canonicalMap k f)).coeff (-(n : ℤ)) =
    (PowerSeries.coeff n g).coeff (-(n : ℤ)) at he
  simp only [OMA.S_mo_383363.canonicalMap, g, PowerSeries.coeff_mk,
    AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, hz, map_zero,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at he
  exact zero_ne_one he
