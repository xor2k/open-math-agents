import OMAStatements.S_mo_240144

open OMA.S_mo_240144 Polynomial

/-- A lift of the polynomial generator has a square that is a cycle, but its square
cannot map to a constant after the target boundaries are killed. -/
private theorem noDiskLift {B : Type} [CommRing B] [Algebra K B] (d : B → B)
    (π : B →ₐ[K] K[X]) (hkill : ∀ t, π (d t) = 0)
    (x : B) (hx : π x = X) : ¬ DiskLift B d := by
  rintro ⟨A, _, _, δ, φ, hsurj, _, hcomm, hcycles⟩
  obtain ⟨a, ha⟩ := hsurj x
  have hX : π (φ a) = X := (congrArg π ha).trans hx
  have hcycle : δ (a ^ 2) = 0 := by
    rw [pow_two, δ.leibniz]
    exact ZModModule.add_self _
  obtain ⟨c, b, hab⟩ := hcycles (a ^ 2) hcycle
  have hconstant := congrArg (π.comp φ) hab
  change π (φ (a ^ 2)) = π (φ (algebraMap K A c + δ b)) at hconstant
  simp only [map_pow, hX, map_add, AlgHom.commutes, hcomm, hkill, add_zero] at hconstant
  simpa [Polynomial.algebraMap_eq] using congrArg (fun p : K[X] => p.coeff 2) hconstant

theorem OMA.solution : type_of% @OMA.S_mo_240144.main := by
  constructor
  · refine noDiskLift strictDifferential (TrivSqZeroExt.fstHom K K[X] K[X]) ?_
      (TrivSqZeroExt.inl X) ?_
    · intro t
      rfl
    · rfl
  · let π : GradedDisk →ₐ[K] K[X] := MvPolynomial.aeval (fun t : Bool => if t then 0 else X)
    refine noDiskLift gradedDifferential π ?_ (MvPolynomial.X false) ?_
    · intro t
      simp [gradedDifferential, π]
    · simp [π]
