import OMAStatements.S_mo_128822

open scoped BigOperators

/-- Each free orbit contributes the group order times the weight of a representative. -/
theorem OMA.solution : type_of% @OMA.S_mo_128822.main := by
  classical
  intro G I _ _ A P _ _ w hA hfree hw i j
  let Ω := MulAction.orbitRel.Quotient G (P i j)
  let : Fintype Ω := Fintype.ofFinite _
  let orbitEquiv (q : Ω) : G ≃ MulAction.orbit G q.out :=
    Equiv.ofBijective
      (fun g => ⟨g • q.out, MulAction.mem_orbit q.out g⟩)
      ⟨fun _ _ h => hfree i j q.out (congrArg Subtype.val h),
        fun x => by
          obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp x.property
          exact ⟨g, Subtype.ext hg⟩⟩
  let e := (Equiv.sigmaCongrRight orbitEquiv).trans
    (MulAction.selfEquivSigmaOrbits G (P i j)).symm
  refine ⟨∑ q : Ω, w i j q.out, ?_⟩
  rw [hA i j]
  calc
    (∑ p : P i j, w i j p) = ∑ x : Σ _ : Ω, G, w i j (x.2 • x.1.out) := by
      symm
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    _ = (Fintype.card G : ℤ) * ∑ q : Ω, w i j q.out := by
      simp [Fintype.sum_sigma, hw, Finset.mul_sum]
