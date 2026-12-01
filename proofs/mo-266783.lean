import OMAStatements.S_mo_266783

open MvPolynomial OMA.S_mo_266783

/-- Linear polynomials with roots at the two points give a cycle when their
leading coefficients have ratio equal to the square root of the coordinate ratio. -/
theorem OMA.solution : type_of% @OMA.S_mo_266783.main := by
  intro K _ _ _
  classical
  -- adapted from `OMA.solution` in proofs/mo-252155.lean
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  obtain ⟨ht0, ht1⟩ := ht
  have htSq0 : t ^ 2 ≠ 0 := pow_ne_zero _ ht0
  have htSq1 : t ^ 2 ≠ 1 := by
    intro h
    exact ht1 (CharTwo.sq_injective (h.trans (one_pow 2).symm))
  have hOneAdd : (1 : K) + t ^ 2 ≠ 0 :=
    fun h => htSq1 (CharTwo.add_eq_zero.mp h).symm
  let p : Fin 2 → K := fun _ => 1
  let q : Fin 2 → K := fun _ => t ^ 2
  let f : MvPolynomial (Fin 2) K := X 0 + C (t ^ 2)
  let g : MvPolynomial (Fin 2) K := C t * (X 0 + 1)
  have hf (z : Fin 2 → K) : eval z f = z 0 + t ^ 2 := by simp [f]
  have hg (z : Fin 2 → K) : eval z g = t * (z 0 + 1) := by simp [g]
  have hfp : eval p f ≠ 0 := by simpa only [hf, p] using hOneAdd
  have hgp : eval p g = 0 := by simp [hg, p, CharTwo.add_self_eq_zero]
  have hfq : eval q f = 0 := by simp [hf, q, CharTwo.add_self_eq_zero]
  have hgq : eval q g ≠ 0 := by
    rw [hg, show q 0 = t ^ 2 from rfl, add_comm]
    exact mul_ne_zero ht0 hOneAdd
  have hDiff (z : Fin 2 → K) :
      (eval z g - eval z f) ^ 2 = (z 0 ^ 2 + t ^ 2) * (1 + t ^ 2) := by
    have hFactor : t * (z 0 + 1) - (z 0 + t ^ 2) = (z 0 + t) * (1 + t) := by
      rw [CharTwo.sub_eq_add]
      ring
    rw [hg, hf, hFactor, mul_pow, CharTwo.add_sq, CharTwo.add_sq, one_pow]
  refine ⟨p, q, f, g, fun _ => ⟨one_ne_zero, htSq0⟩, ?_, ?_, ?_, ?_, hfq, hgp, hfp, hgq⟩
  · intro h
    exact htSq1 (congrFun h 0).symm
  · intro h
    exact hfp (h ▸ hgp)
  · intro z
    simpa only [hf, p, div_one] using hDiff z
  · intro z
    rw [sub_sq_comm, hDiff, hg, hg]
    change (z 0 ^ 2 + t ^ 2) * (1 + t ^ 2) =
      (t * (z 0 ^ 2 / t ^ 2 + 1)) * (t * (t ^ 2 + 1))
    rw [mul_mul_mul_comm, ← pow_two, ← mul_assoc, div_add_one htSq0,
      mul_div_cancel₀ _ htSq0, add_comm (t ^ 2) 1]
