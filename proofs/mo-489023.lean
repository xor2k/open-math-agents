import OMAStatements.S_mo_489023

open Polynomial

private lemma rootMultiplicity_reflect (p : ℂ[X]) (a : ℂ) :
    (p.comp (-X)).rootMultiplicity a = p.rootMultiplicity (-a) := by
  simpa using rootMultiplicity_comp_C_mul_X_add_C p (-1) 0 a isUnit_one.neg

private lemma reflect_ne_zero {p : ℂ[X]} (hp : p ≠ 0) : p.comp (-X) ≠ 0 := by
  intro h
  apply hp
  simpa only [comp_neg_X_comp_neg_X, zero_comp] using
    congrArg (fun r : ℂ[X] => r.comp (-X)) h

-- adapted from `rm_neg` in proofs/SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_ge.lean
private lemma rootMultiplicity_negate (a : ℂ) (p : ℂ[X]) :
    (-p).rootMultiplicity a = p.rootMultiplicity a := by
  by_cases hp : p = 0
  · simp [hp]
  · have h : C (-1 : ℂ) * p ≠ 0 := mul_ne_zero (by simp) hp
    have hm := rootMultiplicity_mul (x := a) h
    rw [rootMultiplicity_C, zero_add] at hm
    simpa using hm

private lemma exists_constant_mul_of_multiplicities {A B : ℂ[X]} (hB : B ≠ 0)
    (h : ∀ a : ℂ, A.rootMultiplicity a = B.rootMultiplicity a) :
    ∃ c : ℂ, A = C c * B := by
  classical
  have hRoots : A.roots = B.roots :=
    Multiset.ext.mpr fun a => by simpa only [count_roots] using h a
  refine ⟨A.leadingCoeff / B.leadingCoeff, ?_⟩
  calc
    A = C A.leadingCoeff * (A.roots.map (X - C ·)).prod :=
      (IsAlgClosed.splits A).eq_prod_roots
    _ = C (A.leadingCoeff / B.leadingCoeff) *
        (C B.leadingCoeff * (B.roots.map (X - C ·)).prod) := by
      rw [hRoots, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hB)]
    _ = C (A.leadingCoeff / B.leadingCoeff) * B :=
      congrArg (C (A.leadingCoeff / B.leadingCoeff) * ·) (IsAlgClosed.splits B).eq_prod_roots.symm

theorem OMA.solution : type_of% @OMA.S_mo_489023.main := by
  intro p q hp hq
  have hLeft : p.comp (-X) * q ≠ 0 := mul_ne_zero (reflect_ne_zero hp) hq
  have hRight : p * q.comp (-X) ≠ 0 := mul_ne_zero hp (reflect_ne_zero hq)
  have compare (a : ℂ) :
      (p.comp (-X) * q).rootMultiplicity a = (p * q.comp (-X)).rootMultiplicity a ↔
        (p.rootMultiplicity a : ℤ) - q.rootMultiplicity a =
          (p.rootMultiplicity (-a) : ℤ) - q.rootMultiplicity (-a) := by
    rw [rootMultiplicity_mul hLeft, rootMultiplicity_mul hRight,
      rootMultiplicity_reflect, rootMultiplicity_reflect]
    omega
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_constant_mul_of_multiplicities hRight
      (fun a => (compare a).mpr (h a))
    have hc' : p * q.comp (-X) = C c * (p.comp (-X) * q) := by
      simpa only [mul_comp, comp_neg_X_comp_neg_X, C_comp] using
        congrArg (fun r : ℂ[X] => r.comp (-X)) hc
    rw [hc, ← mul_assoc, ← C_mul] at hc'
    have hcc : c * c = 1 := by
      apply C_injective
      exact mul_right_cancel₀ hRight (by simpa only [C_1, one_mul] using hc'.symm)
    rcases mul_self_eq_one_iff.mp hcc with rfl | rfl
    · exact Or.inl (by simpa using hc)
    · exact Or.inr (by simpa using hc)
  · intro h a
    apply (compare a).mp
    rcases h with h | h
    · rw [h]
    · rw [h, rootMultiplicity_negate]
