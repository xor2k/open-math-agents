import OMAStatements.S_arxiv_2406_19506

open OMA.S_arxiv_2406_19506
open PowerSeries

private lemma oma_expand_one_sub {R : Type*} [Ring R] (i : ℕ) (hi : i ≠ 0) :
    expandSeries i (1 - X : PowerSeries R) = 1 - X ^ i := by
  ext n
  by_cases h : i ∣ n
  · obtain ⟨k, rfl⟩ := h
    have hk : i * k < i ↔ k = 0 := by
      cases k <;> simp [Nat.mul_succ, Nat.pos_of_ne_zero hi]
    simp [expandSeries, coeff_X_pow, coeff_X, hi, mul_eq_zero, hk]
  · have hn : n ≠ 0 := by
      intro e
      exact h (e ▸ dvd_zero i)
    have hni : n ≠ i := by
      intro e
      exact h (e ▸ dvd_refl i)
    simp [expandSeries, coeff_X_pow, h, hn, hni]

private lemma oma_coeff_one_mul {R : Type*} [Ring R] (A B : UnitSeries R) :
    coeff 1 (A.val * B.val) = coeff 1 A.val + coeff 1 B.val := by
  rw [coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff, A.property, B.property,
    add_comm]

private lemma oma_geom {R : Type*} [Ring R] :
    (1 - X : PowerSeries R) * mk (fun _ => 1) = 1 := by
  rw [sub_mul, one_mul]
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_19506.main := by
  intro R _ P
  dsimp only
  have hexpand (i : ℕ) (hi : i ≠ 0) (a : R) :
      (P.pow (oneSubXPow i hi) a).val =
        expandSeries i (P.pow (oneSubXPow 1 one_ne_zero) a).val := by
    rw [← P.pow_expand (oneSubXPow 1 one_ne_zero) i hi a]
    congr 2
    apply Subtype.ext
    simpa [oneSubXPow] using (oma_expand_one_sub (R := R) i hi).symm
  have hprod :
      (oneSubXPow 1 one_ne_zero : UnitSeries R).val * oneAddX.val = (1 - X ^ 2) := by
    simp only [oneSubXPow, oneAddX, pow_one]
    rw [sub_mul, one_mul, mul_add, mul_one, pow_two]
    abel
  have hsub (r : R) :
      coeff 1 (P.pow (oneSubXPow 1 one_ne_zero) r).val = -r := by
    have hm := P.mul_pow (oneSubXPow 1 one_ne_zero) oneAddX r
    have he : (⟨(oneSubXPow 1 one_ne_zero : UnitSeries R).val *
        (oneAddX : UnitSeries R).val, by simp [oneSubXPow, oneAddX]⟩ : UnitSeries R) =
        oneSubXPow 2 (by decide) :=
      Subtype.ext hprod
    rw [he, hexpand 2 (by decide) r] at hm
    have hc := congrArg (coeff 1) hm
    rw [oma_coeff_one_mul, P.coeff_one_add_X] at hc
    have hz : coeff 1 (expandSeries 2 (P.pow (oneSubXPow 1 one_ne_zero) r).val) = 0 := by
      simp [expandSeries]
    rw [hz] at hc
    exact eq_neg_of_add_eq_zero_left hc.symm
  refine ⟨?_, ?_, ?_, hexpand⟩
  · have hm := P.pow_add (oneSubXPow 1 one_ne_zero) (-1) 1
    rw [neg_add_cancel, P.pow_zero, P.pow_one] at hm
    have hm' : (P.pow (oneSubXPow 1 one_ne_zero) (-1)).val * (1 - X) = 1 := by
      simpa [oneSubXPow] using hm.symm
    rw [← one_mul (mk (fun _ => (1 : R))), ← hm', mul_assoc, oma_geom, mul_one]
  · intro a
    rw [hsub, neg_neg]
  · intro a b
    rw [neg_add_rev, add_comm (-b), P.pow_add]
