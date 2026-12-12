import OMAStatements.S_mo_242701
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions

namespace OMA.Helper242701
open Polynomial

theorem key {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : R) (ha : ∀ n : ℕ, (n : R) < a) :
    ∀ n : ℕ, ∀ P : Polynomial ℤ, P.natDegree = n → P ≠ 0 →
      1 ≤ |Polynomial.eval₂ (Int.castRingHom R) a P| := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hP
  have hdecomp := divX_mul_X_add P
  set c := P.coeff 0 with hc
  by_cases hq : P.divX = 0
  · rw [divX_eq_zero_iff] at hq
    have hc0 : c ≠ 0 := by
      intro h; apply hP; rw [hq, ← hc, h, C_0]
    rw [hq, eval₂_C]
    have : (1:ℤ) ≤ |c| := Int.one_le_abs hc0
    simp only [eq_intCast]
    rw [← Int.cast_abs]
    exact_mod_cast this
  · have hdeg : P.divX.natDegree < n := by
      rw [natDegree_divX_eq_natDegree_tsub_one, hn]
      have : n ≠ 0 := by
        intro h0; apply hq; rw [divX_eq_zero_iff]
        exact eq_C_of_natDegree_eq_zero (hn.trans h0)
      omega
    have h1 := ih _ hdeg P.divX rfl hq
    rw [← hdecomp, eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
    set q := eval₂ (Int.castRingHom R) a P.divX
    have hca := ha (c.natAbs + 1)
    have hcast : ((c.natAbs + 1 : ℕ) : R) = |((c : ℤ) : R)| + 1 := by
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hcast] at hca
    simp only [eq_intCast]
    have hapos : 0 < a := lt_of_le_of_lt (by positivity) hca
    have h2 := abs_add_le (q * a + (c:R)) (-(c:R))
    rw [abs_neg, add_neg_cancel_right, abs_mul, abs_of_pos hapos] at h2
    nlinarith

end OMA.Helper242701

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_242701.main := by
  have part1 : ∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
      (a : R), (∀ n : ℕ, (n : R) < a) → ∀ P : Polynomial ℤ,
        Polynomial.eval₂ (Int.castRingHom R) a P = 0 → P = 0 := by
    intro R _ _ _ a ha P hP
    by_contra hne
    have := OMA.Helper242701.key a ha _ P rfl hne
    rw [hP, abs_zero] at this
    exact absurd this (by norm_num)
  refine ⟨part1, ?_⟩
  intro R _ _ _ hdisc a ha d hd
  let S := (Polynomial.eval₂RingHom (Int.castRingHom R) (a^d)).range
  have ha1 : (1:R) < a := by simpa using ha 1
  refine ⟨{x | 0 ≤ x ∧ x ∈ S}, fun x hx => hx.1, ⟨le_refl _, S.zero_mem⟩,
    ⟨zero_le_one, S.one_mem⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx0, hx⟩ y ⟨hy0, hy⟩
    exact ⟨⟨add_nonneg hx0 hy0, S.add_mem hx hy⟩, ⟨mul_nonneg hx0 hy0, S.mul_mem hx hy⟩⟩
  · rintro x ⟨hx0, hx⟩ y ⟨hy0, hy⟩ hxy
    exact ⟨y - x, ⟨sub_nonneg.2 hxy, S.sub_mem hy hx⟩, by ring⟩
  · rintro x ⟨hx0, hx⟩
    rcases hx0.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨x - 1, ⟨sub_nonneg.2 (hdisc x h), S.sub_mem hx S.one_mem⟩, by ring⟩
  · intro n
    exact ⟨Nat.cast_nonneg n, natCast_mem S n⟩
  · rintro ⟨_, P, hP⟩
    have hP' : eval₂ (Int.castRingHom R) (a ^ d) P = a := hP
    have h0 := part1 a ha (expand ℤ d P - X) (by
      rw [eval₂_sub, eval₂_X]
      have : eval₂ (Int.castRingHom R) a (expand ℤ d P) = eval₂ (Int.castRingHom R) (a ^ d) P := by
        have := expand_aeval (A := R) d P a
        simpa [aeval_def] using this
      rw [this, hP', sub_self])
    have := congrArg (fun Q => Polynomial.coeff Q 1) h0
    simp only [coeff_sub, coeff_expand (by omega : 0 < d), coeff_X_one, coeff_zero] at this
    have hnd : ¬ d ∣ 1 := by
      intro h; have := Nat.le_of_dvd one_pos h; omega
    simp [hnd] at this
  · refine ⟨a ^ d, ⟨by positivity, ⟨X, by simp⟩⟩, ?_⟩
    calc a = a ^ 1 := (pow_one a).symm
      _ < a ^ d := pow_lt_pow_right₀ ha1 (by omega)
