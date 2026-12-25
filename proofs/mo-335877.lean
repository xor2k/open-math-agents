import OMAStatements.S_mo_335877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335877.main := by
  intro p hp R _ _ _
  have hpow : ∀ (e : ℕ) (x : R), ((frobenius R p) ^ e) x = x ^ (p ^ e) := by
    intro e
    induction e with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ']
      change frobenius R p (((frobenius R p) ^ k) x) = x ^ (p ^ (k + 1))
      rw [ih x, frobenius_def, ← pow_mul, ← pow_succ]
  have hdeg_pow : ∀ (e : ℕ) (g : Polynomial R), (g ^ (p ^ e)).natDegree = p ^ e * g.natDegree := by
    intro e g
    by_cases hg : g = 0
    · simp [hg, zero_pow (pow_ne_zero e hp.out.ne_zero)]
    · exact Polynomial.natDegree_pow' fun h0 ↦
        Polynomial.leadingCoeff_ne_zero.mpr hg (IsReduced.eq_zero _ ⟨p ^ e, h0⟩)
  have hderiv : ∀ (e : ℕ) (g : Polynomial R), 1 ≤ e → Polynomial.derivative (g ^ (p ^ e)) = 0 := by
    intro e g he
    rw [Polynomial.derivative_pow]
    have hd : p ∣ p ^ e := dvd_pow_self p (by omega)
    obtain ⟨q, hq⟩ := hd
    have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
    have hzero : ((p ^ e : ℕ) : R) = 0 := by rw [hq, Nat.cast_mul, hp0, zero_mul]
    rw [hzero, map_zero, zero_mul, zero_mul]
  refine ⟨hpow, fun e he ↦ ?_, fun e g ↦ ⟨hdeg_pow e g, hderiv e g⟩, fun e g h hg ↦ ?_⟩
  · ext x
    change ((frobenius R p) ^ e) x = frobenius R p (((frobenius R p) ^ (e - 1)) x)
    rw [hpow e x, hpow (e - 1) x, frobenius_def, ← pow_mul, ← pow_succ,
      Nat.sub_add_cancel he]
  · subst hg
    exact ⟨⟨h.natDegree, hdeg_pow e h⟩, hderiv e h⟩
