import OMAStatements.S_mo_322498

open Polynomial

namespace OMA.Mo322498Proof

open OMA.S_mo_322498

private def a₀ (i : Fin 2) : ℂ := if i.val = 0 then 1 else 0
private def b₀ (i : Fin 4) : ℂ := if i.val = 0 then 1 else 0
private def c₀ (i : Fin 6) : ℂ := if i.val = 5 then 1 else 0

private lemma eqn_explicit (x y u v : ℂ) :
    eqn a₀ b₀ c₀ x y u v = x * v ^ 2 + x ^ 3 * u * v + y ^ 5 * u ^ 2 := by
  norm_num [eqn, form, a₀, b₀, c₀, Fin.sum_univ_succ]

private lemma chart_irred : Irreducible (chart a₀ b₀ c₀) := by
  have hc : chart a₀ b₀ c₀ = X ^ 5 + C ((X : ℂ[X]) ^ 2 + X) := by
    norm_num [chart, a₀, b₀, c₀, Fin.sum_univ_succ, C_add]
    ring
  rw [hc]
  let q : ℂ[X][X] := X ^ 5 + C ((X : ℂ[X]) ^ 2 + X)
  let P : Ideal ℂ[X] := Ideal.span {X}
  have hm : q.Monic := monic_X_pow_add_C _ (by decide)
  have hd : q.degree = 5 := by
    rw [degree_eq_natDegree hm.ne_zero]
    change (↑((X ^ 5 + C ((X : ℂ[X]) ^ 2 + X)).natDegree) : WithBot ℕ) = 5
    rw [natDegree_X_pow_add_C]
    rfl
  change Irreducible q
  refine irreducible_of_eisenstein_criterion (P := P) ?_ ?_ ?_ ?_ ?_ hm.isPrimitive
  · exact (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  · rw [hm, show P = Ideal.span {(X : ℂ[X])} from rfl, Ideal.mem_span_singleton, X_dvd_iff]
    simp
  · intro n hn
    rw [hd] at hn
    have hn' : n < 5 := by exact_mod_cast hn
    rw [show P = Ideal.span {(X : ℂ[X])} from rfl, Ideal.mem_span_singleton, X_dvd_iff]
    simp only [q, coeff_add, coeff_X_pow, coeff_C, if_neg (show n ≠ 5 by omega), zero_add]
    split <;> simp [coeff_X_pow]
  · rw [hd]
    decide
  · rw [show P = Ideal.span {(X : ℂ[X])} from rfl, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    simp only [q, coeff_add, coeff_X_pow, Nat.reduceEqDiff, ite_false, coeff_C_zero, zero_add]
    rintro ⟨p, hp⟩
    have h := congrArg (fun r : ℂ[X] => r.coeff 1) hp
    rw [mul_comm] at h
    norm_num [coeff_add, coeff_X_pow, coeff_mul_X_pow', coeff_X_one] at h

private lemma smooth (x y u v : ℂ) (hxy : x ≠ 0 ∨ y ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0)
    (he : x * v ^ 2 + x ^ 3 * u * v + y ^ 5 * u ^ 2 = 0) :
    deriv (fun t => t * v ^ 2 + t ^ 3 * u * v + y ^ 5 * u ^ 2) x ≠ 0 ∨
    deriv (fun t => x * v ^ 2 + x ^ 3 * u * v + t ^ 5 * u ^ 2) y ≠ 0 ∨
    deriv (fun t => x * v ^ 2 + x ^ 3 * t * v + y ^ 5 * t ^ 2) u ≠ 0 ∨
    deriv (fun t => x * t ^ 2 + x ^ 3 * u * t + y ^ 5 * u ^ 2) v ≠ 0 := by
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ 0 := hxy.resolve_left (by simp)
    have hu : u = 0 := by
      simpa [hy] using he
    subst u
    have hv : v ≠ 0 := huv.resolve_left (by simp)
    left
    simpa using (show deriv (fun t : ℂ => t * v ^ 2) 0 ≠ 0 by
      rw [((hasDerivAt_id' (0 : ℂ)).mul_const (v ^ 2)).deriv, one_mul]
      exact pow_ne_zero _ hv)
  · have hu : u ≠ 0 := by
      intro hu
      subst u
      simp [hx, huv.resolve_left (by simp)] at he
    by_cases hy : y = 0
    · right
      right
      right
      have hd := (((hasDerivAt_id' v).pow 2).const_mul x).add
        (hasDerivAt_const_mul (x := v) (x ^ 3 * u))
      have hd' : deriv (fun t => x * t ^ 2 + x ^ 3 * u * t + y ^ 5 * u ^ 2) v = _ :=
        (hd.add_const (y ^ 5 * u ^ 2)).deriv
      rw [hd']
      intro hz
      have hz' : x * (2 * v) + x ^ 3 * u = 0 := by norm_num at hz ⊢; exact hz
      have hn : x ^ 3 * u ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) hu
      apply hn
      by_cases hv : v = 0
      · simpa [hv] using hz'
      · have ht : (x * v + x ^ 3 * u) * v = 0 := by
          simp [hy] at he
          linear_combination he
        have hr := (mul_eq_zero.mp ht).resolve_right hv
        linear_combination 2 * hr - hz'
    · right
      left
      have hd := (((hasDerivAt_id' y).pow 5).mul_const (u ^ 2)).const_add
        (x * v ^ 2 + x ^ 3 * u * v)
      have hd' : deriv (fun t => x * v ^ 2 + x ^ 3 * u * v + t ^ 5 * u ^ 2) y = _ :=
        hd.deriv
      rw [hd']
      norm_num [hy, hu]

end OMA.Mo322498Proof

open OMA.S_mo_322498 OMA.Mo322498Proof in
theorem OMA.solution : type_of% @OMA.S_mo_322498.main := by
  refine ⟨a₀, b₀, c₀, chart_irred, ?_, ?_, ?_, ?_⟩
  · intro x y u v hxy huv he
    simp only [eqn_explicit] at he ⊢
    exact smooth x y u v hxy huv he
  · intros
    simp [eqn_explicit]
  · intros
    simp [eqn_explicit]
  · intros
    simp [eqn_explicit]
