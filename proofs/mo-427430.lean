import OMAStatements.S_mo_427430

/-!
# Uniform nilpotence index in a one-parameter family over an uncountable field

Source: https://mathoverflow.net/questions/427430
Credit: @Kay0k1

Mechanism behind boundedness of the indices N_b in a family: over an uncountable base field
the loci B_N = {b : Z_b^N = 0} are Zariski closed and cover the base, so one of them is
everything. Algebraic model: the fibrewise smash powers are replaced by powers in a
commutative k-algebra A (think of the ring where the classes of the fibres live), and the
family over the affine line is a polynomial z in A[t] specialised at t = b. Proved: if k is
an uncountable field and z(b) is nilpotent in A for every b in k, then z itself is nilpotent
in A[t]; hence one exponent N works for all b simultaneously. The proof is the countable
pigeonhole plus the fact that a polynomial with coefficients in a k-algebra vanishing at
infinitely many scalars is zero (checked through all k-linear functionals).
Scope and caveat (partial fit): this is a ring-theoretic model of the argument, not a
statement about Chow groups; tensor (smash) powers of cycles, rational equivalence and the
reduction from countable fields are not formalized. For countable k the pigeonhole fails,
which is exactly where the question is delicate.
-/

open OMA.S_mo_427430

theorem OMA.solution : type_of% @OMA.S_mo_427430.main := by
  intro k _ A _ _ z hk hz
  have lem : ∀ p : Polynomial A,
      Set.Infinite {b : k | p.eval (algebraMap k A b) = 0} → p = 0 := by
    intro p hp
    ext n
    rw [Polynomial.coeff_zero]
    apply (Module.forall_dual_apply_eq_zero_iff k (p.coeff n)).mp
    intro φ
    obtain ⟨q, hq⟩ : ∃ q : Polynomial k,
        q = ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (φ (p.coeff i)) :=
      ⟨_, rfl⟩
    have he : ∀ b : k, q.eval b = φ (p.eval (algebraMap k A b)) := by
      intro b
      have h1 := Polynomial.eval_eq_sum_range (p := p) (algebraMap k A b)
      rw [h1, hq, map_sum, Polynomial.eval_finset_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.eval_monomial, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def,
        map_smul, smul_eq_mul, mul_comm]
    have hroots : Set.Infinite {x : k | q.IsRoot x} := by
      apply hp.mono
      intro b hb
      have hb' : p.eval (algebraMap k A b) = 0 := hb
      show q.eval b = 0
      rw [he, hb', map_zero]
    have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q hroots
    have hc : q.coeff n = φ (p.coeff n) := by
      rw [hq, Polynomial.finset_sum_coeff]
      simp only [Polynomial.coeff_monomial]
      by_cases hn : n ∈ Finset.range (p.natDegree + 1)
      · rw [Finset.sum_eq_single n]
        · simp
        · intro j _ hj
          simp [hj]
        · intro h
          exact absurd hn h
      · have hz0 : p.coeff n = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          simp only [Finset.mem_range] at hn
          omega
        rw [hz0, map_zero]
        apply Finset.sum_eq_zero
        intro j hj
        have : j ≠ n := fun h => hn (h ▸ hj)
        simp [this]
    rw [← hc, hq0, Polynomial.coeff_zero]
  have key : ∃ N : ℕ, Set.Infinite {b : k | (z ^ N).eval (algebraMap k A b) = 0} := by
    by_contra hcon
    push_neg at hcon
    apply hk
    have hu : (Set.univ : Set k) = ⋃ N : ℕ, {b : k | (z ^ N).eval (algebraMap k A b) = 0} := by
      ext b
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff, Polynomial.eval_pow]
      exact hz b
    have hc : (Set.univ : Set k).Countable := by
      rw [hu]
      exact Set.countable_iUnion (fun N => (hcon N).countable)
    exact Set.countable_univ_iff.mp hc
  obtain ⟨N, hN⟩ := key
  have h0 : z ^ N = 0 := lem _ hN
  refine ⟨N, h0, ?_⟩
  intro b
  rw [← Polynomial.eval_pow, h0, Polynomial.eval_zero]
