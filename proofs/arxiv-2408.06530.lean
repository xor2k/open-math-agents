import OMAStatements.S_arxiv_2408_06530

open OMA.S_arxiv_2408_06530
open scoped BigOperators Pointwise

private theorem monomial_mem_pow {R : Type} [CommRing R] {h : ℕ}
    (g : Fin h → R) (a : Fin h → ℕ) :
    (∏ i, g i ^ a i) ∈ (Ideal.span (Set.range g)) ^ (∑ i, a i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ =>
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) (a i)

private theorem span_pow_eq_span_monomials {R : Type} [CommRing R] {h : ℕ}
    (g : Fin h → R) (n : ℕ) :
    (Ideal.span (Set.range g)) ^ n =
      Ideal.span {x | ∃ a : Fin h → ℕ, (∑ i, a i) = n ∧ (∏ i, g i ^ a i) = x} := by
  induction n with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top, eq_comm, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
      apply le_antisymm
      · rw [pow_succ, ih, Ideal.span_mul_span']
        apply Ideal.span_le.mpr
        rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
        apply Ideal.subset_span
        refine ⟨fun i => a i + (if i = j then 1 else 0), ?_, ?_⟩
        · rw [Finset.sum_add_distrib, ha]
          simp
        · simp only [pow_add, Finset.prod_mul_distrib]
          congr 1
          simp [apply_ite]
      · apply Ideal.span_le.mpr
        rintro _ ⟨a, ha, rfl⟩
        change (∏ i, g i ^ a i) ∈ (Ideal.span (Set.range g)) ^ (n + 1)
        rw [← ha]
        exact monomial_mem_pow g a

private theorem sum_div_ge {h q ℓ : ℕ} (hq : 0 < q) (a : Fin h → ℕ)
    (ha : (∑ i, a i) = ℓ * q + h * (q - 1) + 1) :
    ℓ + 1 ≤ ∑ i, a i / q := by
  have remBound : (∑ i, a i % q) ≤ h * (q - 1) := by
    calc
      (∑ i, a i % q) ≤ ∑ _i : Fin h, (q - 1) :=
        Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (Nat.mod_lt (a i) hq)
      _ = _ := by simp
  have divSum : (∑ i, a i) = (∑ i, a i / q) * q + (∑ i, a i % q) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Nat.div_add_mod' (a i) q).symm
  by_contra! hlt
  have bound : (∑ i, a i / q) * q ≤ ℓ * q :=
    Nat.mul_le_mul_right q (by omega)
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp _ h g e ℓ
  let I := Ideal.span (Set.range g)
  let q := p ^ e
  change I ^ (ℓ * q + h * (q - 1) + 1) ≤ frobeniusPower (I ^ (ℓ + 1)) q ∧
    frobeniusPower (I ^ (ℓ + 1)) q ≤ I ^ ((ℓ + 1) * q)
  constructor
  · have hq : 0 < q := pow_pos hp.pos _
    rw [show I ^ (ℓ * q + h * (q - 1) + 1) = _ from span_pow_eq_span_monomials g _]
    apply Ideal.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    let b : Fin h → ℕ := fun i => a i / q
    have hb : (∏ i, g i ^ b i) ∈ I ^ (ℓ + 1) :=
      Ideal.pow_le_pow_right (sum_div_ge hq a ha) (monomial_mem_pow g b)
    have hbq : (∏ i, g i ^ b i) ^ q ∈ frobeniusPower (I ^ (ℓ + 1)) q :=
      Ideal.subset_span ⟨_, hb, rfl⟩
    have hfactor :
        (∏ i, g i ^ a i) = (∏ i, g i ^ (a i % q)) * (∏ i, g i ^ b i) ^ q := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add, Nat.mod_add_div']
    rw [hfactor]
    exact (frobeniusPower (I ^ (ℓ + 1)) q).mul_mem_left _ hbq
  · apply Ideal.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [pow_mul]
    exact Ideal.pow_mem_pow hx q
