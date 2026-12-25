import OMAStatements.S_mo_396279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396279.main := by
  intro K _
  let L : ℤ → (LaurentPolynomial K →ₗ[K] LaurentPolynomial K) := fun m ↦
    { toFun := fun f ↦
        AddMonoidAlgebra.ofCoeff (f.coeff.sum fun k a ↦ Finsupp.single (k + m) (-(k : K) * a))
      map_add' := fun f g ↦ by
        apply AddMonoidAlgebra.ext; ext n
        change ((f.coeff + g.coeff).sum fun k a ↦ Finsupp.single (k + m) (-(k : K) * a)) n = _
        rw [Finsupp.sum_add_index']
        · rfl
        · intro k; simp
        · intro k a b; simp [mul_add]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        apply AddMonoidAlgebra.ext; ext n
        change ((c • f.coeff).sum fun k a ↦ Finsupp.single (k + m) (-(k : K) * a)) n =
          (c • (f.coeff.sum fun k a ↦ Finsupp.single (k + m) (-(k : K) * a))) n
        rw [Finsupp.sum_smul_index' (by intro k; simp), Finsupp.smul_sum]
        rw [Finsupp.sum_apply, Finsupp.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        split_ifs <;> ring }
  have hcoeff : ∀ (m : ℤ) (f : LaurentPolynomial K) (n : ℤ),
      (L m f).coeff n = -(((n - m : ℤ) : K)) * f.coeff (n - m) := by
    intro m f n
    change (f.coeff.sum fun k a ↦ Finsupp.single (k + m) (-(k : K) * a)) n = _
    rw [Finsupp.sum_apply]
    have heq : ∀ k ∈ f.coeff.support,
        (Finsupp.single (k + m) (-(k : K) * f.coeff k) : ℤ →₀ K) n =
          if k = n - m then -(((n - m : ℤ) : K)) * f.coeff (n - m) else 0 := by
      intro k _
      simp only [Finsupp.single_apply]
      by_cases hk : k = n - m
      · subst hk; simp
      · have hne : k + m ≠ n := fun h ↦ hk (by omega)
        simp [hne, hk]
    change (∑ k ∈ f.coeff.support, (Finsupp.single (k + m) (-(k : K) * f.coeff k) : ℤ →₀ K) n) = _
    rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']
    by_cases hmem : n - m ∈ f.coeff.support
    · simp [hmem]
    · have h0 : f.coeff (n - m) = 0 := Finsupp.notMem_support_iff.mp hmem
      simp [hmem, h0]
  have hT : ∀ (m k : ℤ), L m (LaurentPolynomial.T k) = (-(k : K)) • LaurentPolynomial.T (k + m) := by
    intro m k
    apply AddMonoidAlgebra.ext; ext n
    change (L m (LaurentPolynomial.T k)).coeff n = ((-(k : K)) • LaurentPolynomial.T (k + m)).coeff n
    rw [hcoeff]
    have hTk : ∀ (j r : ℤ), (LaurentPolynomial.T j : LaurentPolynomial K).coeff r =
        if j = r then 1 else 0 := by
      intro j r
      change (Finsupp.single j (1 : K)) r = if j = r then 1 else 0
      simp [Finsupp.single_apply]
    change _ = -(k : K) * (LaurentPolynomial.T (k + m) : LaurentPolynomial K).coeff n
    rw [hTk k (n - m), hTk (k + m) n]
    by_cases hk : k = n - m
    · subst hk; simp
    · have hne : k + m ≠ n := fun h ↦ hk (by omega)
      simp [hk, hne]
  have hleib : ∀ (m : ℤ) (f g : LaurentPolynomial K), L m (f * g) = L m f * g + f * L m g := by
    intro m f g
    induction f using LaurentPolynomial.induction_on' with
    | add f1 f2 ih1 ih2 =>
      rw [add_mul, map_add, map_add, ih1, ih2, add_mul, add_mul]; abel
    | C_mul_T a c =>
      induction g using LaurentPolynomial.induction_on' with
      | add g1 g2 ih1 ih2 =>
        rw [mul_add, map_add, map_add, ih1, ih2, mul_add, mul_add]; abel
      | C_mul_T b d =>
        rw [← LaurentPolynomial.smul_eq_C_mul c, ← LaurentPolynomial.smul_eq_C_mul d]
        simp only [smul_mul_smul_comm, ← LaurentPolynomial.T_add, map_smul, hT, smul_smul]
        rw [show a + m + b = a + b + m by omega, show a + (b + m) = a + b + m by omega,
            ← add_smul]
        congr 1; push_cast; ring
  have hbr : ∀ (m n : ℤ) (f : LaurentPolynomial K),
      L m (L n f) - L n (L m f) = ((m - n : ℤ) : K) • L (m + n) f := by
    intro m n f
    apply AddMonoidAlgebra.ext; ext k
    change (L m (L n f)).coeff k - (L n (L m f)).coeff k =
      ((m - n : ℤ) : K) * (L (m + n) f).coeff k
    simp only [hcoeff]
    have h1 : k - m - n = k - (m + n) := by omega
    have h2 : k - n - m = k - (m + n) := by omega
    rw [h1, h2]
    push_cast; ring
  refine ⟨L, hcoeff, hT, hleib, hbr, ?_, ?_⟩
  · intro m hm f
    constructor
    · intro hf k hk
      rw [hcoeff, hf (k - m) (by omega), mul_zero]
    · intro hf k hk
      rw [hcoeff, hf (k - m) (by omega), mul_zero]
  · intro f
    refine ⟨?_, ?_, ?_⟩
    · have := hbr 1 (-1) f; norm_num at this; exact this
    · have := hbr 0 1 f; norm_num at this; exact this
    · have := hbr 0 (-1) f; norm_num at this; exact this
