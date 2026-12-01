import OMAStatements.S_mo_272593

open MvPolynomial OMA.S_mo_272593

private lemma eq_mul_pivot {R : Type} [CommRing R] {x : Mat R} {u : I → R} {i : I}
    (hi : u i = 1) (hu : inc x u) (a c : I) : x a c = u a * x i c := by
  calc
    x a c = x i c * u a := by simpa only [hi, mul_one] using hu a i c
    _ = u a * x i c := mul_comm _ _

private lemma jac_det {R : Type} [CommRing R] (s q t : R) (v : I → R) (hs : s * q = 1) :
    (jac s q t v).det = -1 := by
  have htri : (jac s q t v).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp at hij
  rw [Matrix.det_of_isLowerTriangular _ htri]
  calc
    _ = -(s * q) ^ 3 := by
      simp [Fin.prod_univ_succ, jac]
      ring
    _ = -1 := by simp [hs]

theorem OMA.solution : type_of% @OMA.S_mo_272593.main := by
  refine ⟨?_, ?_⟩
  · intro a b c d
    apply sub_eq_zero.mp
    change Ideal.Quotient.mk minors (X (a, c)) * Ideal.Quotient.mk minors (X (b, d)) -
      Ideal.Quotient.mk minors (X (a, d)) * Ideal.Quotient.mk minors (X (b, c)) = 0
    rw [← map_mul, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨a, b, c, d, rfl⟩
  intro R _ x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, jac_det, ?_⟩
  · intro a b c
    exact (isHomogeneous_C_mul_X (x a c) b).sub (isHomogeneous_C_mul_X (x b c) a)
  · intro u
    rw [relations, Ideal.span_le]
    constructor
    · intro h a b c
      have hrel : eval u (rel x a b c) = 0 := h ⟨a, b, c, rfl⟩
      simpa only [rel, map_sub, map_mul, eval_C, eval_X, sub_eq_zero] using hrel
    · rintro h _ ⟨a, b, c, rfl⟩
      change eval u (rel x a b c) = 0
      simpa only [rel, map_sub, map_mul, eval_C, eval_X, sub_eq_zero] using h a b c
  · constructor <;> intro h a b c d <;> exact (h c d a b).trans (mul_comm _ _)
  · intro i u hi
    constructor
    · rintro ⟨_, hu⟩
      refine ⟨x i, eq_mul_pivot hi hu, ?_⟩
      intro v hv
      funext c
      simpa only [hi, one_mul] using (hv i c).symm
    · rintro ⟨v, hv, _⟩
      constructor
      · intro a b c d
        simp only [hv]
        ac_rfl
      · intro a b c
        simp only [hv]
        ac_rfl
  · intro i j hx hunit
    obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hunit
    refine ⟨fun a => q * x a j, ⟨(mul_comm _ _).trans hq, ?_⟩, ?_⟩
    · intro a b c
      calc
        x a c * (q * x b j) = q * (x a c * x b j) := by ac_rfl
        _ = q * (x a j * x b c) := congrArg (q * ·) (hx a b c j)
        _ = x b c * (q * x a j) := by ac_rfl
    · intro u hu
      funext a
      calc
        u a = u a * (x i j * q) := by rw [hq, mul_one]
        _ = x a j * q := by rw [← mul_assoc, ← eq_mul_pivot hu.1 hu.2 a j]
        _ = q * x a j := mul_comm _ _
  · intro i j k u hk hu hx
    rw [eq_mul_pivot hk hu i j] at hx
    exact isUnit_of_mul_isUnit_left hx
  · intro u a b c
    simp
  · intro i j u w hi hj hu hw k l
    rw [eq_mul_pivot hi hu k l, eq_mul_pivot hj hw l i]
    ac_rfl
