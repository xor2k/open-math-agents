import OMAStatements.S_mo_272593

open OMA.S_mo_272593 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_272593.main := by
  refine ⟨?_, fun R _ x => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b c d
    simp only [entries]
    rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨a, b, c, d, rfl⟩
  · intro a b c
    unfold rel
    exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  · intro u
    constructor
    · intro h a b c
      have := h (Ideal.subset_span ⟨a, b, c, rfl⟩)
      simp [rel, RingHom.mem_ker] at this
      linear_combination this
    · intro h
      rw [relations, Ideal.span_le]
      rintro p ⟨a, b, c, rfl⟩
      simp [rel, RingHom.mem_ker]
      linear_combination h a b c
  · constructor
    · intro h a b c d
      have := h c d a b
      try simp only at this ⊢
      linear_combination this
    · intro h a b c d
      have := h c d a b
      try simp only at this ⊢
      linear_combination this
  · intro i u hu
    constructor
    · rintro ⟨hc, hi⟩
      refine ⟨fun c => x i c, fun a c => ?_, fun v hv => funext fun c => ?_⟩
      · have := hi a i c
        rw [hu] at this
        linear_combination this
      · have := hv i c
        rw [hu] at this
        linear_combination -this
    · rintro ⟨v, hv, -⟩
      refine ⟨fun a b c d => ?_, fun a b c => ?_⟩ <;> simp only [hv] <;> ring
  · intro i j hc hu
    obtain ⟨y, hy⟩ := hu.exists_left_inv
    refine ⟨fun a => y * x a j, ⟨hy, fun a b c => ?_⟩, fun u ⟨hui, hinc⟩ => funext fun a => ?_⟩
    · linear_combination y * hc a b c j
    · linear_combination (-u a) * hy - y * hinc a i j + y * x a j * hui
  · intro i j k u hk hinc hu
    have := hinc i k j
    rw [hk, mul_one] at this
    rw [this] at hu
    exact isUnit_of_mul_isUnit_right hu
  · intro u a b c
    simp
  · intro s q t v h
    simp [jac, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    linear_combination (s^2*q^2+s*q+1) * h
  · intro i j u w hu hw hinc hinc' k l
    have h1 := hinc k i l
    have h2 := hinc' l j i
    try simp only at h2
    rw [hu] at h1
    rw [hw] at h2
    linear_combination h1 + u k * h2
