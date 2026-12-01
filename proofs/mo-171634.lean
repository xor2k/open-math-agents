import OMAStatements.S_mo_171634

open scoped BigOperators
open Matrix OMA.S_mo_171634

-- adapted from `chconj` in proofs/mo-126409.lean
private lemma star_stdAddChar {n : ℕ} [NeZero n] (x : ZMod n) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  apply AddChar.starComp_apply
  rw [ringChar.eq (ZMod n) n]
  exact Nat.pos_of_ne_zero (NeZero.ne n)

-- adapted from `orth` in proofs/mo-126409.lean
private lemma sum_stdAddChar_mul {n : ℕ} [NeZero n] (x : ZMod n) :
    ∑ j : ZMod n, ZMod.stdAddChar (j * x) = if x = 0 then (n : ℂ) else 0 := by
  simpa using AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar n)

/-- Each column has a single nonzero entry, so only matching shift positions contribute. -/
private lemma weyl_adjoint_mul_apply {n : ℕ} [NeZero n] (a b c d i j : ZMod n) :
    ((weyl a b)ᴴ * weyl c d) i j =
      if i + a = j + c then ZMod.stdAddChar (d * j - b * i) else 0 := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (i + a)]
  · by_cases h : i + a = j + c
    · simp [Matrix.conjTranspose_apply, weyl, h, star_stdAddChar, sub_eq_add_neg,
        AddChar.map_add_eq_mul, mul_comm]
    · simp [Matrix.conjTranspose_apply, weyl, h]
  · intro k _ hk
    simp [Matrix.conjTranspose_apply, weyl, hk]
  · simp

private lemma weyl_mem_unitary {n : ℕ} [NeZero n] (a b : ZMod n) :
    weyl a b ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  rw [weyl_adjoint_mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp [AddChar.map_zero_eq_one]
  · simp [hij]

private lemma weyl_trace_pairing {n : ℕ} [NeZero n] (p q : ZMod n × ZMod n) :
    ((weyl p.1 p.2)ᴴ * weyl q.1 q.2).trace = if p = q then (n : ℂ) else 0 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [Matrix.trace, Matrix.diag_apply, weyl_adjoint_mul_apply, add_right_inj,
    Prod.mk.injEq]
  by_cases h : a = c
  · simp only [h, if_true, true_and, ← sub_mul, mul_comm (d - b)]
    rw [sum_stdAddChar_mul]
    simp only [sub_eq_zero, eq_comm (a := d) (b := b)]
  · simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_171634.main := by
  intro n _ U hU
  constructor
  · intro p
    exact mul_mem hU (weyl_mem_unitary p.1 p.2)
  · intro p q
    have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU',
      Matrix.one_mul]
    exact weyl_trace_pairing p q
