import OMAStatements.S_arxiv_2409_00805

open OMA.S_arxiv_2409_00805

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00805.main := by
  intro r _
  let swap (z : SpinCenter r) : SpinCenter r := by
    have hz : z.val.1 ^ 2 = 1 ∧ z.val.2 ^ 2 = z.val.1 ^ r := z.property
    refine ⟨(z.val.1, z.val.2 * z.val.1⁻¹), ?_⟩
    change z.val.1 ^ 2 = 1 ∧ (z.val.2 * z.val.1⁻¹) ^ 2 = z.val.1 ^ r
    exact ⟨hz.1, by rw [mul_pow, inv_pow, hz.1, inv_one, mul_one, hz.2]⟩
  have swap_involutive : Function.Involutive swap := by
    intro z
    have hz : z.val.1 ^ 2 = 1 := z.property.1
    apply Subtype.ext
    change (z.val.1, (z.val.2 * z.val.1⁻¹) * z.val.1⁻¹) = (z.val.1, z.val.2)
    rw [mul_assoc, ← sq, inv_pow, hz, inv_one, mul_one]
  let θ : SpinCenter r ≃* SpinCenter r :=
    { toFun := swap
      invFun := swap
      left_inv := swap_involutive
      right_inv := swap_involutive
      map_mul' := by
        intro x y
        apply Subtype.ext
        change (x.val.1 * y.val.1, (x.val.2 * y.val.2) * (x.val.1 * y.val.1)⁻¹) =
          (x.val.1 * y.val.1, (x.val.2 * x.val.1⁻¹) * (y.val.2 * y.val.1⁻¹))
        rw [mul_inv_rev]
        congr 1
        ac_rfl }
  refine ⟨θ, fun z => rfl, ?_, ?_⟩
  · intro z hz
    apply Subtype.ext
    change (z.val.1, z.val.2 * z.val.1⁻¹) = (z.val.1, z.val.2)
    rw [hz, inv_one, mul_one]
  · let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    have hi : i ^ 2 = -1 := by
      apply Units.ext
      exact Complex.I_sq
    let z : SpinCenter r := ⟨(-1, i ^ r), by
      change (-1 : ℂˣ) ^ 2 = 1 ∧ (i ^ r) ^ 2 = (-1 : ℂˣ) ^ r
      exact ⟨by simp, by rw [pow_right_comm, hi]⟩⟩
    refine ⟨z, rfl, ?_⟩
    intro h
    have ht : i ^ r * (-1 : ℂˣ)⁻¹ = i ^ r :=
      congrArg (fun w : SpinCenter r => w.val.2) h
    have hs : (-1 : ℂˣ) = 1 := by
      apply inv_injective
      rw [inv_one]
      exact mul_left_cancel (ht.trans (mul_one _).symm)
    have hs_complex : (-1 : ℂ) = 1 := congrArg (fun u : ℂˣ => (u : ℂ)) hs
    exact one_ne_zero (CharZero.neg_eq_self_iff.mp hs_complex)
