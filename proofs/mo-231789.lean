import OMAStatements.S_mo_231789

open OMA.S_mo_231789 (along)

private theorem eval_zero_along {k : Type*} [Field k] {n : ℕ}
    (p v : Fin (n + 1) → k) (f : MvPolynomial (Fin (n + 1)) k) :
    (along p v f).eval 0 = MvPolynomial.eval p f := by
  have h : (Polynomial.evalRingHom 0).comp (along p v) = MvPolynomial.eval p := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [along]
    · intro i
      simp [along]
  exact RingHom.congr_fun h f

/- Libli's comment on MathOverflow 231789 reduces the claim to density of the chosen lines.
Any polynomial vanishing on their union is divisible by `q`. Its quotient still vanishes
on each line by cancellation, so well-foundedness of strict divisibility gives the density. -/
theorem OMA.solution : type_of% @OMA.S_mo_231789.main := by
  intro k _ _ n q equations generalPoints _ hq _ _ hdiv hlines f hf
  choose v hvq hveq using hlines
  suffices h : ∀ g : MvPolynomial (Fin (n + 1)) k,
      (∀ p (hp : p ∈ generalPoints), along p (v p hp) g = 0) → g = 0 from
    h f (fun p hp => hveq p hp f hf)
  intro g
  induction g using (wellFounded_dvdNotUnit (α := MvPolynomial (Fin (n + 1)) k)).induction with
  | h g ih =>
    intro hg
    by_cases hg0 : g = 0
    · exact hg0
    have hvanish : ∀ p ∈ generalPoints, MvPolynomial.eval p g = 0 := by
      intro p hp
      rw [← eval_zero_along p (v p hp), hg p hp, Polynomial.eval_zero]
    obtain ⟨r, hr⟩ := hdiv g hvanish
    have hr_ne : r ≠ 0 := by
      intro hr0
      exact hg0 (by rw [hr, hr0, mul_zero])
    have hrg : DvdNotUnit r g := ⟨hr_ne, q, hq.not_isUnit, hr.trans (mul_comm q r)⟩
    have hrv : ∀ p (hp : p ∈ generalPoints), along p (v p hp) r = 0 := by
      intro p hp
      have h := hg p hp
      rw [hr, map_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (hvq p hp)
    rw [hr, ih r hrg hrv, mul_zero]
