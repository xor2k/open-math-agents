import OMAStatements.S_mo_106741

/-!
# First-order deformation of a conserved quantity in a Lie (Poisson) algebra

Source: https://mathoverflow.net/questions/106741
Credit: @Kay0k1

Hamiltonian form of Noether: Q is an invariant of H when [Q, H] = 0. Deform H to H + t H1 and
ask for a deformed invariant Q + t Q1. In any Lie algebra over a field K of characteristic
not 2: (1) Q + t Q1 is an invariant of H + t H1 for every t if and only if [Q,H] = 0,
[Q,H1] + [Q1,H] = 0 and [Q1,H1] = 0; so the first-order problem is to solve
[H, Q1] = [Q, H1], i.e. the obstruction [Q, H1] must lie in the image of ad H.
(2) The obstruction is an ad H cocycle relative to the deformation: if [Q,H] = 0 then
[H,[Q,H1]] = [Q,[H,H1]]. (3) The correction Q1 is unique exactly up to invariants of H.
(4) Invariants of H are closed under the bracket (Poisson theorem).
Scope: one-parameter linear deformations in an abstract Lie algebra; variational calculus,
Lagrangian Noether theorem and L-infinity deformations are not formalized. Weak fit: the
post is a reference request.
-/

open OMA.S_mo_106741

theorem OMA.solution : type_of% @OMA.S_mo_106741.main := by
  intro K L _ _ _ h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H H1 Q Q1
    have expand : ∀ t : K, ⁅Q + t • Q1, H + t • H1⁆
        = ⁅Q, H⁆ + t • (⁅Q, H1⁆ + ⁅Q1, H⁆) + (t * t) • ⁅Q1, H1⁆ := by
      intro t
      simp only [add_lie, lie_add, smul_lie, lie_smul, smul_add, mul_smul]
      abel
    constructor
    · intro h
      have h0 : ⁅Q, H⁆ = 0 := by simpa using h 0
      have hp := h 1
      have hm := h (-1)
      rw [expand] at hp hm
      simp only [h0, zero_add, one_smul, mul_one, neg_smul, mul_neg, neg_neg] at hp hm
      have hC : (2 : K) • ⁅Q1, H1⁆ = 0 := by
        have : (2 : K) • ⁅Q1, H1⁆ = (⁅Q, H1⁆ + ⁅Q1, H⁆ + ⁅Q1, H1⁆)
            + (-(⁅Q, H1⁆ + ⁅Q1, H⁆) + ⁅Q1, H1⁆) := by
          rw [two_smul]; abel
        rw [this, hp, hm, add_zero]
      have hC' : ⁅Q1, H1⁆ = 0 := (smul_eq_zero.1 hC).resolve_left h2
      refine ⟨h0, ?_, hC'⟩
      rw [hC', add_zero] at hp
      exact hp
    · rintro ⟨h0, h1, h2'⟩ t
      rw [expand, h0, h1, h2']
      simp
  · intro H H1 Q hQ
    have hHQ : ⁅H, Q⁆ = 0 := by rw [← lie_skew, hQ, neg_zero]
    rw [leibniz_lie, hHQ, zero_lie, zero_add]
  · intro H H1 Q Q1 Q1' h
    rw [sub_lie]
    constructor
    · intro h'
      have : ⁅Q1', H⁆ = ⁅Q1, H⁆ := by
        have e := h'.trans h.symm
        exact add_left_cancel e
      rw [this, sub_self]
    · intro h'
      rw [sub_eq_zero.1 h']
      exact h
  · intro H P Q hP hQ
    have hHP : ⁅H, P⁆ = 0 := by rw [← lie_skew, hP, neg_zero]
    have hHQ : ⁅H, Q⁆ = 0 := by rw [← lie_skew, hQ, neg_zero]
    rw [← lie_skew, leibniz_lie, hHP, hHQ, zero_lie, lie_zero, add_zero, neg_zero]
