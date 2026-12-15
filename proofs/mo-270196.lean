import OMAStatements.S_mo_270196

open OMA.S_mo_270196

namespace AlmostPD

variable {n : ℕ} (A : PoincareDualityData n) {j k : ℕ}

lemma twisted (h : j + (k + 1) = n) (h' : (j + 1) + k = n) (u : A.H_2_coh k) :
    A.sq1H j (A.pd h' u) =
      A.pd h (A.sq1 k u + A.cup (Nat.add_comm 1 k) A.w1 u) := by
  subst n
  apply A.kronecker_nondeg
  intro v
  have hw := A.wu_formula (m := j + k) rfl (A.cup rfl v u)
  change A.evalFund (A.redC (j + k + 1) (A.bockC (j + k) (A.cup rfl v u))) = _ at hw
  rw [A.cartan_sq1 v u, ← A.cup_assoc (Nat.add_comm 1 j) h' rfl (by omega) A.w1 v u,
    A.cup_comm (Nat.add_comm 1 j) rfl A.w1 v,
    A.cup_assoc rfl h' (Nat.add_comm 1 k) rfl v A.w1 u] at hw
  unfold PoincareDualityData.sq1H PoincareDualityData.sq1
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, A.kronecker_bock,
    A.kronecker_pd, A.kronecker_pd, map_add (A.cup _ v)]
  rw [map_add A.evalFund] at hw
  rw [map_add A.evalFund, ← hw, add_left_comm (A.evalFund _), ← map_add A.evalFund, A.two_H2coh, map_zero, add_zero]

lemma obstruction (h' : (j + 1) + k = n) (x : A.H_Z_coh k) :
    A.redH j (A.bockH j (A.pd h' (A.redC k x))) = 0 ↔
      A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x) = 0 := by
  have h : j + (k + 1) = n := by omega
  have hc := (A.exact_red_bockC k (A.redC k x)).2 ⟨x, rfl⟩
  change A.sq1H j _ = 0 ↔ _
  rw [twisted A h h']
  unfold PoincareDualityData.sq1
  rw [AddMonoidHom.comp_apply, hc, map_zero, zero_add, ← map_zero (A.pd h)]
  exact (A.pd h).injective.eq_iff

lemma necessary (h' : (j + 1) + k = n) (hd : AlmostPoincareDuality A (j + 1) k h')
    (x : A.H_Z_coh k) : A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x) = 0 := by
  obtain ⟨a, ha⟩ := hd x
  apply (obstruction A h' x).1
  rw [(A.exact_red_bockH j _).2 ⟨a, ha.symm⟩, map_zero]

lemma lift (h' : (j + 1) + k = n)
    (f : ∀ x : A.H_Z_coh k, A.bockH j (A.pd h' (A.redC k x)) = 0) :
    AlmostPoincareDuality A (j + 1) k h' := by
  intro x
  obtain ⟨a, ha⟩ := (A.exact_red_bockH j _).1 (f x)
  exact ⟨a, ha.symm⟩

lemma cellular (m k : ℕ) (hk : k ≤ 2 * m) :
    (∀ x : rpCohomZ m k, ∃ a : rpHomZ m (2 * m - k),
      rpCohomRed m k x = rpHomRed m (2 * m - k) a) ↔
      (k % 2 = 1 ∨ k = 2 * m) := by
  constructor
  · intro f
    by_contra hn
    have hc : rpCoboundary m k 1 = 0 := by
      unfold rpCoboundary rpBoundary
      rw [if_neg (by omega)]
    obtain ⟨a, ha⟩ := f (Quotient.mk (rpCohomSetoid m k) ⟨1, hc⟩)
    revert ha
    refine Quotient.inductionOn a ?_
    rintro ⟨z, hz⟩ he
    unfold rpBoundary at hz
    rw [if_pos (by omega)] at hz
    change ((1 : ℤ) : ZMod 2) = (z : ZMod 2) at he
    rw [show z = 0 by omega, Int.cast_zero, Int.cast_one] at he
    exact (by decide : (1 : ZMod 2) ≠ 0) he
  · intro h x
    refine Quotient.inductionOn x ?_
    intro z
    have hz : rpBoundary m (2 * m - k) z.1 = 0 := by
      unfold rpBoundary
      rw [if_neg (by omega)]
    exact ⟨Quotient.mk (rpHomSetoid m (2 * m - k)) ⟨z.1, hz⟩, rfl⟩

end AlmostPD

open AlmostPD

theorem OMA.solution : type_of% @OMA.S_mo_270196.main := by
  refine ⟨fun _ A _ _ => twisted A, fun _ A _ _ => necessary A, ?_, ?_, ?_, ?_, ?_⟩
  · intro n A j k h' h2
    apply AlmostPD.lift A h'
    intro x
    exact h2 _ ((A.exact_bock_twoH j _).1 ⟨_, rfl⟩)
  · intro n A j k h' h4
    refine ⟨necessary A h', fun hw => AlmostPD.lift A h' ?_⟩
    intro x
    obtain ⟨a, ha⟩ := (A.exact_two_redH j _).1 ((obstruction A h' x).2 (hw x))
    rw [← ha]
    apply h4
    rw [ha]
    exact (A.exact_bock_twoH j _).1 ⟨_, rfl⟩
  · intro n A j k h D hd x
    exact ⟨D x, (hd x).symm⟩
  · intro n A j h' hd
    obtain ⟨x, hx⟩ := A.unit0_lift
    have hw := necessary A h' hd x
    rw [hx, A.cup_w1_unit0] at hw
    exact hw
  · intro m _
    refine ⟨?_, ?_, cellular m⟩
    · intro k x
      unfold rpBoundary
      split_ifs <;> omega
    · intro k x
      unfold rpCoboundary rpBoundary
      split_ifs <;> omega
