import OMAStatements.S_mo_77153
open OMA.S_mo_77153

lemma mo77153_eval_add {R : Type} [CommRing R] {a e : R} (he : e ^ 2 = 0)
    (f : Polynomial R) :
    Polynomial.eval (a + e) f =
      Polynomial.eval a f + e * Polynomial.eval a (Polynomial.derivative f) := by
  have hp (n : ℕ) : (a + e) ^ (n + 1) = a ^ (n + 1) + e * (↑(n + 1) : R) * a ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (a + e) (n + 1), ih, pow_succ a (n + 1), pow_succ a n]
      push_cast
      linear_combination ((n : R) + 1) * a ^ n * he
  induction f using Polynomial.induction_on' with
  | add p q hp' hq' =>
    simp only [Polynomial.derivative_add, Polynomial.eval_add, hp', hq']
    ring
  | monomial n c =>
    rw [Polynomial.derivative_monomial]
    simp only [Polynomial.eval_monomial]
    cases n with
    | zero => simp
    | succ n =>
      rw [hp n]
      simp only [Nat.succ_sub_one]
      ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77153.main) := by
  intro h
  let : IsLocalRing (ZMod 4) := by
    have hu : ∀ a b : ZMod 4, a + b = 1 → IsUnit a ∨ IsUnit b := by
      intro a b hab
      rw [isUnit_iff_exists_inv, isUnit_iff_exists_inv]
      fin_cases a <;> fin_cases b <;> first | decide | exfalso; exact (by decide : _ ≠ _) hab
    exact
      { exists_pair_ne := ⟨0, 1, by decide⟩
        isUnit_or_isUnit_of_add_one := fun hab => hu _ _ hab }
  let : HenselianLocalRing (ZMod 4) := by
    constructor
    intro f _ a ha hd
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hd
    let e := -(Polynomial.eval a f) * u
    have he : e ∈ IsLocalRing.maximalIdeal (ZMod 4) := by
      exact Ideal.mul_mem_right _ _ ((IsLocalRing.maximalIdeal (ZMod 4)).neg_mem ha)
    have hs (x : ZMod 4) (hx : ¬ IsUnit x) : x ^ 2 = 0 := by
      rw [isUnit_iff_exists_inv] at hx
      fin_cases x <;> first | decide | exact (hx (by decide)).elim
    have he2 := hs e he
    refine ⟨a + e, ?_, by simpa only [add_sub_cancel_left] using he⟩
    change Polynomial.eval (a + e) f = 0
    have ht : Polynomial.eval (a + e) f =
        Polynomial.eval a f + e * Polynomial.eval a (Polynomial.derivative f) := by
      exact mo77153_eval_add he2 f
    rw [ht]
    dsimp [e]
    rw [mul_assoc, mul_comm u, hu, mul_one, add_neg_cancel]
  obtain ⟨s, _⟩ := h (ZMod 4) (ZMod 4)
  have hn : (2 : ZMod 4) ∈ nilradical (ZMod 4) := by
    exact (mem_nilradical).2 ⟨2, by decide⟩
  have hz : (2 : ZMod 4 ⧸ nilradical (ZMod 4)) = 0 := by
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem).2 hn
  have hbad : (2 : ZMod 4) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg s hz
  exact (by decide : (2 : ZMod 4) ≠ 0) hbad
