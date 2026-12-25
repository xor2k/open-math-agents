import OMAStatements.S_mo_229228
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229228.main := by
  constructor
  · intro p n hp hn
    dsimp only
    have hp_lt : ‖(p : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_p]
      have hgt : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
      exact inv_lt_one_of_one_lt₀ hgt
    have hnorm1 : ∀ a : ℤ_[p], ‖(1 : ℤ_[p]) + (p : ℤ_[p]) ^ n * a‖ = 1 := by
      intro a
      have hpa : ‖(p : ℤ_[p]) ^ n * a‖ < 1 := by
        rw [norm_mul, norm_pow]
        have hpn : ‖(p : ℤ_[p])‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg _) hp_lt (by omega)
        have ha : ‖a‖ ≤ 1 := PadicInt.norm_le_one a
        nlinarith [norm_nonneg a, pow_nonneg (norm_nonneg (p : ℤ_[p])) n]
      have hneq : ‖(p : ℤ_[p]) ^ n * a‖ ≠ ‖(1 : ℤ_[p])‖ := by rw [norm_one]; exact hpa.ne
      rw [PadicInt.norm_add_eq_max_of_ne hneq.symm, norm_one, max_eq_left hpa.le]
    refine ⟨⟨0, by simp⟩, fun x ⟨a, hx⟩ ↦ ?_, fun x ⟨a, hx⟩ y ⟨b, hy⟩ ↦ ?_⟩
    · subst hx
      have hnx : ‖(1 : ℤ_[p]) + (p : ℤ_[p]) ^ n * a‖ = 1 := hnorm1 a
      have hu : IsUnit ((1 : ℤ_[p]) + (p : ℤ_[p]) ^ n * a) := PadicInt.isUnit_iff.mpr hnx
      refine ⟨hu, hnx, ?_⟩
      refine ⟨-a * ((1 : ℤ_[p]) + (p : ℤ_[p]) ^ n * a).inv, ?_⟩
      have hm : ((1 : ℤ_[p]) + (p : ℤ_[p]) ^ n * a) * ((1 : ℤ_[p]) + (p : ℤ_[p]) ^ n * a).inv = 1 :=
        PadicInt.mul_inv hnx
      linear_combination hm
    · exact ⟨a + b + (p : ℤ_[p]) ^ n * a * b, by rw [hx, hy]; ring⟩
  · intro R _ u
    have hsurj : Function.Surjective (Polynomial.evalRingHom u) := fun r ↦
      ⟨Polynomial.C r, by simp⟩
    have hker : RingHom.ker (Polynomial.evalRingHom u) =
        Ideal.span {Polynomial.X - Polynomial.C u} := by
      ext f
      simp only [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton]
      exact (Polynomial.dvd_iff_isRoot (p := f) (a := u)).symm
    refine ⟨hsurj, hker, ⟨(Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)⟩, fun u₂ hne hmem ↦ ?_⟩
    rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot] at hmem
    simp [Polynomial.IsRoot, sub_eq_zero] at hmem
    exact hne hmem.symm
