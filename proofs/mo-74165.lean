import OMAStatements.S_mo_74165
import Mathlib

/-!
Disproof of `OMA.S_mo_74165.main` via the smooth irreducible quartic ring torus
`(x₀^2 + x₁^2 + x₂^2 + 16)^2 - 100 (x₁^2 + x₂^2) = 0`.

Through `p = (0, 8, 0)` and `b = (0, -2, 0)` pass two distinct Villarceau circles
cut out on the sphere `x₀^2 + (x₁ - 3)^2 + x₂^2 = 25` by the planes `4 x₀ ± 3 x₂ = 0`,
together with the exceptional outer equator `x₀ = 0, x₁^2 + x₂^2 = 64`. The polynomial
is irreducible over `ℝ` (shown via `finSuccEquiv` in `x₀`), vanishes on all three circles,
yet has partial derivative `960 ≠ 0` with respect to `x₁` at `p`.
-/

namespace OMA.MO74165

open MvPolynomial
open OMA.S_mo_74165

private def pt (a b c : ℝ) : Point :=
  fun i => match i with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

@[simp] private lemma pt_0 (a b c : ℝ) : pt a b c 0 = a := rfl
@[simp] private lemma pt_1 (a b c : ℝ) : pt a b c 1 = b := rfl
@[simp] private lemma pt_2 (a b c : ℝ) : pt a b c 2 = c := rfl

private noncomputable def f : MvPolynomial (Fin 3) ℝ :=
  (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + C 16) ^ 2 - C 100 * (X 1 ^ 2 + X 2 ^ 2)

private def p : Point := pt 0 8 0
private def b : Point := pt 0 (-2) 0
private def center : Point := pt 0 3 0
private def radius : ℝ := 5

private def C1 : Set Point := OMA.S_mo_74165.Circle center radius (pt 4 0 (-3))
private def C2 : Set Point := OMA.S_mo_74165.Circle center radius (pt 4 0 3)
private def Cexc : Set Point := OMA.S_mo_74165.Circle (pt 0 0 0) 8 (pt 1 0 0)

private lemma b_ne_p : b ≠ p := by
  intro h
  have h1 : b 1 = p 1 := congrFun h 1
  simp [b, p] at h1
  norm_num at h1

private lemma C1_isCircle : IsCircle C1 :=
  ⟨center, radius, pt 4 0 (-3), by norm_num [radius], by
    intro h
    have h0 : pt 4 0 (-3) 0 = 0 := congrFun h 0
    norm_num at h0, rfl⟩

private lemma C2_isCircle : IsCircle C2 :=
  ⟨center, radius, pt 4 0 3, by norm_num [radius], by
    intro h
    have h0 : pt 4 0 3 0 = 0 := congrFun h 0
    norm_num at h0, rfl⟩

private lemma Cexc_isCircle : IsCircle Cexc :=
  ⟨pt 0 0 0, 8, pt 1 0 0, by norm_num, by
    intro h
    have h0 : pt 1 0 0 0 = 0 := congrFun h 0
    norm_num at h0, rfl⟩

private lemma p_mem_C1 : p ∈ C1 := by
  simp [C1, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Fin.sum_univ_three, p, center, radius]
  norm_num

private lemma p_mem_C2 : p ∈ C2 := by
  simp [C2, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Fin.sum_univ_three, p, center, radius]
  norm_num

private lemma p_mem_Cexc : p ∈ Cexc := by
  simp [Cexc, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Fin.sum_univ_three, p]

private lemma b_mem_C1 : b ∈ C1 := by
  simp [C1, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Fin.sum_univ_three, b, center, radius]
  norm_num

private lemma b_mem_C2 : b ∈ C2 := by
  simp [C2, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Fin.sum_univ_three, b, center, radius]
  norm_num

private lemma C1_ne_C2 : C1 ≠ C2 := by
  intro h
  let q : Point := pt 3 3 4
  have hq1 : q ∈ C1 := by
    simp [C1, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Fin.sum_univ_three, q, center, radius]
    norm_num
  have hq2 : q ∈ C2 := h ▸ hq1
  simp [C2, OMA.S_mo_74165.Circle, Fin.sum_univ_three, q, center] at hq2
  norm_num at hq2

private lemma C1_ne_Cexc : C1 ≠ Cexc := by
  intro h
  let q : Point := pt 3 3 4
  have hq1 : q ∈ C1 := by
    simp [C1, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Fin.sum_univ_three, q, center, radius]
    norm_num
  have hqe : q ∈ Cexc := h ▸ hq1
  simp [Cexc, OMA.S_mo_74165.Circle, Fin.sum_univ_three, q] at hqe

private lemma C2_ne_Cexc : C2 ≠ Cexc := by
  intro h
  let q : Point := pt (-3) 3 4
  have hq2 : q ∈ C2 := by
    simp [C2, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Fin.sum_univ_three, q, center, radius]
    norm_num
  have hqe : q ∈ Cexc := h ▸ hq2
  simp [Cexc, OMA.S_mo_74165.Circle, Fin.sum_univ_three, q] at hqe

private lemma Cexc_not_sub : ¬ Cexc ⊆ OMA.S_mo_74165.Sphere center radius := by
  intro h
  let q : Point := pt 0 (-8) 0
  have hqe : q ∈ Cexc := by
    simp [Cexc, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Fin.sum_univ_three, q]
  have hqs := h hqe
  simp [OMA.S_mo_74165.Sphere, Fin.sum_univ_three, q, center, radius] at hqs
  norm_num at hqs

private lemma eval_f_C1 {x : Point} (hx : x ∈ C1) : eval x f = 0 := by
  simp only [C1, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Set.mem_ofPred_eq,
    Fin.sum_univ_three, center, radius, pt_0, pt_1, pt_2] at hx
  rcases hx with ⟨hsp, hn⟩
  have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 16 = 6 * x 1 + 32 := by linear_combination hsp
  have h2 : 16 * x 0 ^ 2 - 9 * x 2 ^ 2 = 0 := by
    linear_combination (4 * x 0 + 3 * x 2) * hn
  have h3 : 100 * (x 1 ^ 2 + x 2 ^ 2) = (6 * x 1 + 32) ^ 2 := by
    linear_combination 64 * hsp - 4 * h2
  simp only [f, map_sub, map_pow, map_mul, map_add, eval_C, eval_X]
  rw [h1, h3]
  ring

private lemma eval_f_C2 {x : Point} (hx : x ∈ C2) : eval x f = 0 := by
  simp only [C2, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Set.mem_ofPred_eq,
    Fin.sum_univ_three, center, radius, pt_0, pt_1, pt_2] at hx
  rcases hx with ⟨hsp, hn⟩
  have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 16 = 6 * x 1 + 32 := by linear_combination hsp
  have h2 : 16 * x 0 ^ 2 - 9 * x 2 ^ 2 = 0 := by
    linear_combination (4 * x 0 - 3 * x 2) * hn
  have h3 : 100 * (x 1 ^ 2 + x 2 ^ 2) = (6 * x 1 + 32) ^ 2 := by
    linear_combination 64 * hsp - 4 * h2
  simp only [f, map_sub, map_pow, map_mul, map_add, eval_C, eval_X]
  rw [h1, h3]
  ring

private lemma eval_f_Cexc {x : Point} (hx : x ∈ Cexc) : eval x f = 0 := by
  simp only [Cexc, OMA.S_mo_74165.Circle, OMA.S_mo_74165.Sphere, Set.mem_ofPred_eq,
    Fin.sum_univ_three, pt_0, pt_1, pt_2] at hx
  rcases hx with ⟨hsp, hn⟩
  have hx0 : x 0 = 0 := by linarith
  rw [hx0] at hsp
  have hsp' : x 1 ^ 2 + x 2 ^ 2 = 64 := by linear_combination hsp
  simp only [f, map_sub, map_pow, map_mul, map_add, eval_C, eval_X, hx0]
  linear_combination (x 1 ^ 2 + x 2 ^ 2 - 4) * hsp'

private lemma pderiv_1_f_ne : eval p (pderiv 1 f) ≠ 0 := by
  unfold f
  simp only [map_sub, map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, p, pt_0, pt_1, pt_2,
    Pi.single_apply]
  norm_num

private lemma poly_deg2_form {A : Type*} [CommRing A] (g : Polynomial A)
    (hm : g.Monic) (hd : g.natDegree = 2) :
    g = Polynomial.X ^ 2 + Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0) := by
  have has := Polynomial.as_sum_range_C_mul_X_pow g
  rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at has
  have hlc : g.coeff 2 = 1 := by simpa [← hd] using hm.leadingCoeff
  rw [hlc] at has
  simp only [pow_zero, mul_one, pow_one, Polynomial.C_1] at has
  conv_lhs => rw [has]
  ring

private lemma poly_deg1_form {A : Type*} [CommRing A] (g : Polynomial A)
    (hm : g.Monic) (hd : g.natDegree = 1) :
    g = Polynomial.X + Polynomial.C (g.coeff 0) := by
  have has := Polynomial.as_sum_range_C_mul_X_pow g
  rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at has
  have hlc : g.coeff 1 = 1 := by simpa [← hd] using hm.leadingCoeff
  rw [hlc] at has
  simp only [pow_zero, mul_one, pow_one, Polynomial.C_1] at has
  conv_lhs => rw [has]
  ring

private lemma finSucc_f_eq :
    MvPolynomial.finSuccEquiv ℝ 2 f =
      Polynomial.X ^ 4 + Polynomial.C (2 * (X 0 ^ 2 + X 1 ^ 2 + C 16)) * Polynomial.X ^ 2 +
        Polynomial.C ((X 0 ^ 2 + X 1 ^ 2 - C 4) * (X 0 ^ 2 + X 1 ^ 2 - C 64)) := by
  have hX0 : MvPolynomial.finSuccEquiv ℝ 2 (X 0) = Polynomial.X :=
    MvPolynomial.finSuccEquiv_X_zero
  have hX1 : MvPolynomial.finSuccEquiv ℝ 2 (X 1) = Polynomial.C (X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have hX2 : MvPolynomial.finSuccEquiv ℝ 2 (X 2) = Polynomial.C (X 1) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 1)
  have hC : ∀ c : ℝ, MvPolynomial.finSuccEquiv ℝ 2 (C c) = Polynomial.C (C c) :=
    fun c => (MvPolynomial.finSuccEquiv ℝ 2).commutes c
  unfold f
  simp only [map_sub, map_pow, map_mul, map_add, hX0, hX1, hX2, hC]
  simp only [map_ofNat]
  ring

private lemma irred_finSucc_f : Irreducible (MvPolynomial.finSuccEquiv ℝ 2 f) := by
  let R2 : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
  have he_f : MvPolynomial.finSuccEquiv ℝ 2 f =
      Polynomial.X ^ 4 + Polynomial.C (2 * (R2 + C 16)) * Polynomial.X ^ 2 +
        Polynomial.C ((R2 - C 4) * (R2 - C 64)) := finSucc_f_eq
  let tail : Polynomial (MvPolynomial (Fin 2) ℝ) :=
    Polynomial.C (2 * (R2 + C 16)) * Polynomial.X ^ 2 + Polynomial.C ((R2 - C 4) * (R2 - C 64))
  have htail_deg : tail.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ 2) le_rfl
    · rw [Polynomial.natDegree_C]; exact Nat.zero_le 2
  have hdeg_lt : tail.degree < (Polynomial.X ^ 4 : Polynomial (MvPolynomial (Fin 2) ℝ)).degree := by
    rw [Polynomial.degree_X_pow]
    calc tail.degree ≤ tail.natDegree := Polynomial.degree_le_natDegree
      _ ≤ (2 : ℕ) := Nat.cast_le.mpr htail_deg
      _ < 4 := by decide
  have he_eq : MvPolynomial.finSuccEquiv ℝ 2 f = Polynomial.X ^ 4 + tail := by
    rw [he_f, add_assoc]
  have hdeg : (MvPolynomial.finSuccEquiv ℝ 2 f).natDegree = 4 := by
    rw [he_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt,
      Polynomial.natDegree_X_pow]
  have hmonic : (MvPolynomial.finSuccEquiv ℝ 2 f).Monic := by
    rw [he_eq]
    exact (Polynomial.monic_X_pow 4).add_of_left hdeg_lt
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h hgh
    by_contra hnot
    rw [not_or] at hnot
    rcases hnot with ⟨hg_nu, hh_nu⟩
    have hne : MvPolynomial.finSuccEquiv ℝ 2 f ≠ 0 := hmonic.ne_zero
    have hg0 : g ≠ 0 := fun hz => by subst hz; rw [zero_mul] at hgh; exact hne hgh
    have hh0 : h ≠ 0 := fun hz => by subst hz; rw [mul_zero] at hgh; exact hne hgh
    have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hgh
      rw [Polynomial.leadingCoeff_mul, hmonic.leadingCoeff] at this
      exact this.symm
    have hlc' : h.leadingCoeff * g.leadingCoeff = 1 := by rw [mul_comm]; exact hlc
    have hg_deg_pos : 1 ≤ g.natDegree := by
      by_contra hle
      have h0 : g.natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hu : IsUnit g.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨h.leadingCoeff, hlc⟩
      have hlc0 : g.leadingCoeff = g.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
      rw [← hlc0] at hC
      exact hg_nu (hC ▸ Polynomial.isUnit_C.mpr hu)
    have hh_deg_pos : 1 ≤ h.natDegree := by
      by_contra hle
      have h0 : h.natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hu : IsUnit h.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, hlc'⟩
      have hlc0 : h.leadingCoeff = h.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
      rw [← hlc0] at hC
      exact hh_nu (hC ▸ Polynomial.isUnit_C.mpr hu)
    have hdeg_sum : g.natDegree + h.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hdeg]
    let g' := Polynomial.C h.leadingCoeff * g
    let h' := Polynomial.C g.leadingCoeff * h
    have hg'h' : g' * h' = MvPolynomial.finSuccEquiv ℝ 2 f := by
      calc g' * h' = Polynomial.C (h.leadingCoeff * g.leadingCoeff) * (g * h) := by
            simp only [g', h', map_mul]; ring
        _ = 1 * MvPolynomial.finSuccEquiv ℝ 2 f := by rw [hlc', map_one, ← hgh]
        _ = MvPolynomial.finSuccEquiv ℝ 2 f := one_mul _
    have hg'_monic : g'.Monic := by
      unfold Polynomial.Monic
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc']
    have hh'_monic : h'.Monic := by
      unfold Polynomial.Monic
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc]
    have hg'_deg : g'.natDegree = g.natDegree :=
      Polynomial.natDegree_C_mul_of_mul_ne_zero (by rw [hlc']; exact one_ne_zero)
    have hh'_deg : h'.natDegree = h.natDegree :=
      Polynomial.natDegree_C_mul_of_mul_ne_zero (by rw [hlc]; exact one_ne_zero)
    have linear_impossible : ∀ k : Polynomial (MvPolynomial (Fin 2) ℝ),
        k.Monic → k.natDegree = 1 → (∃ q, k * q = MvPolynomial.finSuccEquiv ℝ 2 f) → False := by
      intro k hk_m hk_d ⟨q, hkq⟩
      have hk_eq := poly_deg1_form k hk_m hk_d
      let a := -(k.coeff 0)
      have heval_k : Polynomial.eval a k = 0 := by rw [hk_eq]; simp [a]
      have heval_ef : Polynomial.eval a (MvPolynomial.finSuccEquiv ℝ 2 f) = 0 := by
        rw [← hkq, Polynomial.eval_mul, heval_k, zero_mul]
      rw [he_f] at heval_ef
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at heval_ef
      have heval0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℝ))) heval_ef
      simp only [map_add, map_pow, map_mul, map_sub, map_ofNat, map_zero, eval_X, R2] at heval0
      have hsq : ((MvPolynomial.eval (fun _ : Fin 2 => (0 : ℝ))) a ^ 2 + 16) ^ 2 = 0 := by
        linear_combination heval0
      nlinarith [sq_nonneg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℝ)) a)]
    have hcase : g'.natDegree = 1 ∨ h'.natDegree = 1 ∨ (g'.natDegree = 2 ∧ h'.natDegree = 2) := by
      omega
    rcases hcase with hg1 | hh1 | ⟨hg2, hh2⟩
    · exact linear_impossible g' hg'_monic hg1 ⟨h', hg'h'⟩
    · exact linear_impossible h' hh'_monic hh1 ⟨g', by rw [mul_comm]; exact hg'h'⟩
    · have hg'_eq := poly_deg2_form g' hg'_monic hg2
      have hh'_eq := poly_deg2_form h' hh'_monic hh2
      set a := g'.coeff 1
      set b := g'.coeff 0
      set c := h'.coeff 1
      set d := h'.coeff 0
      have hexp :
          (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
          (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d) =
          Polynomial.X ^ 4 + Polynomial.C (a + c) * Polynomial.X ^ 3 +
            Polynomial.C (d + a * c + b) * Polynomial.X ^ 2 +
            Polynomial.C (a * d + b * c) * Polynomial.X + Polynomial.C (b * d) := by
        simp only [map_add, map_mul]
        ring
      have hprod_eq :
          Polynomial.X ^ 4 + Polynomial.C (a + c) * Polynomial.X ^ 3 +
            Polynomial.C (d + a * c + b) * Polynomial.X ^ 2 +
            Polynomial.C (a * d + b * c) * Polynomial.X + Polynomial.C (b * d) =
          Polynomial.X ^ 4 + Polynomial.C (2 * (R2 + C 16)) * Polynomial.X ^ 2 +
            Polynomial.C ((R2 - C 4) * (R2 - C 64)) := by
        rw [← hexp, ← hg'_eq, ← hh'_eq, hg'h', he_f]
      have hc3 := congrArg (fun q => q.coeff 3) hprod_eq
      have hc2 := congrArg (fun q => q.coeff 2) hprod_eq
      have hc1 := congrArg (fun q => q.coeff 1) hprod_eq
      have hc0 := congrArg (fun q => q.coeff 0) hprod_eq
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc3 hc2 hc1 hc0
      have hc3' : a + c = 0 := by simpa using hc3
      have hc2' : d + a * c + b = 2 * (R2 + C 16) := by simpa using hc2
      have hc1' : a * d + b * c = 0 := by simpa using hc1
      have hc0' : b * d = (R2 - C 4) * (R2 - C 64) := by simpa using hc0
      have hc_neg : c = -a := by linear_combination hc3'
      rw [hc_neg] at hc1' hc2'
      have hfac : a * (d - b) = 0 := by linear_combination hc1'
      rcases mul_eq_zero.mp hfac with ha0 | hdb
      · rw [ha0] at hc2'
        have hbd_sum : b + d = 2 * (R2 + C 16) := by linear_combination hc2'
        have hsq : (b - d) ^ 2 = C 400 * R2 := by
          calc (b - d) ^ 2 = (b + d) ^ 2 - 4 * (b * d) := by ring
            _ = (2 * (R2 + C 16)) ^ 2 - 4 * ((R2 - C 4) * (R2 - C 64)) := by rw [hbd_sum, hc0']
            _ = C 400 * R2 := by simp only [map_ofNat]; ring
        let φ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
          MvPolynomial.eval₂Hom Polynomial.C (fun i => match i with | ⟨0, _⟩ => Polynomial.X | ⟨1, _⟩ => 1)
        have hφ_R2 : φ R2 = Polynomial.X ^ 2 + 1 := by
          simp [φ, R2]
        have hφ_sq := congrArg φ hsq
        rw [map_pow, map_mul, hφ_R2] at hφ_sq
        simp only [φ, map_ofNat] at hφ_sq
        set q := φ (b - d)
        have hdeg_rhs : (400 * (Polynomial.X ^ 2 + 1) : Polynomial ℝ).natDegree = 2 := by
          compute_degree!
        have hq_deg : q.natDegree = 1 := by
          have h2 : 2 * q.natDegree = 2 := by
            rw [← Polynomial.natDegree_pow, hφ_sq, hdeg_rhs]
          omega
        have hq_sum := Polynomial.as_sum_range_C_mul_X_pow q
        rw [hq_deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hq_sum
        simp only [pow_zero, mul_one, pow_one] at hq_sum
        set u := q.coeff 1
        set v := q.coeff 0
        have hexp2 : (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ 2 =
            Polynomial.C (u ^ 2) * Polynomial.X ^ 2 + Polynomial.C (2 * u * v) * Polynomial.X +
              Polynomial.C (v ^ 2) := by
          simp only [map_pow, map_mul, map_ofNat]
          ring
        have hq_eq : Polynomial.C (u ^ 2) * Polynomial.X ^ 2 + Polynomial.C (2 * u * v) * Polynomial.X +
              Polynomial.C (v ^ 2) = 400 * (Polynomial.X ^ 2 + 1) := by
          rw [← hexp2, add_comm (Polynomial.C u * Polynomial.X), ← hq_sum, ← hφ_sq]
        have hq2 := congrArg (fun s : Polynomial ℝ => s.coeff 2) hq_eq
        have hq1 := congrArg (fun s : Polynomial ℝ => s.coeff 1) hq_eq
        have hq0 := congrArg (fun s : Polynomial ℝ => s.coeff 0) hq_eq
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C, mul_add, mul_one] at hq2 hq1 hq0
        have h400 : (400 : Polynomial ℝ) = Polynomial.C 400 := rfl
        have hu : u ^ 2 = 400 := by
          simpa [h400, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hq2
        have hv : v ^ 2 = 400 := by
          simpa [h400, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hq0
        have huv : 2 * u * v = 0 := by
          simpa [h400, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hq1
        rcases mul_eq_zero.mp (by linarith : u * v = 0) with hu0 | hv0
        · rw [hu0] at hu; norm_num at hu
        · rw [hv0] at hv; norm_num at hv
      · have hd_eq : d = b := sub_eq_zero.mp hdb
        rw [hd_eq] at hc0'
        have hev5 := congrArg (MvPolynomial.eval (fun i => match i with | ⟨0, _⟩ => (5 : ℝ) | ⟨1, _⟩ => 0)) hc0'
        simp only [map_mul, map_sub, map_pow, map_add, map_ofNat, eval_X, R2] at hev5
        norm_num at hev5
        nlinarith

private lemma irred_f : Irreducible f := by
  let e := MvPolynomial.finSuccEquiv ℝ 2
  have he := irreducible_iff.mp irred_finSucc_f
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    exact he.1 (hu.map e.toRingHom)
  · intro g h hgh
    have he_gh : e f = e g * e h := by rw [hgh, map_mul]
    rcases he.2 he_gh with hg | hh
    · left
      rcases hg with ⟨u, hu⟩
      refine ⟨⟨g, e.symm (u⁻¹ : (Polynomial (MvPolynomial (Fin 2) ℝ))ˣ), ?_, ?_⟩, rfl⟩
      · apply e.injective
        rw [map_mul, e.apply_symm_apply, ← hu, Units.mul_inv, map_one]
      · apply e.injective
        rw [map_mul, e.apply_symm_apply, ← hu, Units.inv_mul, map_one]
    · right
      rcases hh with ⟨u, hu⟩
      refine ⟨⟨h, e.symm (u⁻¹ : (Polynomial (MvPolynomial (Fin 2) ℝ))ˣ), ?_, ?_⟩, rfl⟩
      · apply e.injective
        rw [map_mul, e.apply_symm_apply, ← hu, Units.mul_inv, map_one]
      · apply e.injective
        rw [map_mul, e.apply_symm_apply, ← hu, Units.inv_mul, map_one]

end OMA.MO74165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74165.main) := by
  intro hmain
  have h1 := hmain OMA.MO74165.f OMA.MO74165.irred_f OMA.MO74165.p OMA.MO74165.b
    OMA.MO74165.center OMA.MO74165.radius
    {OMA.MO74165.C1, OMA.MO74165.C2, OMA.MO74165.Cexc} OMA.MO74165.Cexc
    OMA.MO74165.b_ne_p (by norm_num [OMA.MO74165.radius])
    (by simp)
    ⟨OMA.MO74165.C1, ⟨by simp, by intro h; exact OMA.MO74165.C1_ne_Cexc h⟩,
     OMA.MO74165.C2, ⟨by simp, by intro h; exact OMA.MO74165.C2_ne_Cexc h⟩,
     OMA.MO74165.C1_ne_C2⟩
    (by
      intro c hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨OMA.MO74165.C1_isCircle, OMA.MO74165.p_mem_C1, fun _ hx => OMA.MO74165.eval_f_C1 hx⟩
      · exact ⟨OMA.MO74165.C2_isCircle, OMA.MO74165.p_mem_C2, fun _ hx => OMA.MO74165.eval_f_C2 hx⟩
      · exact ⟨OMA.MO74165.Cexc_isCircle, OMA.MO74165.p_mem_Cexc, fun _ hx => OMA.MO74165.eval_f_Cexc hx⟩)
    (by
      intro c hc
      rcases hc with ⟨hc_mem, hc_ne⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
      rcases hc_mem with rfl | rfl | rfl
      · exact ⟨OMA.MO74165.b_mem_C1, fun _ hx => hx.1⟩
      · exact ⟨OMA.MO74165.b_mem_C2, fun _ hx => hx.1⟩
      · exact absurd rfl hc_ne)
    OMA.MO74165.Cexc_not_sub
    1
  exact OMA.MO74165.pderiv_1_f_ne h1
