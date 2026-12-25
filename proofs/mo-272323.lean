import OMAStatements.S_mo_272323

/-!
# Picard-Fuchs equations: Griffiths-Dwork reduction for the Hesse pencil and the Appell F1
system for the trigonal curves y^3 = x (x-1) (x-a) (x-b)

Source: https://mathoverflow.net/questions/272323
Credit: @Kay0k1
-/

private lemma hesse (R : Type) [CommRing R] (l : R) :
    let x : MvPolynomial (Fin 3) R := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) R := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) R := MvPolynomial.X 2
    let L : MvPolynomial (Fin 3) R := MvPolynomial.C l
    let F := x ^ 3 + y ^ 3 + z ^ 3 - L * x * y * z
    let A0 := 9 * y ^ 2 * z ^ 2
    let A1 := 3 * L * y * z ^ 3
    let A2 := L ^ 2 * x * y * z ^ 2
    (27 - L ^ 3) * (x * y * z) ^ 2 =
        A0 * MvPolynomial.pderiv 0 F + A1 * MvPolynomial.pderiv 1 F
          + A2 * MvPolynomial.pderiv 2 F ∧
    MvPolynomial.pderiv 0 A0 + MvPolynomial.pderiv 1 A1 + MvPolynomial.pderiv 2 A2 =
        3 * L ^ 2 * (x * y * z) + L * z * MvPolynomial.pderiv 2 F ∧
    MvPolynomial.pderiv 2 (L * z) = L := by
  intro x y z L F A0 A1 A2
  have h9 : (9 : MvPolynomial (Fin 3) R) = MvPolynomial.C 9 := (map_ofNat _ _).symm
  have h3 : (3 : MvPolynomial (Fin 3) R) = MvPolynomial.C 3 := (map_ofNat _ _).symm
  have d0 : MvPolynomial.pderiv 0 F = 3 * x ^ 2 - L * y * z := by
    simp only [F, x, y, z, L, map_sub, map_add, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    simp
  have d1 : MvPolynomial.pderiv 1 F = 3 * y ^ 2 - L * x * z := by
    simp only [F, x, y, z, L, map_sub, map_add, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    simp
  have d2 : MvPolynomial.pderiv 2 F = 3 * z ^ 2 - L * x * y := by
    simp only [F, x, y, z, L, map_sub, map_add, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    simp
  have e0 : MvPolynomial.pderiv 0 A0 = 0 := by
    simp only [A0, y, z, h9, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    simp
  have e1 : MvPolynomial.pderiv 1 A1 = 3 * L * z ^ 3 := by
    simp only [A1, y, z, L, h3, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    simp
  have e2 : MvPolynomial.pderiv 2 A2 = 2 * L ^ 2 * x * y * z := by
    simp only [A2, x, y, z, L, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [d0, d1, d2]; simp only [A0, A1, A2]; ring
  · rw [e0, e1, e2, d2]; ring
  · simp only [z, L, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
      Pi.single_apply]
    simp

private lemma series (c : ℕ → ℤ) (hc : ∀ n, c n * (n.factorial : ℤ) ^ 3 = ((3 * n).factorial : ℤ))
    (n : ℕ) :
    27 * (3 * (n : ℤ) + 1) * (3 * n + 2) * c n
      - (3 * (n : ℤ) + 4) * (3 * n + 5) * c (n + 1)
      + 3 * (3 * (n : ℤ) + 4) * c (n + 1) - c (n + 1) = 0 := by
  have h1 := hc n
  have h2 := hc (n + 1)
  have e : 3 * (n + 1) = 3 * n + 1 + 1 + 1 := by ring
  rw [e] at h2
  simp only [Nat.factorial_succ] at h2
  push_cast at h2
  rw [← h1] at h2
  have hf : (n.factorial : ℤ) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast n.factorial_ne_zero)
  have hn : ((n : ℤ) + 1) ≠ 0 := by positivity
  have key : (c (n + 1) * ((n : ℤ) + 1) ^ 2 - 3 * (3 * n + 1) * (3 * n + 2) * c n)
      * (((n : ℤ) + 1) * (n.factorial : ℤ) ^ 3) = 0 := by linear_combination h2
  have k2 : c (n + 1) * ((n : ℤ) + 1) ^ 2 - 3 * (3 * n + 1) * (3 * n + 2) * c n = 0 :=
    (mul_eq_zero.mp key).resolve_right (mul_ne_zero hn hf)
  linear_combination (-9 : ℤ) * k2

private lemma shift_pow {x t e : ℝ} (h : t < x) :
    HasDerivAt (fun u => (x - u) ^ (-e)) (e / (x - t) * (x - t) ^ (-e)) t := by
  have h0 : x - t ≠ 0 := by linarith
  have := ((hasDerivAt_id t).const_sub x).rpow_const (p := -e) (Or.inl h0)
  refine this.congr_deriv ?_
  simp only [id]
  rw [Real.rpow_sub_one h0]
  ring

private lemma base_pow {t c e : ℝ} (h : c < t) :
    HasDerivAt (fun u => (u - c) ^ (-e)) (-e / (t - c) * (t - c) ^ (-e)) t := by
  have h0 : t - c ≠ 0 := by linarith
  have := ((hasDerivAt_id t).sub_const c).rpow_const (p := -e) (Or.inl h0)
  refine this.congr_deriv ?_
  simp only [id]
  rw [Real.rpow_sub_one h0]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_272323.main := by
  refine ⟨fun R _ l => hesse R l, fun c hc => ⟨by ring, fun n => series c hc n⟩, ?_⟩
  intro p q r s a b x hx0 hx1 hxa hxb
  intro f Fa Fb Faa Fab al ga
  have ha : x - a ≠ 0 := by linarith
  have hb : x - b ≠ 0 := by linarith
  have h1 : x - 1 ≠ 0 := by linarith
  have h0 : x ≠ 0 := by linarith
  have dA : HasDerivAt (fun t => f t b x) Fa a := by
    have := ((shift_pow (e := r) hxa).const_mul (x ^ (-p) * (x - 1) ^ (-q))).mul_const
      ((x - b) ^ (-s))
    refine this.congr_deriv ?_
    simp only [Fa, f]; ring
  have dB : HasDerivAt (fun t => f a t x) Fb b := by
    have := (shift_pow (e := s) hxb).const_mul
      (x ^ (-p) * (x - 1) ^ (-q) * (x - a) ^ (-r))
    refine this.congr_deriv ?_
    simp only [Fb, f]; ring
  refine ⟨dA, dB, ?_, ?_, ?_, ?_⟩
  · have hi : HasDerivAt (fun t => r / (x - t)) (r / (x - a) ^ 2) a := by
      have := (((hasDerivAt_id a).const_sub x).inv ha).const_mul r
      refine this.congr_deriv ?_
      simp only [id]; ring
    refine (hi.mul dA).congr_deriv ?_
    simp only [Faa, Fa]
    field_simp
    ring
  · refine (dB.const_mul (r / (x - a))).congr_deriv ?_
    simp only [Fab, Fb]
    field_simp
  · simp only [Fab, Fa, Fb]
    field_simp
    ring
  · have hG : HasDerivAt (fun t => t * (t - 1) / (t - a))
        (((2 * x - 1) * (x - a) - x * (x - 1)) / (x - a) ^ 2) x := by
      have := ((hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)).div
        ((hasDerivAt_id x).sub_const a) ha
      refine this.congr_deriv ?_
      simp only [id, Pi.mul_apply]; ring
    have P0 : HasDerivAt (fun u : ℝ => u ^ (-p)) (-p / x * x ^ (-p)) x := by
      simpa using base_pow (c := 0) (e := p) hx0
    have hf := ((P0.mul (base_pow (e := q) hx1)).mul (base_pow (e := r) hxa)).mul
      (base_pow (e := s) hxb)
    refine ⟨_, hG.mul hf, ?_⟩
    simp only [Faa, Fab, Fa, Fb, al, ga, f, Pi.mul_apply]
    generalize x ^ (-p) = X0
    generalize (x - 1) ^ (-q) = X1
    generalize (x - a) ^ (-r) = X2
    generalize (x - b) ^ (-s) = X3
    field_simp
    ring
