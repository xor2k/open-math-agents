import OMAStatements.S_mo_200024

/-!
Source: https://mathoverflow.net/questions/200024
Credit: @Kay0k1

Direct geometric Borel-Weil theorem for SU(2) on CP^1 = SU(2)/U(1) without
complexification or Lie algebra machinery: for every degree d in N, the
space V_d of global holomorphic sections of O(d) (modeled explicitly as
homogeneous polynomials of degree d in two complex variables z_0, z_1)
carries a representation of SU(2) by (g . f)(z) = f(g^T z), has exact
diagonal torus weights 2k - d (k = 0, ..., d) with multiplicity 1, and is
irreducible as a C-representation of SU(2) (every nonzero SU(2)-invariant
subspace equals V_d).
-/

open OMA.S_mo_200024

private noncomputable def diagSU2 (θ : ℝ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![Complex.exp (Complex.I * θ), Complex.exp (-(Complex.I * θ))],
    by
      constructor
      · rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.diagonal] <;>
          rw [← Complex.exp_conj, ← Complex.exp_add] <;>
          simp [Complex.conj_I, Complex.conj_ofReal]
      · simp [Matrix.det_diagonal, ← Complex.exp_add]⟩

private noncomputable def rotSU2 : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![((Real.sqrt 2 : ℂ)⁻¹), -((Real.sqrt 2 : ℂ)⁻¹)],
               ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)]],
    by
      have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hconj : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
        simp [Complex.star_def]
      constructor
      · rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hconj] <;>
          field_simp [hne] <;> rw [hsq] <;> norm_num
      · simp [Matrix.det_fin_two]
        field_simp [hne]
        rw [hsq]
        norm_num⟩

private lemma su2Act_add (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) (f₁ f₂ : (Fin 2 → ℂ) → ℂ) :
    su2Act g (f₁ + f₂) = su2Act g f₁ + su2Act g f₂ := rfl

private lemma su2Act_smul (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) (c : ℂ)
    (f : (Fin 2 → ℂ) → ℂ) : su2Act g (c • f) = c • su2Act g f := rfl

private lemma su2Act_sum {ι : Type*} (s : Finset ι)
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) (f : ι → (Fin 2 → ℂ) → ℂ) :
    su2Act g (∑ i ∈ s, f i) = ∑ i ∈ s, su2Act g (f i) := by
  funext z
  simp [su2Act]

private lemma mono_lin_comb (d : ℕ) (a b a' b' : ℂ) (k : Fin (d + 1)) (z : Fin 2 → ℂ) :
    (a * z 0 + b * z 1) ^ (d - k.val) * (a' * z 0 + b' * z 1) ^ k.val =
      ∑ r : Fin (d + 1),
        (∑ p ∈ Finset.range (d - k.val + 1), ∑ q ∈ Finset.range (k.val + 1),
          if p + q = r.val then
            (Nat.choose (d - k.val) p : ℂ) * a ^ (d - k.val - p) * b ^ p *
            ((Nat.choose k.val q : ℂ) * a' ^ (k.val - q) * b' ^ q)
          else 0) * mono d r z := by
  rw [add_comm (a * z 0), add_pow, add_comm (a' * z 0), add_pow, Finset.sum_mul]
  calc ∑ p ∈ Finset.range (d - k.val + 1),
        (b * z 1) ^ p * (a * z 0) ^ (d - k.val - p) * (Nat.choose (d - k.val) p : ℂ) *
        ∑ q ∈ Finset.range (k.val + 1),
          (b' * z 1) ^ q * (a' * z 0) ^ (k.val - q) * (Nat.choose k.val q : ℂ)
      = ∑ p ∈ Finset.range (d - k.val + 1), ∑ q ∈ Finset.range (k.val + 1),
          (Nat.choose (d - k.val) p : ℂ) * a ^ (d - k.val - p) * b ^ p *
          ((Nat.choose k.val q : ℂ) * a' ^ (k.val - q) * b' ^ q) *
          (z 0 ^ (d - (p + q)) * z 1 ^ (p + q)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.mem_range] at hp hq
          have hsub : d - k.val - p + (k.val - q) = d - (p + q) := by omega
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← hsub, pow_add, pow_add]
          ring
    _ = ∑ p ∈ Finset.range (d - k.val + 1), ∑ q ∈ Finset.range (k.val + 1),
          ∑ r : Fin (d + 1),
            (if p + q = r.val then
              (Nat.choose (d - k.val) p : ℂ) * a ^ (d - k.val - p) * b ^ p *
              ((Nat.choose k.val q : ℂ) * a' ^ (k.val - q) * b' ^ q)
            else 0) * mono d r z := by
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.mem_range] at hp hq
          let r0 : Fin (d + 1) := ⟨p + q, by omega⟩
          rw [Finset.sum_eq_single r0]
          · simp [r0, mono]
          · intro r _ hr
            have hne : p + q ≠ r.val := fun h => hr (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ r0) h
    _ = ∑ r : Fin (d + 1),
          (∑ p ∈ Finset.range (d - k.val + 1), ∑ q ∈ Finset.range (k.val + 1),
            if p + q = r.val then
              (Nat.choose (d - k.val) p : ℂ) * a ^ (d - k.val - p) * b ^ p *
              ((Nat.choose k.val q : ℂ) * a' ^ (k.val - q) * b' ^ q)
            else 0) * mono d r z := by
          have h1 : ∀ (f : ℕ → ℕ → Fin (d + 1) → ℂ),
              (∑ p ∈ Finset.range (d - k.val + 1), ∑ q ∈ Finset.range (k.val + 1),
                ∑ r : Fin (d + 1), f p q r) =
              ∑ r : Fin (d + 1), ∑ p ∈ Finset.range (d - k.val + 1),
                ∑ q ∈ Finset.range (k.val + 1), f p q r := by
            intro f
            calc ∑ p ∈ Finset.range (d - k.val + 1), ∑ q ∈ Finset.range (k.val + 1),
                    ∑ r : Fin (d + 1), f p q r
                = ∑ p ∈ Finset.range (d - k.val + 1), ∑ r : Fin (d + 1),
                    ∑ q ∈ Finset.range (k.val + 1), f p q r := by
                    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
              _ = ∑ r : Fin (d + 1), ∑ p ∈ Finset.range (d - k.val + 1),
                    ∑ q ∈ Finset.range (k.val + 1), f p q r := Finset.sum_comm
          rw [h1]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp_rw [Finset.sum_mul]

private lemma su2Act_diag_mono (d : ℕ) (θ : ℝ) (k : Fin (d + 1)) :
    su2Act (diagSU2 θ) (mono d k) =
      (Complex.exp (Complex.I * ((((d : ℤ) - 2 * (k.val : ℤ) : ℤ) : ℂ) * θ))) • mono d k := by
  funext z
  simp only [su2Act, diagSU2, mono, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Matrix.diagonal_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, add_zero, zero_add]
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  calc Complex.exp ((d - k.val : ℕ) * (Complex.I * θ)) * z 0 ^ (d - k.val) *
        (Complex.exp ((k.val : ℕ) * -(Complex.I * θ)) * z 1 ^ k.val)
      = Complex.exp ((d - k.val : ℕ) * (Complex.I * θ) + (k.val : ℕ) * -(Complex.I * θ)) *
        (z 0 ^ (d - k.val) * z 1 ^ k.val) := by rw [Complex.exp_add]; ring
    _ = Complex.exp (Complex.I * ((((d : ℤ) - 2 * (k.val : ℤ) : ℤ) : ℂ) * θ)) *
        (z 0 ^ (d - k.val) * z 1 ^ k.val) := by
        congr 2
        have hle : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
        push_cast [Nat.cast_sub hle]
        ring

private lemma weight_projection (d : ℕ) (W : Submodule ℂ ((Fin 2 → ℂ) → ℂ))
    (hinv : ∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ f ∈ W, su2Act g f ∈ W)
    (c : Fin (d + 1) → ℂ)
    (hmem : (∑ k : Fin (d + 1), c k • mono d k) ∈ W)
    (k₀ : Fin (d + 1)) (hc : c k₀ ≠ 0) :
    mono d k₀ ∈ W := by
  let t : ℝ := Real.pi / (d + 1 : ℝ)
  let lam : Fin (d + 1) → ℂ := fun k =>
    Complex.exp (Complex.I * ((((d : ℤ) - 2 * (k.val : ℤ) : ℤ) : ℂ) * t))
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    rw [Complex.exp_eq_exp_iff_exists_int] at hij
    rcases hij with ⟨m, hm⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hlin : (((d : ℤ) - 2 * (i.val : ℤ) : ℤ) : ℂ) * t =
        (((d : ℤ) - 2 * (j.val : ℤ) : ℤ) : ℂ) * t + (m : ℂ) * (2 * Real.pi) := by
      apply mul_left_cancel₀ hI
      calc Complex.I * ((((d : ℤ) - 2 * (i.val : ℤ) : ℤ) : ℂ) * t)
          = Complex.I * ((((d : ℤ) - 2 * (j.val : ℤ) : ℤ) : ℂ) * t) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = Complex.I * ((((d : ℤ) - 2 * (j.val : ℤ) : ℤ) : ℂ) * t +
            (m : ℂ) * (2 * Real.pi)) := by ring
    have hcast : (2 * (j.val : ℤ) - 2 * (i.val : ℤ) : ℂ) = (2 * m * (d + 1 : ℤ) : ℂ) := by
      have hd' : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
      have hlin' : (2 * (j.val : ℂ) - 2 * (i.val : ℂ)) * ((Real.pi : ℂ) / ((d : ℂ) + 1)) =
          (m : ℂ) * (2 * Real.pi) := by
        simp only [t, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
          Complex.ofReal_one] at hlin
        push_cast at hlin ⊢
        linear_combination hlin
      have hmul : (2 * (j.val : ℂ) - 2 * (i.val : ℂ)) * (Real.pi : ℂ) =
          (2 * m * ((d : ℂ) + 1)) * (Real.pi : ℂ) := by
        have hstep := congrArg (fun x : ℂ => x * ((d : ℂ) + 1)) hlin'
        calc (2 * (j.val : ℂ) - 2 * (i.val : ℂ)) * (Real.pi : ℂ)
            = (2 * (j.val : ℂ) - 2 * (i.val : ℂ)) * ((Real.pi : ℂ) / ((d : ℂ) + 1) * ((d : ℂ) + 1)) := by
                rw [div_mul_cancel₀ _ hd']
          _ = (2 * (j.val : ℂ) - 2 * (i.val : ℂ)) * ((Real.pi : ℂ) / ((d : ℂ) + 1)) * ((d : ℂ) + 1) := by
                ring
          _ = (m : ℂ) * (2 * Real.pi) * ((d : ℂ) + 1) := hstep
          _ = (2 * m * ((d : ℂ) + 1)) * (Real.pi : ℂ) := by ring
      have := mul_right_cancel₀ hpi hmul
      push_cast
      exact this
    have hint : (j.val : ℤ) - (i.val : ℤ) = m * (d + 1 : ℤ) := by
      have h2 : (2 * (j.val : ℤ) - 2 * (i.val : ℤ) : ℤ) = 2 * m * (d + 1 : ℤ) := by
        exact_mod_cast hcast
      linarith
    have hi : (i.val : ℤ) < (d : ℤ) + 1 := by exact_mod_cast i.isLt
    have hj : (j.val : ℤ) < (d : ℤ) + 1 := by exact_mod_cast j.isLt
    have hm0 : m = 0 := by nlinarith
    have : i.val = j.val := by nlinarith
    exact Fin.ext this
  let P : Polynomial ℂ := ∏ r ∈ Finset.univ.erase k₀, (Polynomial.X - Polynomial.C (lam r))
  have hsingle : (∑ k : Fin (d + 1), (P.eval (lam k)) • (c k • mono d k)) ∈ W := by
    have hP : ∑ k : Fin (d + 1), (P.eval (lam k)) • (c k • mono d k) =
        ∑ m ∈ Finset.range (P.natDegree + 1),
          P.coeff m • su2Act (diagSU2 (m * t)) (∑ k : Fin (d + 1), c k • mono d k) := by
      calc ∑ k : Fin (d + 1), (P.eval (lam k)) • (c k • mono d k)
          = ∑ k : Fin (d + 1), (∑ m ∈ Finset.range (P.natDegree + 1),
              P.coeff m * lam k ^ m) • (c k • mono d k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Polynomial.eval_eq_sum_range]
        _ = ∑ m ∈ Finset.range (P.natDegree + 1),
              ∑ k : Fin (d + 1), P.coeff m • (c k • (lam k ^ m • mono d k)) := by
              simp_rw [Finset.sum_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
              rw [mul_smul, smul_comm (c k)]
        _ = ∑ m ∈ Finset.range (P.natDegree + 1),
              P.coeff m • su2Act (diagSU2 (m * t)) (∑ k : Fin (d + 1), c k • mono d k) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [su2Act_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [su2Act_smul, su2Act_diag_mono]
              congr 2
              simp only [lam, ← Complex.exp_nat_mul]
              congr 1
              push_cast
              ring
    rw [hP]
    exact Submodule.sum_mem W fun m _ => W.smul_mem _ (hinv (diagSU2 (m * t)) _ hmem)
  have heq : (∑ k : Fin (d + 1), (P.eval (lam k)) • (c k • mono d k)) =
      (P.eval (lam k₀) * c k₀) • mono d k₀ := by
    rw [Finset.sum_eq_single k₀]
    · simp [mul_smul]
    · intro k _ hk
      have h0 : P.eval (lam k) = 0 := by
        simp only [P, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) ?_
        simp
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [heq] at hsingle
  have hPne : P.eval (lam k₀) ≠ 0 := by
    simp only [P, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact fun h => (Finset.mem_erase.mp hr).1 (hlam_inj h.symm)
  have hsmul := W.smul_mem (P.eval (lam k₀) * c k₀)⁻¹ hsingle
  rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hPne hc), one_smul] at hsmul
  exact hsmul

private lemma mono_mem_homog (d : ℕ) (k : Fin (d + 1)) : mono d k ∈ HomogPoly d :=
  Submodule.subset_span ⟨k, rfl⟩

private lemma exists_coeff_of_mem (d : ℕ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ HomogPoly d) :
    ∃ c : Fin (d + 1) → ℂ, f = ∑ k : Fin (d + 1), c k • mono d k := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    refine ⟨fun j => if j = k then 1 else 0, ?_⟩
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mono]
  | zero =>
    exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨cx, rfl⟩
    rcases ihy with ⟨cy, rfl⟩
    refine ⟨cx + cy, ?_⟩
    simp [← Finset.sum_add_distrib, add_smul]
  | smul a x _ ihx =>
    rcases ihx with ⟨cx, rfl⟩
    refine ⟨a • cx, ?_⟩
    simp [Finset.smul_sum, mul_smul]

theorem OMA.solution : type_of% @OMA.S_mo_200024.main := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · intro g f hf
    rcases exists_coeff_of_mem d hf with ⟨c, rfl⟩
    rw [su2Act_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [su2Act_smul]
    refine Submodule.smul_mem _ _ ?_
    have hexp : su2Act g (mono d k) =
        ∑ r : Fin (d + 1),
          (∑ p ∈ Finset.range (d - k.val + 1), ∑ q ∈ Finset.range (k.val + 1),
            if p + q = r.val then
              (Nat.choose (d - k.val) p : ℂ) * (g.1 0 0) ^ (d - k.val - p) * (g.1 1 0) ^ p *
              ((Nat.choose k.val q : ℂ) * (g.1 0 1) ^ (k.val - q) * (g.1 1 1) ^ q)
            else 0) • mono d r := by
      funext z
      simp only [su2Act, mono, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply]
      exact mono_lin_comb d (g.1 0 0) (g.1 1 0) (a' := g.1 0 1) (b' := g.1 1 1) k z
    rw [hexp]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (mono_mem_homog d r)
  · intro θ k
    exact su2Act_diag_mono d θ k
  · intro W hW hinv hne
    apply le_antisymm hW
    obtain ⟨f, hfW, hfne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rcases exists_coeff_of_mem d (hW hfW) with ⟨c, rfl⟩
    have hex : ∃ k₀ : Fin (d + 1), c k₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hfne
      simp [hall]
    rcases hex with ⟨k₀, hck₀⟩
    have hmk₀ : mono d k₀ ∈ W := weight_projection d W hinv c hfW k₀ hck₀
    have hrot_coeff : su2Act rotSU2 (mono d k₀) =
        ∑ r : Fin (d + 1),
          (∑ p ∈ Finset.range (d - k₀.val + 1), ∑ q ∈ Finset.range (k₀.val + 1),
            if p + q = r.val then
              (Nat.choose (d - k₀.val) p : ℂ) * (rotSU2.1 0 0) ^ (d - k₀.val - p) * (rotSU2.1 1 0) ^ p *
              ((Nat.choose k₀.val q : ℂ) * (rotSU2.1 0 1) ^ (k₀.val - q) * (rotSU2.1 1 1) ^ q)
            else 0) • mono d r := by
      funext z
      simp only [su2Act, mono, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact mono_lin_comb d (rotSU2.1 0 0) (rotSU2.1 1 0) (a' := rotSU2.1 0 1) (b' := rotSU2.1 1 1) k₀ z
    have hrot_mem := hinv rotSU2 (mono d k₀) hmk₀
    rw [hrot_coeff] at hrot_mem
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hm0 : mono d 0 ∈ W := by
      refine weight_projection d W hinv _ hrot_mem 0 ?_
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [rotSU2, hsqrt_ne]
        · intro q _ hq
          exact if_neg (by simp [Fin.val_zero]; omega)
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ => ?_
        exact if_neg (by simp [Fin.val_zero]; omega)
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
    -- Now apply rotSU2 to mono d 0 to get every mono d r in W
    have hrot0_mem := hinv rotSU2 (mono d 0) hm0
    have hrot0_eq : su2Act rotSU2 (mono d 0) =
        ∑ r : Fin (d + 1),
          ((Nat.choose d r.val : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ d) • mono d r := by
      funext z
      simp only [su2Act, rotSU2, mono, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Fin.val_zero, Nat.sub_zero, pow_zero, mul_one]
      rw [add_comm ((Real.sqrt 2 : ℂ)⁻¹ * z 0), add_pow]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hle : r.val ≤ d := Nat.lt_succ_iff.mp r.isLt
      rw [mul_pow, mul_pow]
      calc ((Real.sqrt 2 : ℂ)⁻¹) ^ r.val * z 1 ^ r.val *
            (((Real.sqrt 2 : ℂ)⁻¹) ^ (d - r.val) * z 0 ^ (d - r.val)) * (Nat.choose d r.val : ℂ)
          = (Nat.choose d r.val : ℂ) *
            (((Real.sqrt 2 : ℂ)⁻¹) ^ r.val * ((Real.sqrt 2 : ℂ)⁻¹) ^ (d - r.val)) *
            (z 0 ^ (d - r.val) * z 1 ^ r.val) := by ring
        _ = (Nat.choose d r.val : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ d *
            (z 0 ^ (d - r.val) * z 1 ^ r.val) := by
            rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hrot0_eq] at hrot0_mem
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    refine weight_projection d W hinv _ hrot0_mem r ?_
    have hc_ne : (Nat.choose d r.val : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp r.isLt)).ne'
    exact mul_ne_zero hc_ne (pow_ne_zero _ (inv_ne_zero hsqrt_ne))
