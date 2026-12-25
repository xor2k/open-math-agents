import OMAStatements.S_mo_467554

open OMA.S_mo_467554

private theorem val_zpow_norm (u : ℂˣ) (m : ℤ) :
    ‖((u ^ m : ℂˣ) : ℂ)‖ = ‖(u : ℂ)‖ ^ m := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow]

private theorem val_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℂˣ) :
    ((Finset.prod s f : ℂˣ) : ℂ) = Finset.prod s (fun i => (f i : ℂ)) :=
  map_prod (Units.coeHom ℂ) f s

private theorem val_prod_norm {ι : Type*} (s : Finset ι) (f : ι → ℂˣ) :
    ‖((Finset.prod s f : ℂˣ) : ℂ)‖ = Finset.prod s (fun i => ‖(f i : ℂ)‖) := by
  rw [val_prod_eq, norm_prod]

private theorem part1 (n k : ℕ) (E : Matrix (Fin k) (Fin n) ℤ) :
    (∀ x ∈ unitTorus n, monomialMap E x ∈ unitTorus k) ∧
    (∀ x : AlgTorus n, radialHomotopy n 0 x = x) ∧
    (∀ x : AlgTorus n, radialHomotopy n 1 x ∈ unitTorus n) ∧
    (∀ s : ℝ, ∀ x ∈ unitTorus n, radialHomotopy n s x = x) ∧
    (∀ s : ℝ, ∀ x : AlgTorus n,
      monomialMap E (radialHomotopy n s x) = radialHomotopy k s (monomialMap E x)) ∧
    (∀ y ∈ unitTorus k, ∀ s : ℝ, ∀ x : AlgTorus n,
      monomialMap E x = y → monomialMap E (radialHomotopy n s x) = y) := by
  have h1 : ∀ x ∈ unitTorus n, monomialMap E x ∈ unitTorus k := by
    intro x hx i
    change ‖((Finset.prod Finset.univ (fun j => x j ^ E i j) : ℂˣ) : ℂ)‖ = 1
    rw [val_prod_norm]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [val_zpow_norm, hx j, one_zpow]
  have h2 : ∀ x : AlgTorus n, radialHomotopy n 0 x = x := by
    intro x
    funext j
    apply Units.ext
    simp [radialHomotopy, radialFactor]
  have h3 : ∀ x : AlgTorus n, radialHomotopy n 1 x ∈ unitTorus n := by
    intro x j
    have hpos : 0 < ‖(x j : ℂ)‖ := norm_pos_iff.mpr (x j).ne_zero
    simp only [radialHomotopy, radialFactor, Units.val_mul, Units.val_mk0, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg_one]
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact inv_mul_cancel₀ hpos.ne'
  have h4 : ∀ s : ℝ, ∀ x ∈ unitTorus n, radialHomotopy n s x = x := by
    intro s x hx
    funext j
    apply Units.ext
    simp [radialHomotopy, radialFactor, hx j]
  have h5 : ∀ s : ℝ, ∀ x : AlgTorus n,
      monomialMap E (radialHomotopy n s x) = radialHomotopy k s (monomialMap E x) := by
    intro s x
    funext i
    apply Units.ext
    simp only [monomialMap, radialHomotopy, mul_zpow, Finset.prod_mul_distrib, Units.val_mul]
    congr 1
    rw [val_prod_eq]
    simp only [Units.val_zpow_eq_zpow_val, radialFactor, Units.val_mk0]
    have hprod_cast : Finset.prod Finset.univ
        (fun j : Fin n => (((‖(x j : ℂ)‖ ^ (-s) : ℝ) : ℂ) ^ E i j)) =
        ((Finset.prod Finset.univ (fun j : Fin n => (‖(x j : ℂ)‖ ^ (-s)) ^ E i j) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hprod_cast]
    congr 1
    have hnorm : ‖((Finset.prod Finset.univ (fun j : Fin n => x j ^ E i j) : ℂˣ) : ℂ)‖ =
        Finset.prod Finset.univ (fun j : Fin n => ‖(x j : ℂ)‖ ^ E i j) := by
      rw [val_prod_norm]
      refine Finset.prod_congr rfl fun j _ => val_zpow_norm (x j) (E i j)
    rw [hnorm]
    have hpos_j : ∀ j : Fin n, 0 ≤ ‖(x j : ℂ)‖ ^ E i j :=
      fun j => zpow_nonneg (norm_nonneg _) _
    rw [← Real.finsetProd_rpow Finset.univ _ (fun j _ => hpos_j j) (-s)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hxj : 0 < ‖(x j : ℂ)‖ := norm_pos_iff.mpr (x j).ne_zero
    rw [← Real.rpow_intCast (‖(x j : ℂ)‖ ^ (-s)) (E i j),
      ← Real.rpow_intCast ‖(x j : ℂ)‖ (E i j),
      ← Real.rpow_mul hxj.le, ← Real.rpow_mul hxj.le, mul_comm]
  have h6 : ∀ y ∈ unitTorus k, ∀ s : ℝ, ∀ x : AlgTorus n,
      monomialMap E x = y → monomialMap E (radialHomotopy n s x) = y := by
    intro y hy s x hxy
    rw [h5 s x, hxy]
    have h4k : ∀ s' : ℝ, ∀ z ∈ unitTorus k, radialHomotopy k s' z = z := by
      intro s' z hz
      funext j
      apply Units.ext
      simp [radialHomotopy, radialFactor, hz j]
    exact h4k s y hy
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem cuspLift_iter (θ : ℝ) :
    ∀ (m : ℕ) (p : ℂ × ℂ), (cuspLift θ)^[m] p = cuspLift ((m : ℝ) * θ) p
  | 0, p => by simp [cuspLift]
  | m + 1, p => by
    rw [Function.iterate_succ_apply', cuspLift_iter θ m p]
    simp only [cuspLift, Prod.mk.injEq]
    constructor
    · rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring

private theorem part2 :
    (∀ (θ : ℝ) (p : ℂ × ℂ),
      p ∈ cuspFiber 1 → cuspLift θ p ∈ cuspFiber (Complex.exp (Complex.I * (θ : ℂ)))) ∧
    (∀ p : ℂ × ℂ, cuspLift 0 p = p) ∧
    (∀ (θ₁ θ₂ : ℝ) (p : ℂ × ℂ), cuspLift (θ₁ + θ₂) p = cuspLift θ₁ (cuspLift θ₂ p)) ∧
    (∀ p : ℂ × ℂ, p ∈ cuspFiber 1 → cuspLift (2 * Real.pi) p ∈ cuspFiber 1) ∧
    (∀ p : ℂ × ℂ, (cuspLift (2 * Real.pi))^[6] p = p) ∧
    (∀ m : ℕ, 1 ≤ m → m < 6 → (cuspLift (2 * Real.pi))^[m] ≠ id) ∧
    (∀ z : ℝ, 0 < z →
      6 * z * deriv (fun t : ℝ => t ^ (-(1 : ℝ) / 6)) z + z ^ (-(1 : ℝ) / 6) = 0) ∧
    (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) / 3)) /
        Complex.exp (Complex.I * (Real.pi : ℂ)) =
      Complex.exp (-Complex.I * ((Real.pi : ℂ) / 3))) ∧
    (Complex.exp (-Complex.I * ((Real.pi : ℂ) / 3)) ≠ 1) ∧
    monodromyMatrix.det = 1 ∧
    monodromyMatrix.trace = 1 ∧
    monodromyMatrix ^ 6 = 1 ∧
    (∀ m : ℕ, 1 ≤ m → m < 6 → monodromyMatrix ^ m ≠ 1) ∧
    (¬ ∃ (g : GL (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ),
      isPermutationMatrix P ∧
      (g.val : Matrix (Fin 2) (Fin 2) ℂ) * P * ((g⁻¹).val : Matrix (Fin 2) (Fin 2) ℂ) =
        monodromyMatrix.map (Int.castRingHom ℂ)) ∧
    (zeta6 * 1 =
        (monodromyMatrix 0 0 : ℂ) * 1 + (monodromyMatrix 1 0 : ℂ) * zeta6 ∧
     zeta6 * zeta6 =
        (monodromyMatrix 0 1 : ℂ) * 1 + (monodromyMatrix 1 1 : ℂ) * zeta6) := by
  have hc1 : ∀ (θ : ℝ) (p : ℂ × ℂ),
      p ∈ cuspFiber 1 → cuspLift θ p ∈ cuspFiber (Complex.exp (Complex.I * (θ : ℂ))) := by
    intro θ p hp
    change (Complex.exp (Complex.I * ((θ : ℂ) / 2)) * p.2) ^ 2 =
      (Complex.exp (Complex.I * ((θ : ℂ) / 3)) * p.1) ^ 3 + Complex.exp (Complex.I * (θ : ℂ))
    have hp' : p.2 ^ 2 = p.1 ^ 3 + 1 := hp
    have h2 : Complex.exp (Complex.I * ((θ : ℂ) / 2)) ^ 2 = Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have h3 : Complex.exp (Complex.I * ((θ : ℂ) / 3)) ^ 3 = Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [mul_pow, mul_pow, h2, h3, hp']
    ring
  have hc2 : ∀ p : ℂ × ℂ, cuspLift 0 p = p := by
    intro p
    simp [cuspLift]
  have hc3 : ∀ (θ₁ θ₂ : ℝ) (p : ℂ × ℂ), cuspLift (θ₁ + θ₂) p = cuspLift θ₁ (cuspLift θ₂ p) := by
    intro θ₁ θ₂ p
    simp only [cuspLift, Prod.mk.injEq]
    constructor
    · rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  have hc4 : ∀ p : ℂ × ℂ, p ∈ cuspFiber 1 → cuspLift (2 * Real.pi) p ∈ cuspFiber 1 := by
    intro p hp
    have h := hc1 (2 * Real.pi) p hp
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I]
    rwa [hexp] at h
  have hc5 : ∀ p : ℂ × ℂ, (cuspLift (2 * Real.pi))^[6] p = p := by
    intro p
    rw [cuspLift_iter]
    simp only [cuspLift, Nat.cast_ofNat]
    have h1 : Complex.exp (Complex.I * (((6 * (2 * Real.pi) : ℝ) : ℂ) / 3)) = 1 := by
      have : Complex.I * (((6 * (2 * Real.pi) : ℝ) : ℂ) / 3) =
          (2 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have h2 : Complex.exp (Complex.I * (((6 * (2 * Real.pi) : ℝ) : ℂ) / 2)) = 1 := by
      have : Complex.I * (((6 * (2 * Real.pi) : ℝ) : ℂ) / 2) =
          (3 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1, h2, one_mul, one_mul]
  have hc6 : ∀ m : ℕ, 1 ≤ m → m < 6 → (cuspLift (2 * Real.pi))^[m] ≠ id := by
    intro m hm1 hm6 hid
    have h11 : (cuspLift (2 * Real.pi))^[m] (1, 1) = (1, 1) := congrFun hid (1, 1)
    rw [cuspLift_iter] at h11
    simp only [cuspLift, mul_one, Prod.mk.injEq] at h11
    rcases h11 with ⟨he1, he2⟩
    rw [Complex.exp_eq_one_iff] at he1 he2
    rcases he1 with ⟨k1, hk1⟩
    rcases he2 with ⟨k2, hk2⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hm3 : (m : ℤ) = 3 * k1 := by
      have hC : ((m : ℤ) : ℂ) = ((3 * k1 : ℤ) : ℂ) := by
        have hmul : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero hpi hI
        apply mul_right_cancel₀ hmul
        push_cast at hk1 ⊢
        linear_combination (3 / 2 : ℂ) * hk1
      exact_mod_cast hC
    have hm2 : (m : ℤ) = 2 * k2 := by
      have hC : ((m : ℤ) : ℂ) = ((2 * k2 : ℤ) : ℂ) := by
        have hmul : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero hpi hI
        apply mul_right_cancel₀ hmul
        push_cast at hk2 ⊢
        linear_combination hk2
      exact_mod_cast hC
    omega
  have hc7 : ∀ z : ℝ, 0 < z →
      6 * z * deriv (fun t : ℝ => t ^ (-(1 : ℝ) / 6)) z + z ^ (-(1 : ℝ) / 6) = 0 := by
    intro z hz
    have hd : HasDerivAt (fun t : ℝ => t ^ (-(1 : ℝ) / 6))
        ((-(1 : ℝ) / 6) * z ^ (-(1 : ℝ) / 6 - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz.ne')
    rw [hd.deriv]
    have hpow : z * z ^ (-(1 : ℝ) / 6 - 1) = z ^ (-(1 : ℝ) / 6) := by
      calc
        z * z ^ (-(1 : ℝ) / 6 - 1) = z ^ (1 : ℝ) * z ^ (-(1 : ℝ) / 6 - 1) := by
          rw [Real.rpow_one]
        _ = z ^ ((1 : ℝ) + (-(1 : ℝ) / 6 - 1)) := (Real.rpow_add hz _ _).symm
        _ = z ^ (-(1 : ℝ) / 6) := by congr 1; ring
    linear_combination -hpow
  have hc8 : Complex.exp (Complex.I * (2 * (Real.pi : ℂ) / 3)) /
      Complex.exp (Complex.I * (Real.pi : ℂ)) =
      Complex.exp (-Complex.I * ((Real.pi : ℂ) / 3)) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  have hc9 : Complex.exp (-Complex.I * ((Real.pi : ℂ) / 3)) ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hmul : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero hpi hI
    have h6k : ((6 * k : ℤ) : ℂ) = (-1 : ℤ) := by
      apply mul_right_cancel₀ hmul
      push_cast at hk ⊢
      linear_combination -3 * hk
    have h6kZ : (6 * k : ℤ) = -1 := by exact_mod_cast h6k
    omega
  have hc10 : monodromyMatrix.det = 1 := by
    simp [monodromyMatrix, Matrix.det_fin_two]
  have hc11 : monodromyMatrix.trace = 1 := by
    simp [monodromyMatrix, Matrix.trace_fin_two]
  have hc12 : monodromyMatrix ^ 6 = 1 := by decide
  have hc13 : ∀ m : ℕ, 1 ≤ m → m < 6 → monodromyMatrix ^ m ≠ 1 := by
    intro m hm1 hm6
    interval_cases m <;> decide
  have hc14 : ¬ ∃ (g : GL (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ),
      isPermutationMatrix P ∧
      (g.val : Matrix (Fin 2) (Fin 2) ℂ) * P * ((g⁻¹).val : Matrix (Fin 2) (Fin 2) ℂ) =
        monodromyMatrix.map (Int.castRingHom ℂ) := by
    rintro ⟨g, P, ⟨σ, hP⟩, hconj⟩
    have htr_lhs : ((g.val : Matrix (Fin 2) (Fin 2) ℂ) * P * ((g⁻¹).val : Matrix (Fin 2) (Fin 2) ℂ)).trace =
        P.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hinv : ((g⁻¹).val : Matrix (Fin 2) (Fin 2) ℂ) * (g.val : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        exact_mod_cast g.inv_mul
      rw [hinv, one_mul]
    have htr_rhs : (monodromyMatrix.map (Int.castRingHom ℂ)).trace = (1 : ℂ) := by
      simp [monodromyMatrix, Matrix.trace_fin_two]
    have htrP : P.trace = (1 : ℂ) := by
      rw [← htr_lhs, hconj, htr_rhs]
    have htr_eq : P.trace = (if σ 0 = 0 then (1 : ℂ) else 0) + (if σ 1 = 1 then (1 : ℂ) else 0) := by
      rw [Matrix.trace_fin_two, hP 0 0, hP 1 1]
    have hcase : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 := by
      have h0_cases : σ 0 = 0 ∨ σ 0 = 1 := by
        have : (σ 0).val < 2 := (σ 0).isLt
        omega
      have h1_cases : σ 1 = 0 ∨ σ 1 = 1 := by
        have : (σ 1).val < 2 := (σ 1).isLt
        omega
      rcases h0_cases with h0 | h0 <;> rcases h1_cases with h1 | h1
      · exact False.elim (by have := σ.injective (h0.trans h1.symm); exact absurd this (by decide))
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · exact False.elim (by have := σ.injective (h0.trans h1.symm); exact absurd this (by decide))
    rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [htr_eq, h0, h1] at htrP
      norm_num at htrP
    · rw [htr_eq, h0, h1] at htrP
      norm_num at htrP
  have hc15 : zeta6 * 1 =
        (monodromyMatrix 0 0 : ℂ) * 1 + (monodromyMatrix 1 0 : ℂ) * zeta6 ∧
      zeta6 * zeta6 =
        (monodromyMatrix 0 1 : ℂ) * 1 + (monodromyMatrix 1 1 : ℂ) * zeta6 := by
    constructor
    · simp [monodromyMatrix]
    · simp only [monodromyMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul]
      have hz_val : zeta6 = (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
        unfold zeta6
        have harg : Complex.I * ((Real.pi : ℂ) / 3) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_three, Real.sin_pi_div_three]
        push_cast
        ring
      rw [hz_val]
      have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      ring_nf
      rw [hsq3, hI2]
      ring
  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15⟩

theorem OMA.solution : type_of% @OMA.S_mo_467554.main :=
  ⟨part1, part2⟩
