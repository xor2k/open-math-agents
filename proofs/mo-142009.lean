import OMAStatements.S_mo_142009

namespace OMA.Mo142009
open MvPolynomial
open OMA.S_mo_142009 (R jac)

private def generators (b : Fin 5 → ℕ) : Set R :=
  {p | ∃ i : Fin 5, b i ≠ 0 ∧ p = X i ^ b i}

private noncomputable def box (b : Fin 5 → ℕ) : Ideal R :=
  Ideal.span (generators b)

private theorem power_mem (b : Fin 5 → ℕ) (i : Fin 5) (hi : b i ≠ 0) :
    (X i : R) ^ b i ∈ box b :=
  Ideal.subset_span ⟨i, hi, rfl⟩

private theorem mem_box {b : Fin 5 → ℕ} {f : R} :
    f ∈ box b ↔ ∀ d : Fin 5 →₀ ℕ, (∀ i, b i ≠ 0 → d i < b i) → coeff d f = 0 := by
  classical
  have heq : generators b = (fun d => monomial d (1 : ℂ)) ''
      {d | ∃ i : Fin 5, b i ≠ 0 ∧ d = Finsupp.single i (b i)} := by
    ext p
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, (X_pow_eq_monomial).symm⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, X_pow_eq_monomial.symm⟩
  rw [box, heq, mem_ideal_span_monomial_image]
  constructor
  · intro h d hd
    by_contra hn
    obtain ⟨_, ⟨i, hi, rfl⟩, hle⟩ := h d (mem_support_iff.mpr hn)
    exact (not_le_of_gt (hd i hi)) (Finsupp.single_le_iff.mp hle)
  · intro h d hd
    by_contra hn
    apply mem_support_iff.mp hd
    apply h d
    intro i hi
    exact lt_of_not_ge (fun hle => hn ⟨_, ⟨i, hi, rfl⟩, Finsupp.single_le_iff.mpr hle⟩)

private theorem box_update (b : Fin 5 → ℕ) (j : Fin 5) (hj : b j = 0) :
    box b ⊔ Ideal.span {X j} = box (Function.update b j 1) := by
  refine le_antisymm (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_))
    (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, hi, rfl⟩
    have hij : i ≠ j := by rintro rfl; exact hi hj
    simpa [Function.update_of_ne hij] using
      power_mem (Function.update b j 1) i (by simpa [Function.update_of_ne hij] using hi)
  · intro p hp
    have hp' : p = X j := hp
    subst p
    simpa using power_mem (Function.update b j 1) j (by simp)
  · rintro _ ⟨i, hi, rfl⟩
    by_cases hij : i = j
    · subst i
      simpa using (Ideal.mem_sup_right (S := box b)
        (Ideal.subset_span (Set.mem_singleton (X j : R))))
    · simp only [Function.update_of_ne hij] at hi ⊢
      exact Ideal.mem_sup_left (power_mem b i hi)

private theorem shift_coeff (d : Fin 5 →₀ ℕ) (i : Fin 5) (f : R) :
    coeff (d + Finsupp.single i 1) (f * X i) = coeff d f := by
  rw [coeff_mul_X]

private theorem shift_apply (d : Fin 5 →₀ ℕ) (i j : Fin 5) :
    (d + Finsupp.single i 1 : Fin 5 →₀ ℕ) j = d j + if i = j then 1 else 0 := by
  simp [Finsupp.single_apply]

private theorem regular {b : Fin 5 → ℕ} {j : Fin 5} (hj : b j = 0) {f : R}
    (hf : f * X j ∈ box b) : f ∈ box b := by
  refine mem_box.mpr fun d hd => ?_
  rw [← shift_coeff d j f]
  refine mem_box.mp hf _ fun i hi => ?_
  have hji : j ≠ i := by rintro rfl; exact hi hj
  simpa [shift_apply, hji] using hd i hi

private theorem socle (b : Fin 5 → ℕ) (hb : ∀ i, b i ≠ 0) :
    ∃ s : R, s ∉ box b ∧ ∀ f : R, (∀ i, f * X i ∈ box b) ↔
      ∃ c : ℂ, f - c • s ∈ box b := by
  classical
  let t : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => b i - 1)
  have ht (i : Fin 5) : t i = b i - 1 :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i => b i - 1)) i
  have hlow (i : Fin 5) : t i < b i := by
    rw [ht]
    have := hb i
    omega
  let s : R := monomial t 1
  refine ⟨s, ?_, ?_⟩
  · intro hs
    have hc := mem_box.mp hs t (fun i _ => hlow i)
    simp [s] at hc
  · intro f
    constructor
    · intro hf
      refine ⟨coeff t f, mem_box.mpr fun d hd => ?_⟩
      by_cases hdt : d = t
      · subst d
        simp [s, coeff_sub, coeff_smul]
      · have hzero : coeff d f = 0 := by
          obtain ⟨i, hi⟩ : ∃ i, d i ≠ t i := by
            by_contra! h
            exact hdt (Finsupp.ext h)
          rw [← shift_coeff d i f]
          refine mem_box.mp (hf i) _ fun j _ => ?_
          have hlt := hd j (hb j)
          by_cases hij : i = j
          · subst j
            rw [ht] at hi
            rw [shift_apply, if_pos rfl]
            omega
          · simpa [shift_apply, hij] using hlt
        simp [s, coeff_sub, coeff_smul, coeff_monomial, Ne.symm hdt, hzero]
    · rintro ⟨c, hc⟩ i
      have hsX : s * X i ∈ box b := by
        have hti : (t + Finsupp.single i 1 : Fin 5 →₀ ℕ) i = b i := by
          rw [shift_apply, ht, if_pos rfl]
          have := hb i
          omega
        refine mem_box.mpr fun d hd => ?_
        have hne : t + Finsupp.single i 1 ≠ d := by
          intro h
          have := hd i (hb i)
          rw [← h, hti] at this
          exact (lt_irrefl _) this
        simp [s, X, monomial_mul, coeff_monomial, hne]
      have hcs : c • (s * X i) ∈ box b := by
        rw [smul_eq_C_mul]
        exact (box b).mul_mem_left _ hsX
      have h := (box b).add_mem ((box b).mul_mem_right (X i) hc) hcs
      simpa [sub_mul, smul_mul_assoc] using h

private def base (i : Fin 5) : ℕ := if i.val < 3 then 4 else 0

private noncomputable def fermat : R := X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 5

private theorem derivative (i j : Fin 5) :
    pderiv i ((X j : R) ^ 5) = if i = j then C 5 * X j ^ 4 else 0 := by
  rw [Derivation.leibniz_pow]
  by_cases h : i = j
  · subst j
    simp [nsmul_eq_mul]
    exact (map_ofNat (C : ℂ →+* R) 5).symm
  · simp [pderiv_X_of_ne (Ne.symm h), h]

private theorem jac_eq : jac fermat = box base := by
  have hpow (i : Fin 5) (hi : i.val < 3) : (X i : R) ^ 4 ∈ box base := by
    simpa [base, hi] using power_mem base i (by simp [base, hi])
  have hd (i : Fin 5) :
      pderiv i fermat = if i.val < 3 then C 5 * X i ^ 4 else 0 := by
    simp only [fermat, map_add, derivative]
    fin_cases i <;> norm_num [Fin.ext_iff] <;> rfl
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro p (rfl | ⟨i, rfl⟩)
    · have h (i : Fin 5) (hi : i.val < 3) : (X i : R) ^ 5 ∈ box base := by
        rw [pow_succ]
        exact (box base).mul_mem_right _ (hpow i hi)
      exact (box base).add_mem ((box base).add_mem (h 0 (by decide)) (h 1 (by decide)))
        (h 2 (by decide))
    · change pderiv i fermat ∈ box base
      rw [hd]
      split_ifs with hi
      · exact (box base).mul_mem_left _ (hpow i hi)
      · exact (box base).zero_mem
  · rintro p ⟨i, hi, rfl⟩
    have hi' : i.val < 3 := by
      by_contra h
      exact hi (by simp [base, h])
    have hm : pderiv i fermat ∈ jac fermat := Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    rw [hd, if_pos hi'] at hm
    have h := (jac fermat).mul_mem_left (C ((5 : ℂ)⁻¹)) hm
    rw [← mul_assoc, ← map_mul] at h
    norm_num at h
    simpa [base, hi'] using h

private theorem zero_set (a : Fin 5 → ℂ) :
    (∀ f ∈ jac fermat, eval a f = 0) ↔ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
  rw [jac_eq]
  constructor
  · intro h
    have hz (i : Fin 5) (hi : i.val < 3) : a i = 0 := by
      have hm := h _ (power_mem base i (by simp [base, hi]))
      have hp : a i ^ 4 = 0 := by simpa [base, hi, eval_X] using hm
      exact eq_zero_of_pow_eq_zero hp
    exact ⟨hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)⟩
  · rintro ⟨h0, h1, h2⟩
    have hle : box base ≤ RingHom.ker (eval a) := by
      refine Ideal.span_le.mpr ?_
      rintro p ⟨i, hi, rfl⟩
      change eval a (X i ^ base i) = 0
      rw [map_pow, eval_X]
      fin_cases i <;> (try contradiction)
      · change a 0 ^ 4 = 0
        simp [h0]
      · change a 1 ^ 4 = 0
        simp [h1]
      · change a 2 ^ 4 = 0
        simp [h2]
    intro f hf
    exact hle hf

end OMA.Mo142009

open MvPolynomial OMA.Mo142009 in
open OMA.S_mo_142009 (R) in
theorem OMA.solution : type_of% @OMA.S_mo_142009.main := by
  refine ⟨fermat, ?_, ?_, zero_set, ?_⟩
  · intro h
    have he := congrArg (eval (fun _ : Fin 5 => (1 : ℂ))) h
    norm_num [fermat, eval_X] at he
  · exact ((isHomogeneous_X_pow (R := ℂ) (0 : Fin 5) 5).add
      (isHomogeneous_X_pow (R := ℂ) 1 5)).add (isHomogeneous_X_pow (R := ℂ) 2 5)
  · dsimp only
    rw [jac_eq, box_update base 3 (by decide),
      box_update (Function.update base 3 1) 4 (by decide)]
    let b := Function.update (Function.update base 3 1) 4 1
    have hb (i : Fin 5) : b i ≠ 0 := by
      fin_cases i <;> decide
    refine ⟨fun f => regular (j := 3) (by decide),
      fun f => regular (j := 4) (by decide), ?_, socle b hb⟩
    intro i
    have hm := power_mem b i (hb i)
    have h (j : Fin 5) : b j = 4 ∨ b j = 1 := by
      fin_cases j <;> decide
    rcases h i with hi | hi
    · simpa [hi] using hm
    · have hX : (X i : R) ∈ box b := by simpa [hi] using hm
      exact (box b).pow_mem_of_mem hX 4 (by decide)
