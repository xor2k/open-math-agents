import OMAStatements.S_mo_345656
import Mathlib

namespace OMA.HeckeAux

open OMA.S_mo_345656

private theorem positive (g gi : Matrix (Fin 2) (Fin 2) ℚ)
    (_hg : g * gi = 1) (hi : gi * g = 1) : IsCommensurableSL2Z g gi := by
  classical
  let M := g.den * gi.den
  let : NeZero M := ⟨mul_ne_zero g.den_ne_zero gi.den_ne_zero⟩
  let ρ := Fintype.equivFin (Matrix (Fin 2) (Fin 2) (ZMod M))
  let f : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  let Z : {h : Matrix (Fin 2) (Fin 2) ℚ // IsSL2Z h} → Matrix (Fin 2) (Fin 2) ℤ :=
    fun h => h.property.1.choose
  have hZ (a : {h : Matrix (Fin 2) (Fin 2) ℚ // IsSL2Z h}) : f (Z a) = a.val :=
    Matrix.ext a.property.1.choose_spec
  refine ⟨_, fun a => ρ ((Z a).map fun x => (x : ZMod M)), ?_⟩
  intro a b hab
  have hd i j : (M : ℤ) ∣ Z b i j - Z a i j := by
    have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod M) => A i j) (ρ.injective hab)
    exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ M).mp hh)
  choose D hD using hd
  let d : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of D
  have hdiff : b.val - a.val = (M : ℚ) • f d := by
    ext i j
    rw [← hZ a, ← hZ b]
    change (↑(Z b i j) : ℚ) - ↑(Z a i j) = (M : ℚ) * ↑(D i j)
    exact_mod_cast hD i j
  have ha : a.val.det = 1 := by simpa [Matrix.det_fin_two, det2] using a.property.2
  have hb : b.val.det = 1 := by simpa [Matrix.det_fin_two, det2] using b.property.2
  have haa : a.val * a.val.adjugate = 1 := by simp [Matrix.mul_adjugate, ha]
  have haa' : a.val.adjugate * a.val = 1 := by simp [Matrix.adjugate_mul, ha]
  have hadj : f (Z a).adjugate = a.val.adjugate := by
    rw [← hZ a]
    exact (Int.castRingHom ℚ).map_adjugate _
  let c := a.val.adjugate * b.val
  have hac : a.val * c = b.val := by simp [c, ← mul_assoc, haa]
  have hc : c.det = 1 := by
    have h := congrArg Matrix.det hac
    simpa [Matrix.det_mul, ha, hb] using h
  have hcd : c = 1 + (M : ℚ) • (a.val.adjugate * f d) := by
    have h := congrArg (fun x => a.val.adjugate * x) hdiff
    change a.val.adjugate * (b.val - a.val) = _ at h
    rw [mul_sub, haa', mul_smul_comm] at h
    exact sub_eq_iff_eq_add'.mp h
  have hclear (x : Matrix (Fin 2) (Fin 2) ℚ) :
      (x.den : ℚ) • x = f x.num := by
    have hn : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => (x.den : ℚ) • A)
      x.inv_denom_smul_num
    change (x.den : ℚ) • x = x.num.map Int.cast
    simpa only [smul_smul, mul_inv_cancel₀ hn, one_smul] using h.symm
  have hconj : gi * c * g = f (1 + gi.num * ((Z a).adjugate * d) * g.num) := by
    rw [hcd, map_add, map_one, map_mul, map_mul, map_mul, hadj,
      ← hclear gi, ← hclear g, mul_add, add_mul, mul_one, hi]
    congr 1
    unfold M
    push_cast
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  refine ⟨c, ⟨⟨(Z a).adjugate * Z b, ?_⟩, ?_⟩, hac, ⟨⟨1 + gi.num * ((Z a).adjugate * d) * g.num, ?_⟩, ?_⟩⟩
  · have h : f ((Z a).adjugate * Z b) = c := by rw [map_mul, hadj, hZ]
    exact fun i j => congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A i j) h
  · simpa [Matrix.det_fin_two, det2] using hc
  · exact fun i j => congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A i j) hconj.symm
  · unfold det2
    rw [← Matrix.det_fin_two, Matrix.det_mul, Matrix.det_mul, hc, mul_one,
      ← Matrix.det_mul, hi, Matrix.det_one]

private def upper {K : Type*} [Field K] (x : K) : Matrix (Fin 2) (Fin 2) K :=
  fun i j => if i = 0 ∧ j = 1 then x else if i = j then 1 else 0

private def lower {R : Type*} [Ring R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; x, 1]

private theorem lower_mul {K : Type*} [Field K] (x y : K) :
    lower x * lower y = lower (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two]

private theorem negative {K : Type} [Field K] (α : K)
    (hirr : ∀ m : ℤ, m ≠ 0 → ∀ k : ℤ, (m : K) * α ≠ (k : K)) :
    det2 (upper α) = 1 ∧ upper α * upper (-α) = 1 ∧ upper (-α) * upper α = 1 ∧
      ¬ IsCommensurableSL2Z (upper α) (upper (-α)) := by
  have hmul (x y : K) : upper x * upper y = upper (x + y) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hu : upper (0 : K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper]
  refine ⟨by simp [det2, upper], by rw [hmul, add_neg_cancel, hu],
    by rw [hmul, neg_add_cancel, hu], ?_⟩
  rintro ⟨N, φ, hφ⟩
  let L (n : ℤ) : {h : Matrix (Fin 2) (Fin 2) K // IsSL2Z h} :=
    ⟨lower (n : K), ⟨lower n, by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [lower]⟩, by simp [det2, lower]⟩
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (φ ∘ L)
  obtain ⟨c, _, hmc, Zc, _⟩ := hφ (L m) (L n) heq
  have hl : lower (0 : K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower]
  have hcn : c = lower ((n : K) - (m : K)) := by
    have h := congrArg (fun A => lower (-(m : K)) * A) hmc
    change lower (-(m : K)) * (lower (m : K) * c) =
      lower (-(m : K)) * lower (n : K) at h
    simpa [← mul_assoc, lower_mul, hl, sub_eq_add_neg, add_comm] using h
  obtain ⟨W, hW⟩ := Zc
  have h := hW 0 0
  rw [hcn] at h
  simp [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] at h
  apply hirr (n - m) (sub_ne_zero.mpr hmn.symm) (1 - W 0 0)
  push_cast
  linear_combination h

private theorem quadratic_conj {K A : Type} [Field K] [Ring A] [Algebra K A]
    (q : K) (T Ω : A) (hT : (T - q • (1 : A)) * (T + 1) = 0)
    (hΩ : Ω * Ω = 1) :
    (Ω * T * Ω - q • (1 : A)) * (Ω * T * Ω + 1) = 0 := by
  let C (x : A) := Ω * x * Ω
  have hC1 : C 1 = 1 := by simp [C, hΩ]
  have hCs : C (q • 1) = q • (1 : A) := by
    simpa only [C, mul_smul_comm, smul_mul_assoc] using congrArg (fun x : A => q • x) hC1
  have hCm (x y : A) : C (x * y) = C x * C y := by
    unfold C
    calc
      Ω * (x * y) * Ω = Ω * x * (Ω * Ω) * y * Ω := by rw [hΩ, mul_one]; noncomm_ring
      _ = Ω * x * Ω * (Ω * y * Ω) := by noncomm_ring
  have h := congrArg C hT
  rw [hCm] at h
  have hs : C (T - q • 1) = C T - q • 1 := by
    have hh : C (T - q • 1) = C T - C (q • 1) := by simp [C, mul_sub, sub_mul]
    rw [hh, hCs]
  have ha : C (T + 1) = C T + 1 := by
    have hh : C (T + 1) = C T + C 1 := by simp [C, mul_add, add_mul]
    rw [hh, hC1]
  simpa only [hs, ha, C, mul_zero, zero_mul] using h

private theorem spherical {K A : Type} [Field K] [Ring A] [Algebra K A]
    (q : K) (hq : q + 1 ≠ 0) (T₀ T Ω : A)
    (hT : (T - q • (1 : A)) * (T + 1) = 0)
    (hΩ : Ω * Ω = 1) (h₀ : T₀ = Ω * T * Ω) :
    ((T₀ - q • (1 : A)) * (T₀ + 1) = 0 ∧
     sphericalIdem q T * sphericalIdem q T = sphericalIdem q T ∧
     T * sphericalIdem q T = q • sphericalIdem q T ∧
     sphericalIdem q T * T = q • sphericalIdem q T ∧
     heckeOpP q T Ω * heckeOpP q T Ω =
       (heckeOpPrimP2 q T₀ T + sphericalIdem q T) + q • sphericalIdem q T ∧
     heckeOpPow q T Ω 2 = heckeOpPrimP2 q T₀ T + sphericalIdem q T ∧
     (∀ k : ℕ,
       sphericalIdem q T * heckeOpPow q T Ω k = heckeOpPow q T Ω k ∧
       heckeOpPow q T Ω k * sphericalIdem q T = heckeOpPow q T Ω k ∧
       heckeOpP q T Ω * heckeOpPow q T Ω k =
         heckeOpPow q T Ω k * heckeOpP q T Ω) ∧
     (∀ (ε : A →+* K),
       (∀ (c : K) (a : A), ε (c • a) = c * ε a) →
       ε T = q → ε Ω = 1 →
       ε T₀ = q ∧ ε (sphericalIdem q T) = 1 ∧
       ∀ k : ℕ, ε (heckeOpPow q T Ω k) = ∑ j ∈ Finset.range (k + 1), q ^ j)) := by
  let e := sphericalIdem q T
  let P := heckeOpP q T Ω
  let U := heckeOpPrimP2 q T₀ T
  let V := heckeOpPow q T Ω
  have ht : T * (1 + T) = q • (1 + T) := by
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at hT
    simpa only [add_comm (1 : A) T] using hT
  have ht' : (1 + T) * T = q • (1 + T) := by
    rw [← ht]
    noncomm_ring
  have hTe : T * e = q • e := by
    simp only [e, sphericalIdem, mul_smul_comm, ht, smul_smul, mul_comm q]
  have heT : e * T = q • e := by
    simp only [e, sphericalIdem, smul_mul_assoc, ht', smul_smul, mul_comm q]
  have hscaled : (q + 1) • e = 1 + T := by
    simp [e, sphericalIdem, smul_smul, mul_inv_cancel₀ hq]
  have he : e * e = e := by
    calc
      e * e = (q + 1)⁻¹ • ((1 + T) * e) := by
        change ((q + 1)⁻¹ • (1 + T)) * e = _
        rw [smul_mul_assoc]
      _ = (q + 1)⁻¹ • ((q + 1) • e) := by
        rw [add_mul, one_mul, hTe, add_smul, one_smul, add_comm e]
      _ = e := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
  have heP : e * P = P := by
    change e * ((q + 1) • (e * Ω * e)) = _
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, he]
    rfl
  have hPe : P * e = P := by
    change ((q + 1) • (e * Ω * e)) * e = _
    rw [smul_mul_assoc, mul_assoc (e * Ω), he]
    rfl
  have hunit : e * Ω * (1 : A) * Ω * e = e := by
    rw [mul_one, mul_assoc e, hΩ, mul_one, he]
  have hPP : P * P = (U + e) + q • e := by
    calc
      P * P = (q + 1) • (e * Ω * ((q + 1) • e) * Ω * e) := by
        change ((q + 1) • (e * Ω * e)) * ((q + 1) • (e * Ω * e)) = _
        simp only [smul_mul_assoc, mul_smul_comm]
        congr 2
        calc
          (e * Ω * e) * (e * Ω * e) = e * Ω * (e * e) * Ω * e := by noncomm_ring
          _ = _ := by rw [he]
      _ = (q + 1) • (e + e * T₀ * e) := by
        rw [hscaled, mul_add, add_mul, add_mul, hunit, h₀]
        congr 2
        noncomm_ring
      _ = _ := by
        change (q + 1) • (e + e * T₀ * e) = ((q + 1) • (e * T₀ * e) + e) + q • e
        rw [smul_add, add_smul q 1 e, one_smul]
        abel
  have hrec (k : ℕ) : V (k + 2) = P * V (k + 1) - q • V k := rfl
  refine ⟨h₀ ▸ quadratic_conj q T Ω hT hΩ, he, hTe, heT, hPP, ?_, ?_, ?_⟩
  · change P * P - q • e = U + e
    rw [hPP, add_sub_cancel_right]
  · change ∀ k, e * V k = V k ∧ V k * e = V k ∧ P * V k = V k * P
    intro k
    induction k using Nat.twoStepInduction with
    | zero => exact ⟨he, he, hPe.trans heP.symm⟩
    | one => exact ⟨heP, hPe, rfl⟩
    | more k ih ih' =>
      rw [hrec]
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_sub, ← mul_assoc e, heP, mul_smul_comm, ih.1]
      · rw [sub_mul, mul_assoc P, ih'.2.1, smul_mul_assoc, ih.2.1]
      · rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ih.2.2]
        exact congrArg (fun x => x - q • (V k * P))
          ((congrArg (fun x => P * x) ih'.2.2).trans (mul_assoc P (V (k + 1)) P).symm)
  · intro ε hε hεT hεΩ
    have hεe : ε e = 1 := by
      change ε ((q + 1)⁻¹ • (1 + T)) = 1
      rw [hε, map_add, map_one, hεT, add_comm (1 : K) q, inv_mul_cancel₀ hq]
    have hεP : ε P = q + 1 := by
      change ε ((q + 1) • (e * Ω * e)) = q + 1
      simp [hε, hεe, hεΩ]
    refine ⟨by simp [h₀, hεT, hεΩ], hεe, ?_⟩
    let S (k : ℕ) := ∑ j ∈ Finset.range (k + 1), q ^ j
    have hs (k : ℕ) : S (k + 1) = 1 + q * S k := by
      unfold S
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ', pow_zero, add_comm]
    change ∀ k, ε (V k) = S k
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa [S, V, heckeOpPow] using hεe
    | one =>
      change ε P = S 1
      rw [hεP, hs]
      simp [S, add_comm]
    | more k ih ih' =>
      rw [hrec, map_sub, map_mul, hε, hεP, ih, ih']
      linear_combination hs k - hs (k + 1)

end OMA.HeckeAux

theorem OMA.solution : type_of% @OMA.S_mo_345656.main := by
  refine ⟨OMA.HeckeAux.positive, ?_, OMA.HeckeAux.spherical⟩
  intro K _ α hα
  exact OMA.HeckeAux.negative α hα
