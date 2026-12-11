import OMAStatements.S_mo_14269
import Mathlib.Analysis.Complex.RealDeriv

namespace OMA.S_mo_14269.Proof

open Matrix

private lemma mul2 (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (i : Fin 2) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma pauli_relations :
    (∀ j : Fin 3, (pauli j)ᴴ = pauli j ∧ pauli j * pauli j = 1) ∧
    pauli 0 * pauli 1 = Complex.I • pauli 2 ∧
    pauli 1 * pauli 2 = Complex.I • pauli 0 ∧
    pauli 2 * pauli 0 = Complex.I • pauli 1 ∧
    pauli 0 * pauli 1 = -(pauli 1 * pauli 0) ∧
    pauli 1 * pauli 2 = -(pauli 2 * pauli 1) ∧
    pauli 2 * pauli 0 = -(pauli 0 * pauli 2) := by
  refine ⟨fun j => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;> simp [pauli]
  · fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  all_goals
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private lemma symbol_hermitian (ξ : Fin 3 → ℝ) : (diracSymbol ξ)ᴴ = diracSymbol ξ := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [diracSymbol, Fin.sum_univ_three, pauli]

private lemma symbol_sq (ξ : Fin 3 → ℝ) :
    diracSymbol ξ * diracSymbol ξ =
      ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [diracSymbol, Fin.sum_univ_three, pauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq]

private lemma eigenvalue (ξ : Fin 3 → ℝ) (c : ℂ) (v : Fin 2 → ℂ)
    (hv : v ≠ 0) (he : diracSymbol ξ *ᵥ v = c • v) :
    let r := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)
    c = (r : ℂ) ∨ c = -(r : ℂ) := by
  intro r
  have hr : r ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := Real.sq_sqrt (by positivity)
  have he2 : (diracSymbol ξ * diracSymbol ξ) *ᵥ v = (c * c) • v := by
    rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, smul_smul]
  have hs : (c * c - (r : ℂ) ^ 2) • v = 0 := by
    rw [sub_smul, ← he2, symbol_sq, ← hr, Complex.ofReal_pow, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_self]
  have hc := (smul_eq_zero.mp hs).resolve_right hv
  have hf : (c - (r : ℂ)) * (c + (r : ℂ)) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

private lemma eigenvectors (ξ : Fin 3 → ℝ) :
    let r := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)
    ∃ (vp vm : Fin 2 → ℂ),
      vp ≠ 0 ∧ vm ≠ 0 ∧
      star (vp 0) * vm 0 + star (vp 1) * vm 1 = 0 ∧
      diracSymbol ξ *ᵥ vp = (r : ℂ) • vp ∧
      diracSymbol ξ *ᵥ vm = -(r : ℂ) • vm := by
  intro r
  have hr : r ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hrc : (r : ℂ) ^ 2 = (ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2 := by
    exact_mod_cast hr
  by_cases hz : r + ξ 2 = 0
  · have h2 : ξ 2 = -r := by linarith
    rw [h2, neg_sq] at hr
    have h0 : ξ 0 = 0 := by
      apply sq_eq_zero_iff.mp
      nlinarith only [hr, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    have h1 : ξ 1 = 0 := by
      apply sq_eq_zero_iff.mp
      nlinarith only [hr, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    refine ⟨![0, 1], ![1, 0], ?_, ?_, by simp, ?_, ?_⟩
    · intro h
      simpa using congr_fun h 1
    · intro h
      simpa using congr_fun h 0
    all_goals
      ext i
      fin_cases i <;>
        simp [mul2, diracSymbol, Fin.sum_univ_three, pauli, h0, h1, h2]
  · refine ⟨![((r + ξ 2 : ℝ) : ℂ), (ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)],
      ![-((ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)), ((r + ξ 2 : ℝ) : ℂ)],
      ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      apply hz
      apply Complex.ofReal_eq_zero.mp
      simpa only [Matrix.cons_val_zero, Pi.zero_apply] using congr_fun h 0
    · intro h
      apply hz
      apply Complex.ofReal_eq_zero.mp
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] using congr_fun h 1
    · simp
      ring
    · ext i
      fin_cases i <;>
        simp [mul2, diracSymbol, Fin.sum_univ_three, pauli] <;>
        ring_nf <;> simp [Complex.I_sq]
      all_goals rw [hrc] <;> ring
    · ext i
      fin_cases i <;>
        simp [mul2, diracSymbol, Fin.sum_univ_three, pauli] <;>
        ring_nf <;> simp [Complex.I_sq]
      all_goals rw [hrc] <;> ring

private noncomputable def phase (k : Fin 3 → ℤ) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * (x j : ℂ))

private lemma fourier_eq (k : Fin 3 → ℤ) (v : Fin 2 → ℂ) (x : Fin 3 → ℝ) :
    fourierSpinor k v x = phase k x • v := by
  simp [fourierSpinor, phase]

private lemma phase_deriv (k : Fin 3 → ℤ) (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => phase k (Function.update x j t))
      (phase k x * (Complex.I * (k j : ℂ))) (x j) := by
  let S : ℂ := ∑ m ∈ Finset.univ.erase j, (k m : ℂ) * (x m : ℂ)
  have he (t : ℝ) :
      (∑ m : Fin 3, (k m : ℂ) * (Function.update x j t m : ℂ)) =
        (k j : ℂ) * (t : ℂ) + S := by
    calc
      _ = (k j : ℂ) * (Function.update x j t j : ℂ) +
          ∑ m ∈ Finset.univ.erase j, (k m : ℂ) * (Function.update x j t m : ℂ) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      _ = _ := by
        rw [Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun m hm => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have heq : (fun t : ℝ => phase k (Function.update x j t)) =
      fun t : ℝ => Complex.exp (Complex.I * ((k j : ℂ) * (t : ℂ) + S)) := by
    funext t
    simp only [phase, he]
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (x j) := by
    simpa using (hasDerivAt_id (x j)).ofReal_comp
  have hd := (((hid.const_mul (k j : ℂ)).add_const S).const_mul Complex.I).cexp
  have hx := he (x j)
  rw [Function.update_eq_self] at hx
  rw [heq]
  simpa [phase, hx] using hd

private lemma fourier_action (a : Fin 3 → ℝ) (k : Fin 3 → ℤ) (v : Fin 2 → ℂ)
    (x : Fin 3 → ℝ) :
    spinCDirac (fun _ => a) (fourierSpinor k v) x =
      fourierSpinor k (diracSymbol (fun j => (k j : ℝ) + a j) *ᵥ v) x := by
  have hp (j : Fin 3) (i : Fin 2) :
      partialDeriv j (fourierSpinor k v) x i =
        phase k x * (Complex.I * (k j : ℂ)) * v i := by
    simpa only [partialDeriv, fourier_eq, Pi.smul_apply, smul_eq_mul] using
      ((phase_deriv k x j).mul_const (v i)).deriv
  have ht (j : Fin 3) :
      (-Complex.I) • partialDeriv j (fourierSpinor k v) x +
        (a j : ℂ) • fourierSpinor k v x =
      phase k x • (((k j : ℝ) + a j : ℂ) • v) := by
    funext i
    simp [hp, fourier_eq]
    ring_nf
    simp [Complex.I_sq]
  simp only [spinCDirac, ht, Matrix.mulVec_smul]
  simp only [fourier_eq, diracSymbol, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.smul_sum,
    Complex.ofReal_add]

private lemma gauge
    (α : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ) (dφ : Fin 3 → ℝ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ)
    (hφ : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => φ (Function.update x j t)) (dφ j) (x j))
    (hψ : ∀ (j : Fin 3) (a : Fin 2),
      DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update x j t) a) (x j)) :
    spinCDirac (fun y j => α y j + dφ j)
      (fun y => Complex.exp (-Complex.I * (φ y : ℂ)) • ψ y) x =
      Complex.exp (-Complex.I * (φ x : ℂ)) • spinCDirac α ψ x := by
  let E := Complex.exp (-Complex.I * (φ x : ℂ))
  have hp (j : Fin 3) (i : Fin 2) :
      partialDeriv j (fun y => Complex.exp (-Complex.I * (φ y : ℂ)) • ψ y) x i =
        E * (-Complex.I * (dφ j : ℂ)) * ψ x i + E * partialDeriv j ψ x i := by
    have hd := (((hφ j).ofReal_comp.const_mul (-Complex.I)).cexp).mul
      (hψ j i).hasDerivAt
    simpa only [partialDeriv, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
      Function.update_eq_self, E] using! hd.deriv
  have ht (j : Fin 3) :
      (-Complex.I) • partialDeriv j (fun y => Complex.exp (-Complex.I * (φ y : ℂ)) • ψ y) x +
        ((α x j + dφ j : ℝ) : ℂ) • (E • ψ x) =
        E • ((-Complex.I) • partialDeriv j ψ x + (α x j : ℂ) • ψ x) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp, Complex.ofReal_add]
    ring_nf
    simp [Complex.I_sq]
  change (∑ j : Fin 3, pauli j *ᵥ
    ((-Complex.I) • partialDeriv j (fun y => Complex.exp (-Complex.I * (φ y : ℂ)) • ψ y) x +
      ((α x j + dφ j : ℝ) : ℂ) • (E • ψ x))) = E • spinCDirac α ψ x
  simp only [ht, Matrix.mulVec_smul, Finset.smul_sum, spinCDirac]

private def freq (k₁ k₂ : ℤ) : Fin 3 → ℤ := ![0, k₁, k₂]

private lemma phase_freq (k₁ k₂ : ℤ) (x : Fin 3 → ℝ) :
    phase (freq k₁ k₂) x =
      Complex.exp (Complex.I * ((k₁ : ℂ) * (x 1 : ℂ) + (k₂ : ℂ) * (x 2 : ℂ))) := by
  simp [phase, freq, Fin.sum_univ_three]

private noncomputable def reduced (f g : ℝ → ℝ) (k₁ k₂ : ℤ) (t : ℝ)
    (v dv : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (-Complex.I) • (pauli 0 *ᵥ dv) +
    ((k₁ : ℂ) + (f t : ℂ)) • (pauli 1 *ᵥ v) +
    ((k₂ : ℂ) + (g t : ℂ)) • (pauli 2 *ᵥ v)

private lemma phase_step (f g : ℝ → ℝ) (k₁ k₂ : ℤ)
    (v : ℝ → Fin 2 → ℂ) (dv : Fin 2 → ℂ) (x : Fin 3 → ℝ)
    (hv : ∀ i : Fin 2, HasDerivAt (fun t => v t i) (dv i) (x 0)) :
    spinCDirac (fun y => ![0, f (y 0), g (y 0)])
      (fun y => phase (freq k₁ k₂) y • v (y 0)) x =
      phase (freq k₁ k₂) x • reduced f g k₁ k₂ (x 0) (v (x 0)) dv := by
  let k := freq k₁ k₂
  let E := phase k x
  let ψ : (Fin 3 → ℝ) → Fin 2 → ℂ := fun y => phase k y • v (y 0)
  have hp (j : Fin 3) (i : Fin 2) :
      partialDeriv j ψ x i =
        E * (Complex.I * (k j : ℂ)) * v (x 0) i +
          E * (if j = 0 then dv i else 0) := by
    have hvj : HasDerivAt (fun t : ℝ => v (Function.update x j t 0) i)
        (if j = 0 then dv i else 0) (x j) := by
      by_cases hj : j = 0
      · subst j
        simpa [Function.update_self] using hv i
      · simpa [hj, Function.update_of_ne (Ne.symm hj)] using
          (hasDerivAt_const (x := x j) (c := v (x 0) i))
    have hd := ((phase_deriv k x j).mul hvj).deriv
    simpa only [ψ, partialDeriv, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
      Function.update_eq_self, E] using! hd
  change spinCDirac (fun y => ![0, f (y 0), g (y 0)]) ψ x =
    E • reduced f g k₁ k₂ (x 0) (v (x 0)) dv
  have ht (j : Fin 3) :
      (-Complex.I) • partialDeriv j ψ x +
        ((![0, f (x 0), g (x 0)] : Fin 3 → ℝ) j : ℂ) • ψ x =
      E • ((-Complex.I) • (if j = 0 then dv else 0) +
        ((k j : ℂ) + ((![0, f (x 0), g (x 0)] : Fin 3 → ℝ) j : ℂ)) • v (x 0)) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp, ψ]
    change _ = phase k x * _
    by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, Pi.zero_apply, E] <;>
      ring_nf <;> simp [Complex.I_sq]
  simp only [spinCDirac, ht, Matrix.mulVec_smul, Fin.sum_univ_three, reduced,
    smul_add, Matrix.mulVec_add]
  simp [k, freq]

private lemma mulVec_deriv (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v : ℝ → Fin 2 → ℂ) (dv : Fin 2 → ℂ) (t : ℝ) (i : Fin 2)
    (hv : ∀ a : Fin 2, HasDerivAt (fun s => v s a) (dv a) t) :
    HasDerivAt (fun s => (M *ᵥ v s) i) ((M *ᵥ dv) i) t := by
  simpa only [mul2] using! ((hv 0).const_mul (M i 0)).add ((hv 1).const_mul (M i 1))

private lemma reduction
    (f g : ℝ → ℝ) (f' g' : ℝ) (k₁ k₂ : ℤ) (u u' u'' : ℝ → Fin 2 → ℂ) (x : Fin 3 → ℝ)
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 0))
    (hu : ∀ (t : ℝ) (i : Fin 2), HasDerivAt (fun s => u s i) (u' t i) t)
    (hu' : ∀ i : Fin 2, HasDerivAt (fun s => u' s i) (u'' (x 0) i) (x 0)) :
    let α : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => ![0, f (y 0), g (y 0)]
    let ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ) := fun y =>
      Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (y 2 : ℂ))) • u (y 0)
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      ((((k₁ : ℝ) + f (x 0)) ^ 2 + ((k₂ : ℝ) + g (x 0)) ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) + (f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1
    Aᴴ = A ∧
    (((f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1 = 0) ↔ (f' = 0 ∧ g' = 0)) ∧
    spinCDirac α (spinCDirac α ψ) x =
      Complex.exp (Complex.I * ((k₁ : ℂ) * (x 1 : ℂ) + (k₂ : ℂ) * (x 2 : ℂ))) •
        (-u'' (x 0) + A *ᵥ u (x 0)) := by
  intro α ψ A
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, pauli]
  · constructor
    · intro h
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
      simp [pauli, Complex.ofReal_eq_zero, Complex.I_ne_zero] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · let w : ℝ → Fin 2 → ℂ := fun t => reduced f g k₁ k₂ t (u t) (u' t)
    let dw : Fin 2 → ℂ :=
      (-Complex.I) • (pauli 0 *ᵥ u'' (x 0)) +
      ((f' : ℂ) • (pauli 1 *ᵥ u (x 0)) +
        ((k₁ : ℂ) + (f (x 0) : ℂ)) • (pauli 1 *ᵥ u' (x 0))) +
      ((g' : ℂ) • (pauli 2 *ᵥ u (x 0)) +
        ((k₂ : ℂ) + (g (x 0) : ℂ)) • (pauli 2 *ᵥ u' (x 0)))
    have hw (i : Fin 2) : HasDerivAt (fun t => w t i) (dw i) (x 0) := by
      have h0 := (mulVec_deriv (pauli 0) u' (u'' (x 0)) (x 0) i hu').const_mul (-Complex.I)
      have h1 := (hf.ofReal_comp.const_add (k₁ : ℂ)).mul
        (mulVec_deriv (pauli 1) u (u' (x 0)) (x 0) i (hu (x 0)))
      have h2 := (hg.ofReal_comp.const_add (k₂ : ℂ)).mul
        (mulVec_deriv (pauli 2) u (u' (x 0)) (x 0) i (hu (x 0)))
      simpa only [w, dw, reduced, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] using!
        (h0.add h1).add h2
    have hfirst : spinCDirac α ψ = fun y => phase (freq k₁ k₂) y • w (y 0) := by
      funext y
      simpa only [α, ψ, w, phase_freq] using
        phase_step f g k₁ k₂ u (u' (y 0)) y (hu (y 0))
    rw [hfirst, show α = (fun y => ![0, f (y 0), g (y 0)]) from rfl,
      phase_step f g k₁ k₂ w dw x hw, ← phase_freq]
    congr 1
    funext i
    fin_cases i <;>
      simp [reduced, w, dw, A, mul2, pauli, Matrix.vecHead, Matrix.vecTail] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

end OMA.S_mo_14269.Proof

open OMA.S_mo_14269.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_14269.main := by
  obtain ⟨hpauli, h01, h12, h20, ha01, ha12, ha20⟩ := pauli_relations
  exact ⟨⟨hpauli, h01, h12, h20, ha01, ha12, ha20,
      fun ξ => ⟨symbol_hermitian ξ, symbol_sq ξ⟩⟩,
    ⟨fourier_action, fun ξ => ⟨eigenvalue ξ, eigenvectors ξ⟩⟩,
    gauge, reduction⟩
