import OMAStatements.S_mo_299939

namespace OMA

open Matrix

private lemma sq_sum_eq_one_iff {n : ℕ} (f : Fin n → ℤ)
    (hf : ∑ j, f j * f j = 1) :
    ∃ j₀, (f j₀ = 1 ∨ f j₀ = -1) ∧ ∀ j, j ≠ j₀ → f j = 0 := by
  have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ f j * f j := fun j _ => mul_self_nonneg (f j)
  have hex : ∃ j₀ ∈ Finset.univ, f j₀ * f j₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ j, f j * f j = 0 := Finset.sum_eq_zero (fun j hj => h j hj)
    omega
  rcases hex with ⟨j₀, _, hj₀⟩
  have hpos : 1 ≤ f j₀ * f j₀ := by
    have := mul_self_nonneg (f j₀)
    omega
  have hle : f j₀ * f j₀ ≤ ∑ j, f j * f j :=
    Finset.single_le_sum hnonneg (Finset.mem_univ j₀)
  have hj₀_eq : f j₀ * f j₀ = 1 := by omega
  have hrest : ∑ j ∈ Finset.univ.erase j₀, f j * f j = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => f j * f j) (Finset.mem_univ j₀)
    omega
  have hzero : ∀ j, j ≠ j₀ → f j = 0 := by
    intro j hj
    have hmem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hj_le : f j * f j ≤ ∑ k ∈ Finset.univ.erase j₀, f k * f k :=
      Finset.single_le_sum (fun k _ => mul_self_nonneg (f k)) hmem
    have hj_sq : f j * f j = 0 := by
      have := mul_self_nonneg (f j)
      omega
    exact mul_self_eq_zero.mp hj_sq
  have hpm : f j₀ = 1 ∨ f j₀ = -1 := by
    have : (f j₀ - 1) * (f j₀ + 1) = 0 := by
      rw [sub_mul, mul_add, mul_add, one_mul, mul_one]
      omega
    rcases mul_eq_zero.mp this with h1 | h2
    · left; omega
    · right; omega
  exact ⟨j₀, hpm, hzero⟩

end OMA

open OMA

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  constructor
  · intro hA
    have hdiag : ∀ i : Fin n, ∑ j : Fin n, A i j * A i j = 1 := by
      intro i
      have h := congr_fun (congr_fun hA i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    have hrow : ∀ i : Fin n, ∃ j₀ : Fin n,
        (A i j₀ = 1 ∨ A i j₀ = -1) ∧ ∀ j, j ≠ j₀ → A i j = 0 :=
      fun i => sq_sum_eq_one_iff (A i) (hdiag i)
    choose f hf_pm hf_zero using hrow
    have hinj : Function.Injective f := by
      intro i k hik
      by_contra hne
      have h0 : ∑ j : Fin n, A i j * A k j = 0 := by
        have h := congr_fun (congr_fun hA i) k
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne] using h
      have hsum : ∑ j : Fin n, A i j * A k j = A i (f i) * A k (f i) := by
        rw [Finset.sum_eq_single (f i)]
        · intro j _ hj
          rw [hf_zero i j hj, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ (f i)) hmem
      rw [hsum] at h0
      have hk' : A k (f i) = 1 ∨ A k (f i) = -1 := hik.symm ▸ hf_pm k
      rcases hf_pm i with hi | hi <;> rcases hk' with hk | hk <;> rw [hi, hk] at h0 <;> norm_num at h0
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨σ, fun i => A i (σ i), fun i => hf_pm i, fun i j => ?_⟩
    by_cases hj : j = σ i
    · subst hj; simp
    · simp only [hj, ↓reduceIte]
      exact hf_zero i j hj
  · rintro ⟨σ, ε, hε, hA⟩
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hterm : ∀ j : Fin n, A i j * A k j =
        if j = σ i then ε i * (if σ i = σ k then ε k else 0) else 0 := by
      intro j
      rw [hA i j, hA k j]
      by_cases hj : j = σ i
      · subst hj; simp
      · simp [hj]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [if_true]
    by_cases hik : i = k
    · subst hik
      simp only [if_true]
      rcases hε i with hi | hi <;> rw [hi] <;> norm_num
    · have hne : σ i ≠ σ k := fun h => hik (σ.injective h)
      simp [hik, hne]
