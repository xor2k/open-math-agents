import OMAStatements.S_mo_297936

open OMA.S_mo_297936
open scoped TensorProduct

namespace OMA.P297936

variable {W O : Type} [CommRing W] [CommRing O] [IsDomain O] [Algebra W O]

theorem map_span_pow (p : W) (ϖ u : O) (e : ℕ) (hu : IsUnit u) (h : algebraMap W O p = u * ϖ ^ e)
    (a : ℕ) :
    (Ideal.span {p ^ a}).map (algebraMap W O) = Ideal.span {ϖ ^ (e * a)} := by
  rw [Ideal.map_span, Set.image_singleton, map_pow, h, mul_pow, ← pow_mul,
    Ideal.span_singleton_mul_left_unit (hu.pow a)]

theorem cyc (p : W) (ϖ u : O) (e : ℕ) (hu : IsUnit u) (h : algebraMap W O p = u * ϖ ^ e) (a : ℕ) :
    Nonempty ((O ⊗[W] (W ⧸ Ideal.span {p ^ a})) ≃ₗ[O] (O ⧸ Ideal.span {ϖ ^ (e * a)})) := by
  have E := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot O (Ideal.span {p ^ a})).toLinearEquiv
  rw [map_span_pow p ϖ u e hu h a] at E
  exact ⟨E.symm⟩

theorem sum (p : W) (ϖ u : O) (e : ℕ) (hu : IsUnit u) (h : algebraMap W O p = u * ϖ ^ e)
    (ι : Type) [Fintype ι] (a : ι → ℕ) :
    Nonempty ((O ⊗[W] (∀ i, W ⧸ Ideal.span {p ^ a i})) ≃ₗ[O]
      (∀ i, O ⧸ Ideal.span {ϖ ^ (e * a i)})) := by
  classical
  exact ⟨(TensorProduct.piRight W O O (fun i => W ⧸ Ideal.span {p ^ a i})).trans
    (LinearEquiv.piCongrRight fun i => (cyc p ϖ u e hu h (a i)).some)⟩

theorem dvd_of_equiv (ϖ : O) (h0 : ϖ ≠ 0) (hϖ : ¬ IsUnit ϖ) (e : ℕ) (ι : Type) [Fintype ι]
    (a : ι → ℕ) (m : ℕ)
    (F : (O ⧸ Ideal.span {ϖ ^ m}) ≃ₗ[O] (∀ i, O ⧸ Ideal.span {ϖ ^ (e * a i)})) : e ∣ m := by
  classical
  have hann : Module.annihilator O (∀ i, O ⧸ Ideal.span {ϖ ^ (e * a i)}) = Ideal.span {ϖ ^ m} := by
    rw [← F.annihilator_eq, Ideal.annihilator_quotient]
  have hle : ∀ i, e * a i ≤ m := by
    intro i
    have h1 : ϖ ^ m ∈ Module.annihilator O (∀ i, O ⧸ Ideal.span {ϖ ^ (e * a i)}) := by
      rw [hann]
      exact Ideal.subset_span rfl
    have h2 : ϖ ^ m ∈ Module.annihilator O (O ⧸ Ideal.span {ϖ ^ (e * a i)}) := by
      rw [Module.mem_annihilator]
      intro x
      have h3 := congrFun (Module.mem_annihilator.1 h1 (Pi.single i x)) i
      simpa using h3
    rw [Ideal.annihilator_quotient, Ideal.mem_span_singleton] at h2
    exact (pow_dvd_pow_iff h0 hϖ).1 h2
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h1 : (1 : O) ∈ Module.annihilator O (∀ i, O ⧸ Ideal.span {ϖ ^ (e * a i)}) := by
      rw [Module.mem_annihilator]
      intro f
      funext i
      exact isEmptyElim i
    rw [hann, Ideal.mem_span_singleton] at h1
    have h2 : IsUnit (ϖ ^ m) := isUnit_of_dvd_one h1
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm]
      exact dvd_zero e
    · exact absurd ((isUnit_pow_iff hm.ne').1 h2) hϖ
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    have h1 : ϖ ^ (e * a i0) ∈ Module.annihilator O (∀ i, O ⧸ Ideal.span {ϖ ^ (e * a i)}) := by
      rw [Module.mem_annihilator]
      intro f
      funext i
      have h4 : ϖ ^ (e * a i0) ∈ Module.annihilator O (O ⧸ Ideal.span {ϖ ^ (e * a i)}) := by
        rw [Ideal.annihilator_quotient, Ideal.mem_span_singleton]
        exact pow_dvd_pow ϖ (Nat.mul_le_mul_left e (hi0 i (Finset.mem_univ i)))
      exact Module.mem_annihilator.1 h4 (f i)
    rw [hann, Ideal.mem_span_singleton] at h1
    have h5 : m ≤ e * a i0 := (pow_dvd_pow_iff h0 hϖ).1 h1
    exact ⟨a i0, le_antisymm h5 (hle i0)⟩

end OMA.P297936

open OMA.P297936

theorem OMA.solution : type_of% @OMA.S_mo_297936.main := by
  intro W O _ _ _ _ p ϖ u e hu h h0 hϖ
  have key : ∀ (ι : Type) [Fintype ι] (a : ι → ℕ) (m : ℕ),
      Nonempty ((O ⧸ Ideal.span {ϖ ^ m}) ≃ₗ[O] (O ⊗[W] (∀ i, W ⧸ Ideal.span {p ^ a i}))) → e ∣ m := by
    intro ι _ a m hG
    obtain ⟨G⟩ := hG
    obtain ⟨S⟩ := sum p ϖ u e hu h ι a
    exact dvd_of_equiv ϖ h0 hϖ e ι a m (G.trans S)
  refine ⟨fun a => cyc p ϖ u e hu h a, fun ι _ a => sum p ϖ u e hu h ι a, key, ?_⟩
  intro q hq he ι _ a
  refine ⟨fun G => ?_⟩
  have h1 : e ∣ q := key ι a q ⟨G⟩
  rw [he] at h1
  have h2 : q ^ 2 ≤ q := Nat.le_of_dvd (by omega) h1
  nlinarith
