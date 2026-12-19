import OMAStatements.S_mo_426576
import Mathlib
open OMA.S_mo_426576

namespace OMA_Helpers

theorem perf : PerfectField (ULift.{v} ℚ) := by
  have : CharZero (ULift.{v} ℚ) := ⟨fun a b h => by
    have := congrArg ULift.down h
    simpa using this⟩
  infer_instance

theorem top_id (k K : Type*) [Field k] [Field K] [Algebra k K] :
    (AlgHom.id k K).fieldRange = ⊤ := eq_top_iff.mpr fun x _ => ⟨x, rfl⟩

variable (k : Type*) [Field k]

theorem curve : IsCurveField k (RatFunc k) := by
  refine ⟨⟨RatFunc.X, RatFunc.transcendental_X, ?_⟩, ?_⟩
  · rw [RatFunc.adjoin_X, IntermediateField.finrank_top]; norm_num
  · intro x hx
    by_contra hc
    apply (RatFunc.transcendental_of_ne_C (K := k) (f := x) ?_) hx
    rintro ⟨c, rfl⟩
    exact hc ⟨c, by simp [RatFunc.algebraMap_eq_C]⟩

theorem chart (s : RatFunc k) (hs : Transcendental k s)
    (hX : RatFunc.X ∈ IntermediateField.adjoin k {s}) :
    IsChart (Algebra.adjoin k {s}) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton s)
  · exact IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental k s hs).toRingEquiv
  · rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
    refine IntermediateField.adjoin.mono k _ _ ?_ hX
    simp [Algebra.subset_adjoin]

noncomputable abbrev SA : Subalgebra k (RatFunc k) := Algebra.adjoin k {RatFunc.X}
noncomputable abbrev SB : Subalgebra k (RatFunc k) := Algebra.adjoin k {(RatFunc.X)⁻¹}

theorem key (n m : ℕ) : (RatFunc.X : RatFunc k) ^ n * (RatFunc.X)⁻¹ ^ m ∈
    (SA k).toSubmodule ⊔ (SB k).toSubmodule := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  rcases le_or_gt m n with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have : (RatFunc.X : RatFunc k) ^ (m + j) * (RatFunc.X)⁻¹ ^ m = RatFunc.X ^ j := by
      rw [pow_add, mul_comm (RatFunc.X ^ m), mul_assoc, ← mul_pow, mul_inv_cancel₀ hX, one_pow,
        mul_one]
    rw [this]
    exact Submodule.mem_sup_left (by
      exact (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have : (RatFunc.X : RatFunc k) ^ n * (RatFunc.X)⁻¹ ^ (n + j) = (RatFunc.X)⁻¹ ^ j := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hX, one_pow, one_mul]
    rw [this]
    exact Submodule.mem_sup_right (by
      exact (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _))

theorem overlap_le : overlap (SA k) (SB k) ≤ (SA k).toSubmodule ⊔ (SB k).toSubmodule := by
  have H : ∀ p q : Polynomial k, Polynomial.aeval (RatFunc.X : RatFunc k) p *
      Polynomial.aeval (RatFunc.X : RatFunc k)⁻¹ q ∈ (SA k).toSubmodule ⊔ (SB k).toSubmodule := by
    intro p q
    induction p using Polynomial.induction_on' with
    | add p1 p2 h1 h2 => rw [map_add, add_mul]; exact Submodule.add_mem _ h1 h2
    | monomial n c =>
      induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 => rw [map_add, mul_add]; exact Submodule.add_mem _ h1 h2
      | monomial m d =>
        have : (Polynomial.aeval RatFunc.X) (Polynomial.monomial n c) *
            (Polynomial.aeval (RatFunc.X)⁻¹) (Polynomial.monomial m d) =
            (c * d) • ((RatFunc.X : RatFunc k) ^ n * (RatFunc.X)⁻¹ ^ m) := by
          simp only [Polynomial.aeval_monomial, Algebra.smul_def, map_mul]; ring
        rw [this]
        exact Submodule.smul_mem _ _ (key k n m)
  rw [overlap, Submodule.span_le]
  rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  simp only [SA, SB, Algebra.adjoin_singleton_eq_range_aeval] at ha hb
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  exact H p q

theorem genus_zero : genus k (RatFunc k) = 0 := by
  apply Nat.sInf_eq_zero.mpr
  left
  refine ⟨SA k, SB k, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact chart k _ RatFunc.transcendental_X (IntermediateField.mem_adjoin_simple_self k _)
  · refine chart k _ ?_ ?_
    · rw [Transcendental, IsAlgebraic.inv_iff]; exact RatFunc.transcendental_X
    · have := IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k
        (RatFunc.X : RatFunc k)⁻¹)
      rwa [inv_inv] at this
  · intro V hV
    rcases hV RatFunc.X with h | h
    · left; exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr h)
    · right; exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr h)
  · unfold coverGenus
    have : (Subalgebra.toSubmodule (SA k) ⊔ Subalgebra.toSubmodule (SB k)).comap
        (overlap (SA k) (SB k)).subtype = ⊤ := Submodule.comap_subtype_eq_top.mpr (overlap_le k)
    rw [this]
    exact Module.finrank_zero_of_subsingleton

theorem degree_id (K : Type*) [Field K] [Algebra k K] : degree (AlgHom.id k K) = 1 := by
  unfold degree
  rw [top_id]
  exact IntermediateField.finrank_top

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426576.main) := by
  intro H
  have hc := OMA_Helpers.curve (ULift ℚ)
  have hd := OMA_Helpers.degree_id (ULift ℚ) (RatFunc (ULift ℚ))
  have hs : (AlgHom.id (ULift ℚ) (RatFunc (ULift ℚ))).fieldRange ⊔
      (AlgHom.id (ULift ℚ) (RatFunc (ULift ℚ))).fieldRange = ⊤ := by
    rw [OMA_Helpers.top_id]; exact sup_idem _
  obtain ⟨B, h1, h2, -⟩ := @H (ULift ℚ) (RatFunc (ULift ℚ)) _ _ _ _ OMA_Helpers.perf _ _ _ _
    _ _ _ _ hc hc hc hc
    (AlgHom.id _ _) (AlgHom.id _ _) (AlgHom.id _ _) (by omega) (by omega) (by omega) hs hs hs
  rw [hd, OMA_Helpers.genus_zero] at h2
  simp [pairBound] at h2
