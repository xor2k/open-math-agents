import OMAStatements.S_arxiv_2105_04695
import Mathlib

open OMA.S_arxiv_2105_04695 TensorProduct
open scoped Pointwise

namespace OMA_Helpers

lemma kFold_eq (n k : ℕ) (S : Set (CohomQ n)) :
    kFoldProductSpan n k S = (Submodule.span ℚ S) ^ k := by
  rw [Submodule.span_pow]
  unfold kFoldProductSpan
  congr 1
  ext x
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun r => ⟨f r, hf r⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun r => f r, fun r => (f r).2, rfl⟩

lemma hodge_eq (n p q : ℕ) :
    hodgeSubspace n p q = (Submodule.span ℂ (Set.range (dzC n))) ^ p *
      (Submodule.span ℂ (Set.range (dbarzC n))) ^ q := by
  rw [Submodule.span_pow, Submodule.span_pow, Submodule.span_mul_span]
  unfold hodgeSubspace
  congr 1
  ext x
  rw [Set.mem_mul]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, Set.mem_pow.2 ⟨fun r => ⟨dzC n (a r), a r, rfl⟩, rfl⟩, _,
      Set.mem_pow.2 ⟨fun r => ⟨dbarzC n (b r), b r, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 hy
    obtain ⟨g, rfl⟩ := Set.mem_pow.1 hz
    choose a ha using fun r => (f r).2
    choose b hb using fun r => (g r).2
    exact ⟨a, b, by simp only [ha, hb]⟩

lemma complexify_iota (n : ℕ) (v : H1Q n) :
    complexify n (ExteriorAlgebra.ι ℚ v) = ExteriorAlgebra.ι ℂ (castH1 n v) :=
  ExteriorAlgebra.lift_ι_apply ℚ _ _ v

lemma dz_iota (n : ℕ) (j : Fin n) : ∃ v, dzC n j = ExteriorAlgebra.ι ℂ v := by
  refine ⟨castH1 n (Pi.single (Sum.inl j) 1) + Complex.I • castH1 n (Pi.single (Sum.inr j) 1), ?_⟩
  rw [dzC, dxQ, dyQ, complexify_iota, complexify_iota, map_add, map_smul]

lemma dbarz_iota (n : ℕ) (j : Fin n) : ∃ v, dbarzC n j = ExteriorAlgebra.ι ℂ v := by
  refine ⟨castH1 n (Pi.single (Sum.inl j) 1) - Complex.I • castH1 n (Pi.single (Sum.inr j) 1), ?_⟩
  rw [dbarzC, dxQ, dyQ, complexify_iota, complexify_iota, map_sub, map_smul]

lemma anti (n : ℕ) (a b : Fin n) : dbarzC n b * dzC n a = - (dzC n a * dbarzC n b) := by
  obtain ⟨v, hv⟩ := dz_iota n a
  obtain ⟨w, hw⟩ := dbarz_iota n b
  rw [hv, hw]
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap w v)

lemma comm (n : ℕ) : Commute (Submodule.span ℂ (Set.range (dzC n)))
    (Submodule.span ℂ (Set.range (dbarzC n))) := by
  change _ * _ = _ * _
  rw [Submodule.span_mul_span, Submodule.span_mul_span]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have h : dzC n a * dbarzC n b = -(dbarzC n b * dzC n a) := by rw [anti, neg_neg]
    simp only [SetLike.mem_coe, h]
    exact neg_mem (Submodule.subset_span ⟨_, ⟨b, rfl⟩, _, ⟨a, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨b, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, anti]
    exact neg_mem (Submodule.subset_span ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩)

lemma dz_mul (n : ℕ) (a b : Fin n) : dzC n a * dbarzC n b =
    complexify n (alphaClass n a b) + Complex.I • complexify n (betaClass n a b) := by
  simp only [dzC, dbarzC, alphaClass, betaClass, map_add, map_sub, map_mul, add_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul, Complex.I_mul_I, neg_smul,
    one_smul]
  abel

lemma dbarz_mul (n : ℕ) (a b : Fin n) : dbarzC n a * dzC n b =
    complexify n (alphaClass n a b) - Complex.I • complexify n (betaClass n a b) := by
  simp only [dzC, dbarzC, alphaClass, betaClass, map_add, map_sub, map_mul, sub_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul, Complex.I_mul_I, neg_smul,
    one_smul]
  abel

lemma span_eq (n : ℕ) : Submodule.span ℂ (Set.range (dzC n)) *
    Submodule.span ℂ (Set.range (dbarzC n)) =
    Submodule.span ℂ (complexify n '' divisorCycleClasses n) := by
  rw [Submodule.span_mul_span]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, dz_mul]
    exact add_mem (Submodule.subset_span ⟨_, ⟨a, b, Or.inl rfl⟩, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨a, b, Or.inr rfl⟩, rfl⟩))
  · have key : ∀ a b, dzC n a * dbarzC n b ∈
        Submodule.span ℂ (Set.range (dzC n) * Set.range (dbarzC n)) := fun a b =>
      Submodule.subset_span ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have key2 : ∀ a b, dbarzC n a * dzC n b ∈
        Submodule.span ℂ (Set.range (dzC n) * Set.range (dbarzC n)) := fun a b => by
      rw [anti]; exact neg_mem (key _ _)
    rintro _ ⟨_, ⟨a, b, rfl | rfl⟩, rfl⟩
    · have h : complexify n (alphaClass n a b) =
          (1/2 : ℂ) • (dzC n a * dbarzC n b + dbarzC n a * dzC n b) := by
        rw [dz_mul, dbarz_mul]; module
      rw [SetLike.mem_coe, h]
      exact Submodule.smul_mem _ _ (add_mem (key _ _) (key2 _ _))
    · have h : complexify n (betaClass n a b) =
          (-Complex.I/2 : ℂ) • (dzC n a * dbarzC n b - dbarzC n a * dzC n b) := by
        have h1 : -Complex.I / 2 * 2 * Complex.I = 1 := by
          linear_combination -Complex.I_mul_I
        rw [dz_mul, dbarz_mul, add_sub_sub_cancel, ← two_smul ℂ, smul_smul, smul_smul, h1,
          one_smul]
      rw [SetLike.mem_coe, h]
      exact Submodule.smul_mem _ _ (sub_mem (key _ _) (key2 _ _))

/-- inverse on 1-forms -/
noncomputable def psi1 (n : ℕ) : H1C n →ₗ[ℂ] ℂ ⊗[ℚ] CohomQ n :=
  ∑ i, (LinearMap.proj i : H1C n →ₗ[ℂ] ℂ).smulRight
    ((1 : ℂ) ⊗ₜ[ℚ] (ExteriorAlgebra.ι ℚ (Pi.single i 1 : H1Q n)))

lemma psi1_apply (n : ℕ) (v : H1C n) : psi1 n v =
    ∑ i, v i • ((1 : ℂ) ⊗ₜ[ℚ] (ExteriorAlgebra.ι ℚ (Pi.single i 1 : H1Q n))) := by
  simp [psi1]

lemma psi1_sq (n : ℕ) (v : H1C n) : psi1 n v * psi1 n v = 0 := by
  have h2 : psi1 n v * psi1 n v + psi1 n v * psi1 n v = 0 := by
    rw [psi1_apply, Finset.sum_mul_sum]
    nth_rewrite 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v j), ← smul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.tmul_zero, smul_zero]
  rw [← two_smul ℂ] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- inverse of the complexification -/
noncomputable def psi (n : ℕ) : CohomC n →ₐ[ℂ] ℂ ⊗[ℚ] CohomQ n :=
  ExteriorAlgebra.lift ℂ ⟨psi1 n, psi1_sq n⟩

lemma psi_iota (n : ℕ) (v : H1C n) : psi n (ExteriorAlgebra.ι ℂ v) = psi1 n v :=
  ExteriorAlgebra.lift_ι_apply ℂ _ _ v

lemma psi_complexify (n : ℕ) (x : CohomQ n) : psi n (complexify n x) = (1 : ℂ) ⊗ₜ[ℚ] x := by
  have h : ((psi n).restrictScalars ℚ).comp (complexify n) =
      (Algebra.TensorProduct.includeRight : CohomQ n →ₐ[ℚ] ℂ ⊗[ℚ] CohomQ n) := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.pi_ext'
    intro i
    apply LinearMap.ext_ring
    change psi n (complexify n (ExteriorAlgebra.ι ℚ (Pi.single i 1 : H1Q n))) =
      (1 : ℂ) ⊗ₜ[ℚ] (ExteriorAlgebra.ι ℚ (Pi.single i 1 : H1Q n))
    rw [complexify_iota, psi_iota, psi1_apply, Finset.sum_eq_single i]
    · simp [castH1]
    · intro j _ hj
      simp [castH1, hj]
    · simp
  exact DFunLike.congr_fun h x

lemma descent (n : ℕ) (S : Set (CohomQ n)) (x : CohomQ n)
    (hx : complexify n x ∈ Submodule.span ℂ (complexify n '' S)) : x ∈ Submodule.span ℚ S := by
  let L : CohomC n →ₗ[ℂ] ℂ ⊗[ℚ] (CohomQ n ⧸ Submodule.span ℚ S) :=
    ((Submodule.span ℚ S).mkQ.baseChange ℂ).comp (psi n).toLinearMap
  have hL : ∀ y, L (complexify n y) = (1 : ℂ) ⊗ₜ[ℚ] (Submodule.span ℚ S).mkQ y := by
    intro y
    simp only [L, LinearMap.comp_apply, AlgHom.toLinearMap_apply, psi_complexify,
      LinearMap.baseChange_tmul]
  have hle : Submodule.span ℂ (complexify n '' S) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have h0 : (Submodule.span ℚ S).mkQ s = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hs)
    rw [SetLike.mem_coe, LinearMap.mem_ker, hL, h0, TensorProduct.tmul_zero]
  have h0 := LinearMap.mem_ker.1 (hle hx)
  rw [hL] at h0
  have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := ℚ) (B := ℂ)
    (CohomQ n ⧸ Submodule.span ℚ S)
  have := hinj (h0.trans (TensorProduct.tmul_zero _ _).symm)
  exact (Submodule.Quotient.mk_eq_zero _).1 this

lemma first (n k : ℕ) :
    hodgeClasses n k = (Submodule.span ℚ (divisorCycleClasses n)) ^ k := by
  have h : hodgeSubspace n k k =
      Submodule.span ℂ (complexify n '' (divisorCycleClasses n ^ k)) := by
    rw [hodge_eq, ← (comm n).mul_pow, span_eq, Submodule.span_pow, Set.image_pow]
  rw [Submodule.span_pow]
  apply le_antisymm
  · intro x hx
    apply descent
    rw [← h]
    exact hx
  · rw [Submodule.span_le]
    intro x hx
    change complexify n x ∈ hodgeSubspace n k k
    rw [h]
    exact Submodule.subset_span ⟨x, hx, rfl⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04695.main := by
  intro n k
  rw [OMA_Helpers.kFold_eq, OMA_Helpers.kFold_eq, Submodule.span_eq, OMA_Helpers.first,
    OMA_Helpers.first, pow_one]
  exact ⟨rfl, rfl⟩
