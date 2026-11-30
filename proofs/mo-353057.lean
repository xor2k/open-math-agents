import OMAStatements.S_mo_353057
import Mathlib

namespace OMA.P_mo_353057
open MvPolynomial OMA.S_mo_353057

noncomputable def good (k : Type) [Field k] (Bad : (Fin 2 →₀ ℕ) → Prop) (h0 : ¬ Bad 0)
    (hadd : ∀ a b, Bad (a + b) → Bad a ∨ Bad b) : Subalgebra k (MvPolynomial (Fin 2) k) where
  carrier := {p | ∀ m, Bad m → coeff m p = 0}
  mul_mem' := by
    intro p q hp hq m hm
    classical
    simp only [Set.mem_setOf_eq] at hp hq
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hx' : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [← hx'] at hm
    rcases hadd _ _ hm with h | h
    · rw [hp _ h, zero_mul]
    · rw [hq _ h, mul_zero]
  add_mem' := by
    intro p q hp hq m hm
    simp only [Set.mem_setOf_eq] at hp hq
    rw [coeff_add, hp m hm, hq m hm, add_zero]
  algebraMap_mem' := by
    intro r m hm
    classical
    rw [MvPolynomial.algebraMap_eq, coeff_C, if_neg]
    rintro rfl; exact h0 hm

theorem mem_good {k : Type} [Field k] {Bad : (Fin 2 →₀ ℕ) → Prop} {h0 : ¬ Bad 0}
    {hadd : ∀ a b, Bad (a + b) → Bad a ∨ Bad b} (p : MvPolynomial (Fin 2) k) :
    p ∈ good k Bad h0 hadd ↔ ∀ m, Bad m → coeff m p = 0 := Iff.rfl

theorem mono_mem {k : Type} [Field k] {Bad : (Fin 2 →₀ ℕ) → Prop} {h0 : ¬ Bad 0}
    {hadd : ∀ a b, Bad (a + b) → Bad a ∨ Bad b} (n : Fin 2 →₀ ℕ) (c : k) (hn : ¬ Bad n) :
    monomial n c ∈ good k Bad h0 hadd := by
  classical
  intro m hm
  rw [coeff_monomial, if_neg]
  rintro rfl; exact hn hm

noncomputable def GR (k : Type) [Field k] : Subalgebra k (MvPolynomial (Fin 2) k) :=
  good k (fun m => m 0 = 1) (by simp) (by intro a b h; simp only [Finsupp.add_apply] at h; omega)

noncomputable def GS (k : Type) [Field k] : Subalgebra k (MvPolynomial (Fin 2) k) :=
  good k (fun m => m 0 = 1 ∧ m 1 = 0) (by simp)
    (by intro a b h; simp only [Finsupp.add_apply] at h; omega)

theorem R_le_GR (k : Type) [Field k] : OMA.S_mo_353057.R k ≤ GR k := by
  unfold OMA.S_mo_353057.R
  rw [Algebra.adjoin_le_iff]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · rw [X_pow_eq_monomial]; exact mono_mem _ _ (by simp)
  · rw [X_pow_eq_monomial]; exact mono_mem _ _ (by simp)
  · rw [X]; exact mono_mem _ _ (by simp)

theorem S_le_GS (k : Type) [Field k] : OMA.S_mo_353057.S k ≤ GS k := by
  unfold S
  rw [Algebra.adjoin_le_iff]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [X_pow_eq_monomial]; exact mono_mem _ _ (by simp)
  · rw [X_pow_eq_monomial]; exact mono_mem _ _ (by simp)
  · rw [X]; exact mono_mem _ _ (by simp)
  · rw [X, X, monomial_mul]; exact mono_mem _ _ (by simp)

theorem X0pow_mem (k : Type) [Field k] (a : ℕ) (ha : a ≠ 1) : (X 0 : MvPolynomial (Fin 2) k) ^ a ∈ OMA.S_mo_353057.R k := by
  have h2 : (X 0 : MvPolynomial (Fin 2) k) ^ 2 ∈ OMA.S_mo_353057.R k := Algebra.subset_adjoin (by simp)
  have h3 : (X 0 : MvPolynomial (Fin 2) k) ^ 3 ∈ OMA.S_mo_353057.R k := Algebra.subset_adjoin (by simp)
  rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
  · rw [hb, ← two_mul, pow_mul]; exact pow_mem h2 _
  · have hb1 : 1 ≤ b := by omega
    rw [show a = 3 + 2 * (b - 1) by omega, pow_add, pow_mul]
    exact mul_mem h3 (pow_mem h2 _)

theorem GR_le_R (k : Type) [Field k] : GR k ≤ OMA.S_mo_353057.R k := by
  intro p hp
  rw [as_sum p]
  apply Subalgebra.sum_mem
  intro v hv
  have hv0 : v 0 ≠ 1 := by
    intro h
    exact (mem_support_iff.mp hv) (hp v h)
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  refine mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (X0pow_mem k _ hv0) (pow_mem ?_ _))
  exact Algebra.subset_adjoin (by simp)

theorem unit_iff (k : Type) [Field k] (T : Subalgebra k (MvPolynomial (Fin 2) k))
    (u : MvPolynomial (Fin 2) k) :
    (∃ h : u ∈ T, IsUnit (⟨u, h⟩ : T)) ↔ ∃ c : k, c ≠ 0 ∧ u = C c := by
  constructor
  · rintro ⟨h, hu⟩
    have := hu.map T.val
    simp only [Subalgebra.coe_val] at this
    rw [isUnit_iff_eq_C_of_isReduced] at this
    obtain ⟨r, hr, hr'⟩ := this
    exact ⟨r, hr.ne_zero, hr'⟩
  · rintro ⟨c, hc, rfl⟩
    have hmem : ∀ d : k, (C d : MvPolynomial (Fin 2) k) ∈ T := fun d => T.algebraMap_mem d
    have h : (⟨C c, hmem c⟩ : T) * ⟨C c⁻¹, hmem _⟩ = 1 := by
      apply Subtype.ext
      simp only [MulMemClass.mk_mul_mk, OneMemClass.coe_one]
      rw [← C_mul, mul_inv_cancel₀ hc, C_1]
    exact ⟨hmem c, (Units.mkOfMulEqOne _ _ h).isUnit⟩

end OMA.P_mo_353057

open MvPolynomial OMA.S_mo_353057 OMA.P_mo_353057 in
theorem OMA.solution : type_of% @OMA.S_mo_353057.main := by
  intro k _
  have hRS : OMA.S_mo_353057.R k ≤ OMA.S_mo_353057.S k := by
    unfold OMA.S_mo_353057.R OMA.S_mo_353057.S
    apply Algebra.adjoin_mono
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    tauto
  have hX1 : (X 1 : MvPolynomial (Fin 2) k) ∈ OMA.S_mo_353057.R k := Algebra.subset_adjoin (by simp)
  have hX02 : (X 0 : MvPolynomial (Fin 2) k) ^ 2 ∈ OMA.S_mo_353057.R k := Algebra.subset_adjoin (by simp)
  refine ⟨hRS, ?_, ?_, ?_, ?_, ?_⟩
  · -- integrality
    have hle : OMA.S_mo_353057.S k ≤ (integralClosure (OMA.S_mo_353057.R k) (MvPolynomial (Fin 2) k)).restrictScalars k := by
      unfold S
      rw [Algebra.adjoin_le_iff]
      have hint : ∀ g ∈ OMA.S_mo_353057.R k, IsIntegral (OMA.S_mo_353057.R k) g := fun g hg => by
        have := isIntegral_algebraMap (R := OMA.S_mo_353057.R k) (A := MvPolynomial (Fin 2) k) (x := ⟨g, hg⟩)
        exact this
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      simp only [Subalgebra.coe_restrictScalars, SetLike.mem_coe, mem_integralClosure_iff]
      rcases hp with rfl | rfl | rfl | rfl
      · exact hint _ hX02
      · exact hint _ (Algebra.subset_adjoin (by simp))
      · exact hint _ hX1
      · apply IsIntegral.of_pow (n := 2) two_pos
        apply hint
        rw [mul_pow]
        exact mul_mem hX02 (pow_mem hX1 _)
    intro s hs
    have := hle hs
    simpa [mem_integralClosure_iff] using this
  · intro s _
    refine ⟨s * X 0 ^ 2, ?_, X 0 ^ 2, hX02, pow_ne_zero _ (X_ne_zero _), rfl⟩
    apply GR_le_R
    intro m hm
    classical
    rw [X_pow_eq_monomial, coeff_mul_monomial', if_neg]
    rw [Finsupp.single_le_iff]
    omega
  · intro u
    rw [unit_iff, unit_iff]
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg Subtype.val h
      exact X_ne_zero _ this
    · intro hu
      have := hu.map (OMA.S_mo_353057.R k).val
      simp only [Subalgebra.coe_val] at this
      rw [isUnit_iff_eq_C_of_isReduced] at this
      obtain ⟨r, _, hr⟩ := this
      have := congrArg (coeff (Finsupp.single 1 1)) hr
      change coeff _ (X 1) = coeff _ (C r) at this
      classical
      rw [coeff_X, coeff_C, if_pos rfl, if_neg] at this
      · exact one_ne_zero this
      · intro h
        have := congrArg (fun f => f 1) h
        simp at this
    · have hdiv : ∀ a : OMA.S_mo_353057.R k, (X 1 : MvPolynomial (Fin 2) k) ∣ a.1 → yR k ∣ a := by
        intro a ⟨q, hq⟩
        have hqR : q ∈ OMA.S_mo_353057.R k := by
          apply GR_le_R
          intro m hm
          have h1 := coeff_mul_X m 1 q
          rw [mul_comm, ← hq] at h1
          rw [← h1]
          apply R_le_GR k a.2
          simp only [Finsupp.add_apply, Finsupp.single_apply] at hm ⊢
          simp [hm]
        exact ⟨⟨q, hqR⟩, Subtype.ext hq⟩
      intro a b ⟨c, hc⟩
      have h := congrArg Subtype.val hc
      simp only [MulMemClass.coe_mul] at h
      have hd : (X 1 : MvPolynomial (Fin 2) k) ∣ a.1 * b.1 := ⟨c.1, h⟩
      rcases (X_prime).2.2 _ _ hd with h' | h'
      · exact Or.inl (hdiv a h')
      · exact Or.inr (hdiv b h')
  · intro hp
    have hxy : (X 0 * X 1 : MvPolynomial (Fin 2) k) ∈ OMA.S_mo_353057.S k := Algebra.subset_adjoin (by simp)
    have hx2y : (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) k) ∈ OMA.S_mo_353057.S k :=
      hRS (mul_mem hX02 hX1)
    have hd : yS k ∣ (⟨_, hxy⟩ : OMA.S_mo_353057.S k) * ⟨_, hxy⟩ := by
      refine ⟨⟨_, hx2y⟩, Subtype.ext ?_⟩
      show X 0 * X 1 * (X 0 * X 1) = X 1 * (X 0 ^ 2 * X 1)
      ring
    have h1 : yS k ∣ (⟨_, hxy⟩ : OMA.S_mo_353057.S k) := by
      rcases hp.2.2 _ _ hd with h | h <;> exact h
    obtain ⟨s, hs⟩ := h1
    have h2 := congrArg Subtype.val hs
    simp only [MulMemClass.coe_mul, yS] at h2
    have h3 : s.1 = X 0 := by
      rw [mul_comm] at h2
      exact (mul_left_cancel₀ (X_ne_zero (1 : Fin 2)) h2.symm)
    have h4 := S_le_GS k s.2
    rw [h3] at h4
    have := h4 (Finsupp.single 0 1) (by simp)
    classical
    rw [coeff_X, if_pos rfl] at this
    exact one_ne_zero this
