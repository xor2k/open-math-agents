import OMAStatements.S_mo_497560
import Mathlib

open OMA.S_mo_497560

theorem OMA.solution : type_of% @OMA.S_mo_497560.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Monodromic invariance under (u • x, u⁻¹ • y)
    intro n x y u hu
    have hpair : pair (u • x) (u⁻¹ • y) = pair x y := by
      unfold pair
      refine Finset.sum_congr rfl fun i _ => ?_
      change (u * x i) * (u⁻¹ * y i) = x i * y i
      field_simp [hu]
    exact ⟨hpair, by simp [fsKernel, hpair]⟩
  · -- (2) Positive real scaling & simultaneous negation preserve P
    intro n x y t ht hxy
    have hscaleL : pair ((t : ℂ) • x) y = (t : ℂ) * pair x y := by
      unfold pair
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((t : ℂ) * x i) * y i = (t : ℂ) * (x i * y i)
      ring
    have hscaleR : pair x ((t : ℂ) • y) = (t : ℂ) * pair x y := by
      unfold pair
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change x i * ((t : ℂ) * y i) = (t : ℂ) * (x i * y i)
      ring
    have hneg : pair (-x) (-y) = pair x y := by
      unfold pair
      refine Finset.sum_congr rfl fun i _ => ?_
      change (-x i) * (-y i) = x i * y i
      ring
    have hre : 0 ≤ (pair x y).re := hxy
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ (pair ((t : ℂ) • x) y).re
      rw [hscaleL, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg ht hre
    · change 0 ≤ (pair x ((t : ℂ) • y)).re
      rw [hscaleR, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg ht hre
    · change 0 ≤ (pair (-x) (-y)).re
      rw [hneg]
      exact hre
  · -- (3) Polar cone is a closed convex cone
    intro n S
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x _
      simp [pair]
    · intro y₁ hy₁ y₂ hy₂ x hx
      have hadd : pair x (y₁ + y₂) = pair x y₁ + pair x y₂ := by
        unfold pair
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change x i * (y₁ i + y₂ i) = x i * y₁ i + x i * y₂ i
        ring
      rw [hadd, Complex.add_re]
      exact add_nonneg (hy₁ x hx) (hy₂ x hx)
    · intro t ht y hy x hx
      have hsmul : pair x ((t : ℂ) • y) = (t : ℂ) * pair x y := by
        unfold pair
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change x i * ((t : ℂ) * y i) = (t : ℂ) * (x i * y i)
        ring
      rw [hsmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg ht (hy x hx)
    · have heq : polar S = ⋂ x ∈ S, { y : Fin n → ℂ | 0 ≤ (pair x y).re } := by
        ext y; simp [polar]
      rw [heq]
      refine isClosed_biInter fun x _ => isClosed_le continuous_const ?_
      have hc : Continuous (fun y : Fin n → ℂ => pair x y) := by
        unfold pair
        fun_prop
      exact Complex.continuous_re.comp hc
  · -- (4) Galois connection, bipolar inclusion, antitonicity, triple polar
    intro n S T
    have hcomm : ∀ x y : Fin n → ℂ, pair x y = pair y x := fun x y => by
      unfold pair
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hgal : ∀ A B : Set (Fin n → ℂ), A ⊆ polar B ↔ B ⊆ polar A := by
      intro A B
      constructor
      · intro h b hb a ha
        rw [hcomm]; exact h ha b hb
      · intro h a ha b hb
        rw [hcomm]; exact h hb a ha
    have hanti : ∀ A B : Set (Fin n → ℂ), A ⊆ B → polar B ⊆ polar A :=
      fun _ _ hAB y hy x hx => hy x (hAB hx)
    have hsub : ∀ A : Set (Fin n → ℂ), A ⊆ polar (polar A) :=
      fun A => (hgal A (polar A)).mpr Set.Subset.rfl
    refine ⟨hgal S T, hsub S, hanti S T, ?_⟩
    exact Set.Subset.antisymm (hanti S (polar (polar S)) (hsub S)) (hsub (polar S))
  · -- (5) Orthogonal locus and opposite-sign pairing
    intro n x y
    have hnegL : pair (-x) y = -pair x y := by
      unfold pair
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (-x i) * y i = -(x i * y i)
      ring
    have hnegR : pair x (-y) = -pair x y := by
      unfold pair
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change x i * (-y i) = -(x i * y i)
      ring
    constructor
    · change (0 ≤ (pair x y).re ∧ 0 ≤ (pair (-x) y).re) ↔ (pair x y).re = 0
      rw [hnegL, Complex.neg_re]
      constructor
      · intro h; linarith
      · intro h; exact ⟨by linarith, by linarith⟩
    · change 0 ≤ (pair x (-y)).re ↔ (pair x y).re ≤ 0
      rw [hnegR, Complex.neg_re]
      constructor <;> intro h <;> linarith
  · -- (6) Direct-sum compatibility on Fin m ⊕ Fin n
    intro m n x₁ y₁ x₂ y₂
    have hsplit : (∑ i : Fin m ⊕ Fin n, Sum.elim x₁ x₂ i * Sum.elim y₁ y₂ i) =
        pair x₁ y₁ + pair x₂ y₂ := by
      rw [Fintype.sum_sum_type]
      simp [pair]
    refine ⟨hsplit, fun h1 h2 => ?_⟩
    rw [hsplit, Complex.add_re]
    exact add_nonneg h1 h2
