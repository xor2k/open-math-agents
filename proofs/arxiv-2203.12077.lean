import OMAStatements.S_arxiv_2203_12077

open scoped BigOperators
open OMA.S_arxiv_2203_12077

private def weightCount (shift : Point → Bool) (w : ℕ) : ℕ :=
  (Finset.univ.filter fun a ↦ weight shift a = w).card

private theorem sumByWeight {R : Type*} [CommSemiring R] (θ₀ θ₁ : R)
    (shift : Point → Bool) (weights : Finset ℕ)
    (h : ∀ a, weight shift a ∈ weights) :
    thetaOfTranslate shift θ₀ θ₁ =
      ∑ w ∈ weights, (weightCount shift w : R) * (θ₀ ^ (16 - w) * θ₁ ^ w) := by
  unfold thetaOfTranslate
  rw [← Finset.sum_fiberwise_of_maps_to' (fun a _ ↦ h a)
    (fun w ↦ θ₀ ^ (16 - w) * θ₁ ^ w)]
  simp only [Finset.sum_const, nsmul_eq_mul, weightCount]

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_12077.main := by
  intro R _ θ₀ θ₁
  have h₀ : ∀ a, weight (fun _ ↦ false) a ∈ ({0, 8, 16} : Finset ℕ) := by decide
  have h₁ : ∀ a, weight plane₁ a ∈ ({4, 8, 12} : Finset ℕ) := by decide
  have h₂ : ∀ a, weight (fun p ↦ plane₁ p ^^ plane₂ p) a ∈ ({6, 10} : Finset ℕ) := by decide
  constructor
  · rw [sumByWeight θ₀ θ₁ _ _ h₀]
    norm_num [Finset.sum_insert, Finset.mem_insert,
      show weightCount (fun _ ↦ false) 0 = 1 by decide,
      show weightCount (fun _ ↦ false) 8 = 30 by decide,
      show weightCount (fun _ ↦ false) 16 = 1 by decide]
    ring
  · rw [sumByWeight θ₀ θ₁ _ _ h₁, sumByWeight θ₀ θ₁ _ _ h₂]
    norm_num [Finset.sum_insert, Finset.mem_insert,
      show weightCount plane₁ 4 = 4 by decide,
      show weightCount plane₁ 8 = 24 by decide,
      show weightCount plane₁ 12 = 4 by decide,
      show weightCount (fun p ↦ plane₁ p ^^ plane₂ p) 6 = 16 by decide,
      show weightCount (fun p ↦ plane₁ p ^^ plane₂ p) 10 = 16 by decide]
    ring
