import OMAStatements.S_arxiv_2607_24637
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_24637.main := by
  intro X Y _ _ _ _ P Q f π hP hQ hf hlump hπ
  intro μ
  obtain ⟨hnn, hsum, hst⟩ := hπ
  have hfib : ∀ y, μ y = ∑ x ∈ Finset.univ.filter (fun x => f x = y), π x := fun _ => rfl
  have hμnn : ∀ y, 0 ≤ μ y := fun y => Finset.sum_nonneg (fun x _ => hnn x)
  have hμsum : ∑ y, μ y = 1 := by
    simp only [hfib]
    rw [Finset.sum_fiberwise]
    exact hsum
  have hμst : Matrix.vecMul μ Q = μ := by
    funext y
    simp only [Matrix.vecMul, dotProduct]
    have h1 : ∀ y', μ y' * Q y' y = ∑ x ∈ Finset.univ.filter (fun x => f x = y'), π x * Q (f x) y := by
      intro y'
      rw [hfib, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    simp only [h1]
    rw [Finset.sum_fiberwise (Finset.univ : Finset X) f (fun x => π x * Q (f x) y)]
    have h2 : ∀ x, π x * Q (f x) y = ∑ z ∈ Finset.univ.filter (fun z => f z = y), π x * P x z := by
      intro x
      rw [← hlump x y, Finset.mul_sum]
    simp only [h2]
    rw [Finset.sum_comm]
    have h3 : ∀ z, ∑ x, π x * P x z = π z := by
      intro z
      have := congrFun hst z
      simpa [Matrix.vecMul, dotProduct] using this
    simp only [h3]
    rfl
  refine ⟨⟨hμnn, hμsum, hμst⟩, ?_, ?_⟩
  · intro hu y
    rw [hfib]
    simp [hu, Finset.sum_const, div_eq_mul_inv]
  · intro ν hν huniq
    have hμ : OMA.S_arxiv_2607_24637.Stationary Q μ := ⟨hμnn, hμsum, hμst⟩
    exact (huniq μ hμ).symm ▸ rfl
