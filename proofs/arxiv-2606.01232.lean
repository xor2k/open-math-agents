import OMAStatements.S_arxiv_2606_01232
import Mathlib

namespace OMA_Helpers
open Finset

lemma key1 {n : ℕ} (r : Fin n → ℝ) :
    (n:ℝ) * (∑ j, r j ^ 4) - (∑ j, r j ^ 2) ^ 2 = (1/2) * ∑ i, ∑ j, (r i ^ 2 - r j ^ 2) ^ 2 := by
  have : ∀ i j : Fin n, (r i ^ 2 - r j ^ 2) ^ 2 = r i ^ 4 - 2 * (r i ^ 2 * r j ^ 2) + r j ^ 4 := by
    intro i j; ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sq (∑ j, r j ^ 2)]
  ring

lemma key2 {n : ℕ} (r : Fin n → ℝ) :
    (∑ j, r j ^ 2) ^ 2 - (∑ j, r j ^ 4) = ∑ i, r i ^ 2 * ((∑ j, r j ^ 2) - r i ^ 2) := by
  have : ∀ i : Fin n, r i ^ 2 * ((∑ j, r j ^ 2) - r i ^ 2) = r i ^ 2 * (∑ j, r j ^ 2) - r i ^ 4 := by
    intro i; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [sq (∑ j, r j ^ 2)]

lemma pair_le {n : ℕ} (r : Fin n → ℝ) (j k : Fin n) (h : j ≠ k) :
    r j ^ 2 + r k ^ 2 ≤ ∑ i, r i ^ 2 := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => r i ^ 2)
    (Finset.subset_univ {j, k}) (fun i _ _ => sq_nonneg _)
  rwa [Finset.sum_pair h] at this

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_01232.main := by
  intro n r hr
  obtain ⟨k, hk⟩ : ∃ k, r k ≠ 0 := by
    by_contra h
    exact hr (funext (fun i => by_contra (fun h' => h ⟨i, h'⟩)))
  have hn : 0 < n := Fin.pos k
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hS2 : 0 < ∑ j, r j ^ 2 := lt_of_lt_of_le (by positivity)
    (Finset.single_le_sum (f := fun j => r j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k))
  have hS4 : 0 ≤ ∑ j, r j ^ 4 := Finset.sum_nonneg (fun j _ => by positivity)
  have hA := OMA_Helpers.key1 r
  have hB := OMA_Helpers.key2 r
  have hAn : 0 ≤ ∑ i, ∑ j, (r i ^ 2 - r j ^ 2) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hBn : ∀ i, 0 ≤ r i ^ 2 * ((∑ j, r j ^ 2) - r i ^ 2) := by
    intro i
    apply mul_nonneg (sq_nonneg _)
    have := Finset.single_le_sum (f := fun j => r j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  have hBs : 0 ≤ ∑ i, r i ^ 2 * ((∑ j, r j ^ 2) - r i ^ 2) := Finset.sum_nonneg (fun i _ => hBn i)
  have hS2sq : 0 < (∑ j, r j ^ 2) ^ 2 := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold OMA.S_arxiv_2606_01232.ipr
    rw [le_div_iff₀ hS2sq]; linarith
  · unfold OMA.S_arxiv_2606_01232.ipr
    rw [div_eq_one_iff_eq hS2sq.ne']
    constructor
    · intro h i j
      have h0 : ∑ i, ∑ j, (r i ^ 2 - r j ^ 2) ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))] at h0
      have h1 := h0 i (Finset.mem_univ _)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)] at h1
      have h2 := h1 j (Finset.mem_univ _)
      have : r i ^ 2 = r j ^ 2 := by nlinarith [sq_nonneg (r i ^ 2 - r j ^ 2)]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).1 this
    · intro h
      have : ∑ i, ∑ j, (r i ^ 2 - r j ^ 2) ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        have := (sq_eq_sq_iff_abs_eq_abs _ _).2 (h i j)
        rw [this]; ring
      linarith
  · unfold OMA.S_arxiv_2606_01232.ipr
    rw [div_le_iff₀ hS2sq]; nlinarith
  · unfold OMA.S_arxiv_2606_01232.ipr
    rw [div_eq_iff hS2sq.ne']
    constructor
    · intro h
      have h0 : ∑ i, r i ^ 2 * ((∑ j, r j ^ 2) - r i ^ 2) = 0 := by nlinarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hBn i)] at h0
      refine ⟨k, hk, ?_⟩
      intro j hj
      by_contra hjk
      have h1 := h0 j (Finset.mem_univ _)
      have h2 := h0 k (Finset.mem_univ _)
      have hj2 : 0 < r j ^ 2 := by positivity
      have hk2 : 0 < r k ^ 2 := by positivity
      have e1 : ∑ i, r i ^ 2 = r j ^ 2 := by
        rcases mul_eq_zero.1 h1 with h | h
        · linarith
        · linarith
      have e2 : ∑ i, r i ^ 2 = r k ^ 2 := by
        rcases mul_eq_zero.1 h2 with h | h
        · linarith
        · linarith
      have := OMA_Helpers.pair_le r j k hjk
      linarith
    · rintro ⟨j, hj, huniq⟩
      have h2 : ∑ i, r i ^ 2 = r j ^ 2 := by
        rw [Finset.sum_eq_single j]
        · intro b _ hb
          by_contra hne
          exact hb (huniq b (fun h => hne (by rw [h]; ring)))
        · simp
      have h4 : ∑ i, r i ^ 4 = r j ^ 4 := by
        rw [Finset.sum_eq_single j]
        · intro b _ hb
          by_contra hne
          exact hb (huniq b (fun h => hne (by rw [h]; ring)))
        · simp
      rw [h2, h4]; ring
  · intro c hc
    unfold OMA.S_arxiv_2606_01232.ipr
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    field_simp
  · intro d D hd hD
    unfold OMA.S_arxiv_2606_01232.ipr
    have hDpos : 0 < D := lt_of_lt_of_le (hd k) (hD k)
    have : (n:ℝ) * (∑ j, r j ^ 4) / (∑ j, r j ^ 2) ^ 2 * (∑ j, r j ^ 2) / (n * D)
        = (∑ j, r j ^ 4 / D) / (∑ j, r j ^ 2) := by
      rw [← Finset.sum_div]
      field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ hS2.le
    apply Finset.sum_le_sum
    intro j _
    exact div_le_div_of_nonneg_left (by positivity) (hd j) (hD j)
