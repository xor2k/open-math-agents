import OMAStatements.S_mo_377343
import Mathlib

namespace OMA.S_mo_377343.Aux

lemma key {n : ℕ} (c x : Fin n → ℚ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (h : ∑ i, c i * x i = ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i) :
    (∀ i, 0 < c i → x i = 1) ∧ (∀ i, c i < 0 → x i = 0) := by
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i = ∑ i, max (c i) 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hc : 0 < c i
    · simp [hc, hc.le]
    · simp [hc, not_lt.mp hc]
  have hle : ∀ i ∈ Finset.univ, c i * x i ≤ max (c i) 0 := by
    intro i _
    rcases hx i with h0 | h1
    · simp [h0]
    · simp [h1]
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (h.trans h2)
  constructor
  · intro i hi
    have := heq i (Finset.mem_univ i)
    rcases hx i with h0 | h1
    · simp [h0, hi.le] at this; linarith
    · exact h1
  · intro i hi
    have := heq i (Finset.mem_univ i)
    rcases hx i with h0 | h1
    · exact h0
    · simp [h1, hi.le] at this; linarith

lemma zero {n : ℕ} (c x : Fin n → ℚ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hc : ∀ i, 0 ≤ c i) (h : ∑ i, c i * x i = 0) : ∀ i, 0 < c i → x i = 0 := by
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ c i * x i := by
    intro i _
    rcases hx i with h0 | h1
    · simp [h0]
    · simp [h1, hc i]
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h
  intro i hi
  have := this i (Finset.mem_univ i)
  rcases hx i with h0 | h1
  · exact h0
  · simp [h1] at this; linarith

end OMA.S_mo_377343.Aux

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hs
  refine ⟨fun h => OMA.S_mo_377343.Aux.key c x hx (hs.trans h), ?_, ?_, ?_⟩
  · intro h
    have := OMA.S_mo_377343.Aux.key (fun i => - c i) x hx (by
      have e1 : ∑ i, -c i * x i = -r := by
        rw [← hs, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, h, ← Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases hc : c i < 0
        · simp [hc, hc.not_gt, neg_pos.mpr hc]
        · have : ¬ (0 < -c i) := by linarith [not_lt.mp hc]
          simp [hc, this])
    obtain ⟨a, b⟩ := this
    exact ⟨fun i hi => a i (by linarith), fun i hi => b i (by linarith)⟩
  · intro h0 hc
    exact OMA.S_mo_377343.Aux.zero c x hx hc (hs.trans h0)
  · intro h0 hc
    have e1 : ∑ i, -c i * x i = 0 := by
      have : ∑ i, -c i * x i = -∑ i, c i * x i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hs, h0, neg_zero]
    have := OMA.S_mo_377343.Aux.zero (fun i => -c i) x hx (fun i => by linarith [hc i]) e1
    intro i hi
    exact this i (by linarith)
