import OMAStatements.S_mo_26961
import Mathlib

namespace OMA.Sol26961
open OMA.S_mo_26961

lemma vz (L : ℕ) (p : ℕ → ℝ) : ∀ n j, L ≤ j → visits L p n j = 0 := by
  intro n j hj
  cases n with
  | zero => simp [visits]
  | succ n => simp [visits, not_lt.mpr hj]

lemma vnn (L : ℕ) (p : ℕ → ℝ) (hp : ∀ j < L, 0 < p j ∧ p j ≤ 1) :
    ∀ n j, 0 ≤ visits L p n j := by
  intro n
  induction n with
  | zero => intro j; simp [visits]
  | succ n ih =>
    intro j
    by_cases hj : j < L
    · have hr : 0 ≤ (1 - p (j+1)) * visits L p n (j+1) := by
        by_cases hj1 : j + 1 < L
        · exact mul_nonneg (by linarith [(hp _ hj1).2]) (ih _)
        · rw [vz L p n _ (by omega)]; simp
      have hl : 0 ≤ (if j = 0 then 1 + (1 - p 0) * visits L p n 0
          else p (j-1) * visits L p n (j-1)) := by
        split_ifs with h0
        · subst h0
          have := hp 0 hj
          have := ih 0
          nlinarith [this]
        · exact mul_nonneg (hp _ (by omega)).1.le (ih _)
      simp only [visits, if_pos hj]
      linarith
    · simp [visits, hj]

lemma eqn (L : ℕ) (p m : ℕ → ℝ)
    (hm : ∀ j, Filter.Tendsto (fun n => visits L p n j) Filter.atTop (nhds (m j))) :
    ∀ j < L, m j = (if j = 0 then 1 + (1 - p 0) * m 0 else p (j-1) * m (j-1)) +
      (1 - p (j+1)) * m (j+1) := by
  intro j hj
  have hT : Filter.Tendsto (fun n => visits L p (n+1) j) Filter.atTop (nhds (m j)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 (hm j)
  have hT2 : Filter.Tendsto (fun n => visits L p (n+1) j) Filter.atTop
      (nhds ((if j = 0 then 1 + (1 - p 0) * m 0 else p (j-1) * m (j-1)) +
        (1 - p (j+1)) * m (j+1))) := by
    simp only [visits, if_pos hj]
    have a1 : Filter.Tendsto (fun n => visits L p n (j+1)) Filter.atTop (nhds (m (j+1))) := hm _
    have a0 : Filter.Tendsto (fun n => visits L p n (j-1)) Filter.atTop (nhds (m (j-1))) := hm _
    have a00 : Filter.Tendsto (fun n => visits L p n 0) Filter.atTop (nhds (m 0)) := hm _
    by_cases h0 : j = 0
    · simp only [if_pos h0]
      exact (tendsto_const_nhds.add (tendsto_const_nhds.mul a00)).add (tendsto_const_nhds.mul a1)
    · simp only [if_neg h0]
      exact (tendsto_const_nhds.mul a0).add (tendsto_const_nhds.mul a1)
  exact tendsto_nhds_unique hT hT2

theorem main_aux : ∀ (L : ℕ) (p m : ℕ → ℝ),
    (∀ j < L, 0 < p j ∧ p j ≤ 1) →
    (∀ j, Filter.Tendsto (fun n => visits L p n j) Filter.atTop (nhds (m j))) →
    ∀ j < L, p j = (1 + (1 - p (j+1)) * m (j+1)) / m j := by
  intro L p m hp hm
  have hmL : ∀ j, L ≤ j → m j = 0 := by
    intro j hj
    have : Filter.Tendsto (fun n => visits L p n j) Filter.atTop (nhds 0) := by
      simp only [vz L p _ j hj]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hm j) this
  have hmnn : ∀ j, 0 ≤ m j := fun j =>
    ge_of_tendsto (hm j) (Filter.Eventually.of_forall fun n => vnn L p hp n j)
  have key : ∀ j < L, p j * m j = 1 + (1 - p (j+1)) * m (j+1) := by
    intro j
    induction j with
    | zero =>
      intro h
      have := eqn L p m hm 0 h
      simp only [if_true] at this
      linarith
    | succ k ih =>
      intro h
      have h1 := eqn L p m hm (k+1) h
      have h2 := ih (by omega)
      simp only [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel] at h1
      linarith
  intro j hj
  have hk := key j hj
  have hpos : 1 ≤ 1 + (1 - p (j+1)) * m (j+1) := by
    by_cases hj1 : j + 1 < L
    · have := mul_nonneg (by linarith [(hp _ hj1).2] : 0 ≤ 1 - p (j+1)) (hmnn (j+1))
      linarith
    · rw [hmL (j+1) (by omega)]; simp
  have hmj : m j ≠ 0 := by
    intro h; rw [h] at hk; linarith
  rw [← hk]; field_simp

end OMA.Sol26961

theorem OMA.solution : type_of% @OMA.S_mo_26961.main := OMA.Sol26961.main_aux
