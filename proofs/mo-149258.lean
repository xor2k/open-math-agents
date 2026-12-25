import OMAStatements.S_mo_149258

open OMA.S_mo_149258

namespace OMA.P149258

variable {ι : Type} [Fintype ι] (M : ι → ι → ℚ) (m : ι → ℚ)

theorem key (hsymm : ∀ i j, M i j = M j i) (hm : ∀ i, 0 < m i) (hfib : ∀ i, ∑ j, M i j * m j = 0)
    (a : ι → ℚ) :
    ∑ i, ∑ j, M i j * m i * m j * (a i / m i - a j / m j) ^ 2 =
      -2 * ∑ i, ∑ j, a i * M i j * a j := by
  have e : ∀ i j, M i j * m i * m j * (a i / m i - a j / m j) ^ 2 =
      m i * (a i / m i) ^ 2 * (M i j * m j) + m j * (a j / m j) ^ 2 * (M j i * m i) -
        2 * (a i * M i j * a j) := by
    intro i j
    have hi : m i ≠ 0 := (hm i).ne'
    have hj : m j ≠ 0 := (hm j).ne'
    rw [hsymm j i]
    field_simp
    ring
  have h1 : ∑ i, ∑ j, m i * (a i / m i) ^ 2 * (M i j * m j) = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [← Finset.mul_sum, hfib, mul_zero])
  have h2 : ∑ i, ∑ j, m j * (a j / m j) ^ 2 * (M j i * m i) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun j _ => by rw [← Finset.mul_sum, hfib, mul_zero])
  have h3 : ∑ i, ∑ j, 2 * (a i * M i j * a j) = 2 * ∑ i, ∑ j, a i * M i j * a j := by
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => e i j))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring

theorem term_nonneg (hpos : ∀ i j, i ≠ j → 0 ≤ M i j) (hm : ∀ i, 0 < m i) (a : ι → ℚ) (i j : ι) :
    0 ≤ M i j * m i * m j * (a i / m i - a j / m j) ^ 2 := by
  by_cases h : i = j
  · subst h
    rw [sub_self]
    simp
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hpos i j h) (hm i).le) (hm j).le) (sq_nonneg _)

theorem kernel (hsymm : ∀ i j, M i j = M j i) (hpos : ∀ i j, i ≠ j → 0 ≤ M i j) (hm : ∀ i, 0 < m i)
    (hfib : ∀ i, ∑ j, M i j * m j = 0)
    (hconn : ∀ S : Set ι, S.Nonempty → S ≠ Set.univ → ∃ i ∈ S, ∃ j, j ∉ S ∧ M i j ≠ 0)
    (a : ι → ℚ) (hQ : ∑ i, ∑ j, a i * M i j * a j = 0) : ∃ c : ℚ, ∀ i, a i = c * m i := by
  have h0 : ∑ i, ∑ j, M i j * m i * m j * (a i / m i - a j / m j) ^ 2 = 0 := by
    rw [key M m hsymm hm hfib a, hQ, mul_zero]
  have h1 : ∀ i, ∑ j, M i j * m i * m j * (a i / m i - a j / m j) ^ 2 = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => term_nonneg M m hpos hm a i j))).1 h0 i
      (Finset.mem_univ i)
  have h2 : ∀ i j, M i j * m i * m j * (a i / m i - a j / m j) ^ 2 = 0 := fun i j =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => term_nonneg M m hpos hm a i j)).1 (h1 i) j
      (Finset.mem_univ j)
  have h3 : ∀ i j, M i j ≠ 0 → a i / m i = a j / m j := by
    intro i j hM
    rcases mul_eq_zero.1 (h2 i j) with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hM (hm i).ne') (hm j).ne')
    · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h)
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun i => isEmptyElim i⟩
  · obtain ⟨i0⟩ := hι
    have hall : ∀ i, a i / m i = a i0 / m i0 := by
      by_contra hne
      push_neg at hne
      obtain ⟨i1, hi1⟩ := hne
      have hSne : ({i | a i / m i = a i0 / m i0} : Set ι).Nonempty := ⟨i0, rfl⟩
      have hSu : ({i | a i / m i = a i0 / m i0} : Set ι) ≠ Set.univ := by
        intro hu
        have h5 : i1 ∈ ({i | a i / m i = a i0 / m i0} : Set ι) := by
          rw [hu]
          exact Set.mem_univ i1
        exact hi1 h5
      obtain ⟨i, hiS, j, hjS, hMij⟩ := hconn _ hSne hSu
      exact hjS ((h3 i j hMij).symm.trans hiS)
    exact ⟨a i0 / m i0, fun i => (div_eq_iff (hm i).ne').1 (hall i)⟩

end OMA.P149258

open OMA.P149258

theorem OMA.solution : type_of% @OMA.S_mo_149258.main := by
  intro ι _ M m hsymm hpos hm hfib hconn
  have hker : ∀ a : ι → ℚ, ∑ i, ∑ j, a i * M i j * a j = 0 ↔ ∃ c : ℚ, ∀ i, a i = c * m i := by
    intro a
    constructor
    · exact kernel M m hsymm hpos hm hfib hconn a
    · rintro ⟨c, hc⟩
      apply Finset.sum_eq_zero
      intro i _
      have h1 : ∀ j, a i * M i j * a j = (c * m i * c) * (M i j * m j) := fun j => by
        rw [hc i, hc j]
        ring
      rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.mul_sum, hfib, mul_zero]
  refine ⟨?_, hker, ?_⟩
  · intro a
    have h1 := key M m hsymm hm hfib a
    have h2 : 0 ≤ ∑ i, ∑ j, M i j * m i * m j * (a i / m i - a j / m j) ^ 2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => term_nonneg M m hpos hm a i j))
    linarith
  · intro a hnef
    apply (hker a).1
    have hz : ∑ i, m i * ∑ j, M i j * a j = 0 := by
      calc ∑ i, m i * ∑ j, M i j * a j = ∑ i, ∑ j, m i * (M i j * a j) := by
            simp only [Finset.mul_sum]
        _ = ∑ j, ∑ i, m i * (M i j * a j) := Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero (fun j _ => by
            have h1 : ∀ i, m i * (M i j * a j) = a j * (M j i * m i) := fun i => by
              rw [hsymm j i]
              ring
            rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum, hfib, mul_zero])
    have hMa : ∀ i, ∑ j, M i j * a j = 0 := by
      intro i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (hm i).le (hnef i))).1 hz i (Finset.mem_univ i)
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (hm i).ne'
      · exact h
    apply Finset.sum_eq_zero
    intro i _
    have h1 : ∀ j, a i * M i j * a j = a i * (M i j * a j) := fun j => by ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.mul_sum, hMa i, mul_zero]
