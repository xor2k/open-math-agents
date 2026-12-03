import OMAStatements.S_mo_478074
import Mathlib

namespace P478074
open OMA.S_mo_478074 MeasureTheory Filter

def pathOf (S : Finset ℕ) : Path := fun i => decide (i ∈ S)

lemma tendsto_of_inf (x : Path) (h : ¬ ∃ N, ∀ n ≥ N, x n = false) :
    Tendsto (total x) atTop atTop := by
  have hmono : Monotone (total x) := by
    apply monotone_nat_of_le_succ
    intro n
    unfold total
    rw [Finset.sum_range_succ]
    exact Nat.le_add_right _ _
  apply tendsto_atTop_atTop_of_monotone hmono
  intro K
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨n, hn⟩ := ih
    push Not at h
    obtain ⟨m, hm, hxm⟩ := h n
    refine ⟨m + 1, ?_⟩
    have h1 : total x (m + 1) = total x m + 1 := by
      unfold total
      rw [Finset.sum_range_succ]
      simp only [Bool.not_eq_false] at hxm
      simp [hxm]
    have h2 := hmono hm
    omega

lemma bad_sub (x : Path) (h : ∃ N, ∀ n ≥ N, x n = false) : ∃ S : Finset ℕ, x = pathOf S := by
  obtain ⟨N, hN⟩ := h
  refine ⟨(Finset.range N).filter (fun i => x i = true), ?_⟩
  funext i
  unfold pathOf
  by_cases hi : i < N
  · cases hx : x i <;> simp [hx, hi]
  · have := hN i (by omega)
    simp [this, hi]

end P478074

open OMA.S_mo_478074 P478074 MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_478074.main := by
  intro σ hσ hσ01 μ _ hμ
  have single : ∀ S : Finset ℕ, μ {pathOf S} = 0 := by
    intro S
    set y := pathOf S with hy
    obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, y n = false := by
      refine ⟨S.sup id + 1, fun n hn => ?_⟩
      simp only [hy, pathOf, decide_eq_false_iff_not]
      intro hmem
      have := Finset.le_sup (f := id) hmem
      simp at this
      omega
    have hθ : ∀ M, theta σ y N ≤ theta σ y (N + M) := by
      intro M
      induction M with
      | zero => exact le_rfl
      | succ M ih =>
        rw [← add_assoc]
        show theta σ y N ≤ theta σ y (N + M) + 2 * (σ (theta σ y (N + M)) -
          (if y (N + M) then 1 else 0))
        rw [hN (N + M) (by omega)]
        have := (hσ01 (theta σ y (N + M))).1
        simp only [Bool.false_eq_true, if_false, sub_zero]
        linarith
    set c := σ (theta σ y N) with hc
    have hc0 : 0 < c := (hσ01 _).1
    have hc1 : c < 1 := (hσ01 _).2
    have hbound : ∀ M, μ.real (cylinder y (N + M)) ≤ (1 - c) ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [← add_assoc, hμ y (N + M), hN (N + M) (by omega)]
        simp only [Bool.false_eq_true, if_false]
        have h1 : σ (theta σ y N) ≤ σ (theta σ y (N + M)) := hσ (hθ M)
        have h2 := (hσ01 (theta σ y (N + M))).2
        have h3 : 0 ≤ μ.real (cylinder y (N + M)) := measureReal_nonneg
        rw [pow_succ]
        calc μ.real (cylinder y (N + M)) * (1 - σ (theta σ y (N + M)))
            ≤ (1 - c) ^ M * (1 - σ (theta σ y (N + M))) :=
              mul_le_mul_of_nonneg_right ih (by linarith)
          _ ≤ (1 - c) ^ M * (1 - c) :=
              mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
    have hsub : ∀ M, μ.real {y} ≤ (1 - c) ^ M := by
      intro M
      refine le_trans (measureReal_mono ?_) (hbound M)
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      intro i _
      rfl
    have hlim : Tendsto (fun M : ℕ => (1 - c) ^ M) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have h0 : μ.real {y} ≤ 0 := ge_of_tendsto' hlim hsub
    have h0' : μ.real {y} = 0 := le_antisymm h0 measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h0'
  rw [ae_iff]
  apply measure_mono_null (t := ⋃ S : Finset ℕ, {pathOf S})
  · intro x hx
    have : ∃ N, ∀ n ≥ N, x n = false := by
      by_contra h
      exact hx (tendsto_of_inf x h)
    obtain ⟨S, rfl⟩ := bad_sub x this
    exact Set.mem_iUnion.2 ⟨S, rfl⟩
  · exact measure_iUnion_null single
