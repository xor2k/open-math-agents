import OMAStatements.S_mo_394189
import Mathlib

namespace P394189
open OMA.S_mo_394189

lemma forward {V : Type*} [Fintype V] [DecidableEq V] (E : V → V → Prop) (v : V) (p : V → ℝ)
    (h : ReductionExists E v p) :
    (0 < ∑ i : Retained v, p i.1) ∧ (∀ i : Retained v, ∃ j : Retained v, reducedEdges E v i j) := by
  obtain ⟨D, q, hq, c, hc, hqc⟩ := h
  refine ⟨?_, ?_⟩
  · have h1 := hq.1.2
    simp only [hqc] at h1
    rw [← Finset.mul_sum] at h1
    by_contra hle
    push Not at hle
    have : c * ∑ i : Retained v, p i.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hle
    linarith
  · intro i
    by_contra hno
    push Not at hno
    have hs := Matrix.sum_row_of_mem_rowStochastic D.stochastic_weights i
    have : ∑ j, D.weights i j = 0 := Finset.sum_eq_zero (fun j _ => D.supported i j (hno j))
    linarith

end P394189

open OMA.S_mo_394189 P394189 in
theorem OMA.solution : type_of% @OMA.S_mo_394189.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ E D p hp v
    refine ⟨forward E v p, ?_⟩
    rintro ⟨hpos, hedge⟩
    classical
    set s := ∑ i : Retained v, p i.1 with hs
    let ch : Retained v → Retained v := fun i => (hedge i).choose
    let q : Retained v → ℝ := fun i => p i.1 / s
    have hq : Probability q := by
      refine ⟨fun i => div_nonneg (hp.1.1 _) hpos.le, ?_⟩
      simp only [q]
      rw [← Finset.sum_div, ← hs, div_self hpos.ne']
    let D' : PageRankData (reducedEdges E v) :=
      { restart := q
        follow := fun _ => 0
        weights := Matrix.of (fun i j => if j = ch i then 1 else 0)
        restart_probability := hq
        follow_range := fun _ => ⟨le_rfl, zero_le_one⟩
        stochastic_weights := by
          rw [Matrix.mem_rowStochastic_iff_sum]
          refine ⟨fun i j => by rw [Matrix.of_apply]; split_ifs <;> norm_num, fun i => ?_⟩
          simp
        supported := by
          intro i j hij
          rw [Matrix.of_apply, if_neg]
          rintro rfl
          exact hij (hedge i).choose_spec }
    refine ⟨D', q, ⟨hq, ?_⟩, 1 / s, by positivity, fun i => by simp [q]; ring⟩
    funext j
    simp only [Matrix.vecMul, dotProduct, PageRankData.transition, D']
    simp only [zero_mul, sub_zero, one_mul, zero_add]
    rw [← Finset.sum_mul, hq.2, one_mul]
  · let E : Fin 2 → Fin 2 → Prop := fun _ j => j = 1
    let D : PageRankData E :=
      { restart := ![1/2, 1/2]
        follow := fun _ => 1/2
        weights := Matrix.of (fun _ j => if j = 1 then 1 else 0)
        restart_probability := ⟨fun i => by fin_cases i <;> norm_num, by
          simp [Fin.sum_univ_two]; norm_num⟩
        follow_range := fun _ => ⟨by norm_num, by norm_num⟩
        stochastic_weights := by
          rw [Matrix.mem_rowStochastic_iff_sum]
          refine ⟨fun i j => by rw [Matrix.of_apply]; split_ifs <;> norm_num, fun i => ?_⟩
          simp [Fin.sum_univ_two]
        supported := by
          intro i j hij
          rw [Matrix.of_apply, if_neg hij] }
    refine ⟨E, D, ![1/4, 3/4], 1, ⟨⟨fun i => by fin_cases i <;> norm_num, by
      simp [Fin.sum_univ_two]; norm_num⟩, ?_⟩, ?_, ?_⟩
    · funext j
      fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, PageRankData.transition, D] <;> norm_num
    · have h0 : (⟨0, by decide⟩ : Retained (1 : Fin 2)) ∈ Finset.univ := Finset.mem_univ _
      have := Finset.single_le_sum (f := fun i : Retained (1 : Fin 2) => (![1/4, 3/4] : Fin 2 → ℝ) i.1)
        (fun i _ => by fin_cases i <;> simp) h0
      have h1 : (![1/4, 3/4] : Fin 2 → ℝ) (⟨0, by decide⟩ : Retained (1 : Fin 2)).1 = 1/4 := rfl
      simp only [h1] at this
      linarith
    · intro h
      obtain ⟨j, hj⟩ := (forward E 1 _ h).2 ⟨0, by decide⟩
      have hj1 := j.2
      rcases hj with hj | ⟨_, hj⟩
      · exact hj1 hj
      · exact hj1 hj
