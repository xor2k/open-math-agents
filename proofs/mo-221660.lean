import OMAStatements.S_mo_221660
import Mathlib.Data.Set.Finite.Lattice

namespace OMA.ConeSupport

open OMA.S_mo_221660

private theorem mul_witness {A : Type*} [Ring A] {M N : ℕ → ℕ → A}
    {i j : ℕ} (h : coneMul M N i j ≠ 0) :
    ∃ k, M i k ≠ 0 ∧ N k j ≠ 0 := by
  classical
  by_contra hn
  have hz : (fun k => M i k * N k j) = (fun _ => (0 : A)) := by
    funext k
    change M i k * N k j = 0
    by_cases hm : M i k = 0
    · simp [hm]
    · have hnk : N k j = 0 := by
        by_contra hk
        exact hn ⟨k, hm, hk⟩
      simp [hnk]
  exact h (by simp [coneMul, hz])

private theorem mul_cone {A : Type*} [Ring A] {M N : ℕ → ℕ → A}
    (hM : IsConeMatrix M) (hN : IsConeMatrix N) : IsConeMatrix (coneMul M N) := by
  constructor
  · intro i
    refine ((hM.1 i).biUnion (t := fun k => {j | N k j ≠ 0})
      (fun k _ => hN.1 k)).subset ?_
    intro j hj
    obtain ⟨k, hm, hn⟩ := mul_witness hj
    exact Set.mem_iUnion₂.mpr ⟨k, hm, hn⟩
  · intro j
    refine ((hN.2 j).biUnion (t := fun k => {i | M i k ≠ 0})
      (fun k _ => hM.2 k)).subset ?_
    intro i hi
    obtain ⟨k, hm, hn⟩ := mul_witness hi
    exact Set.mem_iUnion₂.mpr ⟨k, hn, hm⟩

private theorem mul_finite {A : Type*} [Ring A] {M N : ℕ → ℕ → A}
    (hM : IsConeMatrix M) (hN : IsFinSupp N) :
    IsFinSupp (coneMul M N) ∧ IsFinSupp (coneMul N M) := by
  constructor
  · refine (hN.biUnion (t := fun p : ℕ × ℕ =>
      (fun i => (i, p.2)) '' {i | M i p.1 ≠ 0})
      (fun p _ => (hM.2 p.1).image _)).subset ?_
    rintro ⟨i, j⟩ hij
    obtain ⟨k, hm, hn⟩ := mul_witness hij
    exact Set.mem_iUnion₂.mpr ⟨(k, j), hn, i, hm, rfl⟩
  · refine (hN.biUnion (t := fun p : ℕ × ℕ =>
      (fun j => (p.1, j)) '' {j | M p.2 j ≠ 0})
      (fun p _ => (hM.1 p.2).image _)).subset ?_
    rintro ⟨i, j⟩ hij
    obtain ⟨k, hn, hm⟩ := mul_witness hij
    exact Set.mem_iUnion₂.mpr ⟨(i, k), hn, j, hm, rfl⟩

private theorem shift_row {A : Type*} [Ring A] (i : ℕ) :
    {j | shift A i j ≠ 0}.Finite := by
  refine (Set.finite_singleton (i + 1)).subset ?_
  intro j hj
  change j = i + 1
  by_contra h
  exact hj (by simp [shift, h])

private theorem shift_column {A : Type*} [Ring A] (j : ℕ) :
    {i | shift A i j ≠ 0}.Finite := by
  refine (Set.finite_singleton (j - 1)).subset ?_
  intro i hi
  change i = j - 1
  by_cases h : j = i + 1
  · simp [h]
  · exact (hi (by simp [shift, h])).elim

private theorem shift_mul {A : Type*} [Ring A] :
    coneMul (shift A) (shiftT A) = coneOne A := by
  funext i j
  unfold coneMul
  rw [finsum_eq_single _ (i + 1)]
  · simp [shift, shiftT, coneOne]
  · intro k hk
    simp [shift, hk]

private theorem shiftT_mul_zero {A : Type*} [Ring A] (j : ℕ) :
    coneMul (shiftT A) (shift A) 0 j = 0 := by
  have hz : (fun k => shiftT A 0 k * shift A k j) = (fun _ => (0 : A)) := by
    funext k
    simp [shiftT]
  simp [coneMul, hz]

private theorem shiftT_mul_succ {A : Type*} [Ring A] (i j : ℕ) :
    coneMul (shiftT A) (shift A) (i + 1) j = coneOne A (i + 1) j := by
  unfold coneMul
  rw [finsum_eq_single _ i]
  · simp [shiftT, shift, coneOne, eq_comm]
  · intro k hk
    simp [shiftT, Ne.symm hk]

end OMA.ConeSupport

open OMA.ConeSupport OMA.S_mo_221660 in
theorem OMA.solution : type_of% @OMA.S_mo_221660.main := by
  intro A _
  refine ⟨fun M N => mul_cone, fun M N => mul_finite, ?_⟩
  refine ⟨⟨shift_row, shift_column⟩, ⟨shift_column, shift_row⟩, shift_mul, ?_, ?_⟩
  · refine (Set.finite_singleton ((0, 0) : ℕ × ℕ)).subset ?_
    rintro ⟨i, j⟩ hij
    change coneOne A i j - coneMul (shiftT A) (shift A) i j ≠ 0 at hij
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact (hij (by simp [coneOne, shiftT_mul_zero])).elim
    | succ i => exact (hij (by rw [shiftT_mul_succ, sub_self])).elim
  · intro hA heq
    have h := congrFun (congrFun heq 0) 0
    simp [shift_mul, coneOne, shiftT_mul_zero] at h
