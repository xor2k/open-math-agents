import OMAStatements.S_mo_23347

namespace OMA_Helpers
open FreeAbelianGroup OMA.S_mo_23347

theorem fam_nsmul {X : Type*} {x : FreeAbelianGroup X} (hx : Family x) :
    ∀ n : ℕ, Family (n • x)
  | 0 => by simpa using (Family.empty : Family (0 : FreeAbelianGroup X))
  | n+1 => by rw [succ_nsmul]; exact Family.sum (fam_nsmul hx n) hx

theorem step_mem {X : Type*} (T : X → X → X → Prop) {p q : FreeAbelianGroup X}
    (h : Step T p q) : p - q ∈ relations T := by
  induction h with
  | keep _ => simp
  | split h => exact AddSubgroup.subset_closure ⟨_, _, _, h, rfl⟩
  | sum _ _ ih1 ih2 =>
    have := add_mem ih1 ih2
    convert this using 1; abel

theorem mem_split {X : Type*} (T : X → X → X → Prop) {v : FreeAbelianGroup X}
    (hv : v ∈ relations T) :
    ∃ u z1 z2, Family u ∧ Step T u z1 ∧ Step T u z2 ∧ v = z2 - z1 := by
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨a, b, c, h, rfl⟩ := hv
    exact ⟨of b, of a + of c, of b, Family.single b, Step.split h,
      Step.keep (Family.single b), by abel⟩
  | zero => exact ⟨0, 0, 0, Family.empty, Step.keep Family.empty,
      Step.keep Family.empty, by simp⟩
  | add _ _ _ _ h1 h2 =>
    obtain ⟨u, z1, z2, hu, s1, s2, rfl⟩ := h1
    obtain ⟨u', w1, w2, hu', t1, t2, rfl⟩ := h2
    exact ⟨u + u', z1 + w1, z2 + w2, hu.sum hu', s1.sum t1, s2.sum t2, by abel⟩
  | neg _ _ h =>
    obtain ⟨u, z1, z2, hu, s1, s2, rfl⟩ := h
    exact ⟨u, z2, z1, hu, s2, s1, by abel⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_23347 in
theorem OMA.solution : type_of% @OMA.S_mo_23347.main := by
  intro X T x y hx hy
  have key : ∀ n : ℕ, n • (QuotientAddGroup.mk' (relations T)) (x - y) = 0 ↔
      n • (x - y) ∈ relations T := fun n => by
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  simp only [key]
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨u, z1, z2, hu, s1, s2, he⟩ := mem_split T h
    refine ⟨n, hn, u, n • x + z1, hu, (Step.keep (fam_nsmul hx n)).sum s1, ?_⟩
    rw [smul_sub, sub_eq_sub_iff_add_eq_add] at he
    rw [he, add_comm z2]
    exact (Step.keep (fam_nsmul hy n)).sum s2
  · rintro ⟨n, hn, u, z, hu, s1, s2⟩
    refine ⟨n, hn, ?_⟩
    have := sub_mem (step_mem T s1) (step_mem T s2)
    convert this using 1
    rw [smul_sub]; abel
