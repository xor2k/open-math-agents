import OMAStatements.S_mo_337832
import Mathlib

namespace OMAH337832

theorem comb {R : Type} [Ring R] (K : TwoSidedIdeal R) (a b b' : R)
    (h1 : (1 - a * b) * (1 - a * b') ∈ K) (h2 : (1 - b' * a) * (1 - b * a) ∈ K) :
    a * (b + b' - b * a * b') - 1 ∈ K ∧ (b + b' - b * a * b') * a - 1 ∈ K := by
  set c := b + b' - b * a * b'
  set d := b + b' - b' * a * b
  have hc : a * c - 1 ∈ K := by
    have : a * c - 1 = -((1 - a * b) * (1 - a * b')) := by simp only [c]; noncomm_ring
    rw [this]; exact K.neg_mem h1
  have hd : d * a - 1 ∈ K := by
    have : d * a - 1 = -((1 - b' * a) * (1 - b * a)) := by simp only [d]; noncomm_ring
    rw [this]; exact K.neg_mem h2
  refine ⟨hc, ?_⟩
  have : c * a - 1 = (-((d * a - 1) * c) + d * (a * c - 1)) * a + (d * a - 1) := by noncomm_ring
  rw [this]
  exact K.add_mem (K.mul_mem_right _ _ (K.add_mem (K.neg_mem (K.mul_mem_right _ _ hd))
    (K.mul_mem_left _ _ hc))) hd

end OMAH337832

theorem OMA.solution : type_of% @OMA.S_mo_337832.main := by
  intro R _ S _ J a
  constructor
  · rintro ⟨b, hb⟩ k; exact ⟨b, hb k⟩
  · intro h
    classical
    have := Fintype.ofFinite S
    suffices H : ∀ T : Finset S, ∃ b : R, ∀ k ∈ T, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k by
      obtain ⟨b, hb⟩ := H Finset.univ
      exact ⟨b, fun k => hb k (Finset.mem_univ k)⟩
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert k0 T _ ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨b', hb'⟩ := h k0
      refine ⟨b + b' - b * a * b', fun k hk => OMAH337832.comb (J k) a b b' ?_ ?_⟩
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · have := (J k).neg_mem hb'.1
          rw [neg_sub] at this
          exact (J k).mul_mem_left _ _ this
        · have := (J k).neg_mem (hb k hk).1
          rw [neg_sub] at this
          exact (J k).mul_mem_right _ _ this
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · have := (J k).neg_mem hb'.2
          rw [neg_sub] at this
          exact (J k).mul_mem_right _ _ this
        · have := (J k).neg_mem (hb k hk).2
          rw [neg_sub] at this
          exact (J k).mul_mem_left _ _ this
