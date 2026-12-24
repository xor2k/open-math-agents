import OMAStatements.S_mo_240204
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_240204

theorem fwd {I K V : Type} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (q k : I → K) (X : Bool → I → ℤ → V → V) (P M : I → ℤ → V → V)
    (hq : ∀ i, q i ^ 2 ≠ 1) (h : Relations q k X P M) :
    (∀ i, k i = 1 ∨ k i = -1) ∧ (∀ b i n v, X b i n v = 0) ∧
        ∀ i n v, P i n v = (if n = 0 then k i • v else 0) ∧
          M i n v = (if n = 0 then k i • v else 0) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have key : ∀ i (x : V), k i • x = q i ^ 2 • (k i • x) → x = 0 := by
    intro i x hx
    have h5 : ((q i ^ 2 - 1) * k i) • x = 0 := by
      rw [mul_smul, sub_smul, one_smul, ← hx, sub_self]
    rcases smul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 (mul_ne_zero (sub_ne_zero.mpr (hq i)) (h0 i))
    · exact h6
  have hX : ∀ b i n v, X b i n v = 0 := by
    intro b i n v
    cases b
    · exact key i _ (h3 i n v).2.symm
    · exact key i _ (h3 i n v).1
  have hPM : ∀ i n v, P i n v = M i n v := by
    intro i n v
    have h5 := h4 i n 0 v
    simp only [hX, sub_self, smul_zero, add_zero] at h5
    exact sub_eq_zero.mp h5.symm
  refine ⟨?_, hX, ?_⟩
  · intro i
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h5 := hPM i 0 v
    rw [(h1 i v).1, (h1 i v).2] at h5
    have h6 : (k i - (k i)⁻¹) • v = 0 := by rw [sub_smul, h5, sub_self]
    have h7 := (smul_eq_zero.mp h6).resolve_right hv
    have h8 : k i * k i = 1 := by
      have h9 := sub_eq_zero.mp h7
      calc k i * k i = k i * (k i)⁻¹ := by rw [← h9]
        _ = 1 := mul_inv_cancel₀ (h0 i)
    exact mul_self_eq_one_iff.mp h8
  · intro i n v
    rw [← hPM i n v, and_self]
    split_ifs with hn
    · subst hn
      exact (h1 i v).1
    · rcases lt_or_gt_of_ne hn with hn | hn
      · exact (h2 i n v).1 hn
      · rw [hPM]
        exact (h2 i n v).2 hn

end OMA_Helpers

open OMA.S_mo_240204 in
theorem OMA.solution : type_of% @OMA.S_mo_240204.main := by
  intro I K V _ _ _ _ q k X P M hq
  refine ⟨⟨OMA_Helpers.fwd q k X P M hq, ?_⟩, ?_⟩
  · rintro ⟨hk, hX, hPM⟩
    have hinv : ∀ i, (k i)⁻¹ = k i := by
      intro i
      rcases hk i with h | h <;> rw [h] <;> simp [inv_neg]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rcases hk i with h | h <;> rw [h] <;> simp
    · intro i v
      rw [(hPM i 0 v).1, (hPM i 0 v).2, hinv]
      simp
    · intro i n v
      rw [(hPM i n v).1, (hPM i n v).2]
      exact ⟨fun h => if_neg h.ne, fun h => if_neg h.ne'⟩
    · intro i n v
      simp [hX]
    · intro i r s v
      rw [(hPM i _ v).1, (hPM i _ v).2]
      simp [hX]
  · intro h
    obtain ⟨-, hX, hPM⟩ := OMA_Helpers.fwd q k X P M hq h
    have inv : ∀ W : Submodule K V, ∀ v ∈ W, ∀ i n, P i n v ∈ W ∧ M i n v ∈ W ∧
        ∀ b, X b i n v ∈ W := by
      intro W v hv i n
      have h5 : (if n = 0 then k i • v else 0) ∈ W := by
        split_ifs
        · exact W.smul_mem _ hv
        · exact W.zero_mem
      rw [(hPM i n v).1, (hPM i n v).2]
      exact ⟨h5, h5, fun b => by rw [hX]; exact W.zero_mem⟩
    constructor
    · intro hS
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨v, fun w => ?_⟩
      exact Submodule.mem_span_singleton.mp
        (hS (Submodule.span K {v}) (inv _) ⟨v, Submodule.mem_span_singleton_self v, hv⟩ w)
    · rintro ⟨v, hv⟩ W - ⟨w, hw, hw0⟩ u
      obtain ⟨a, rfl⟩ := hv w
      obtain ⟨b, rfl⟩ := hv u
      have ha : a ≠ 0 := by
        rintro rfl
        exact hw0 (zero_smul K v)
      exact W.smul_mem b ((W.smul_mem_iff ha).mp hw)
