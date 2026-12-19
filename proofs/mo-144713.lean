import OMAStatements.S_mo_144713
import Mathlib

open Filter Bornology OMA.S_mo_144713
open scoped Topology Classical

theorem OMA.solution : type_of% @OMA.S_mo_144713.main := by
  intro F h0 hlocal hinf
  have rule : ∀ S : Finset ℂ, ∀ z ∉ S,
      F (insert z S) = ∑ w ∈ S, F (S.erase w) / (z-w)^2 := by
    intro S z hz
    obtain ⟨H, hd, he⟩ := hlocal S
    have hp : Tendsto (fun x : ℂ => ∑ w ∈ S, F (S.erase w) / (x-w)^2)
        (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact, ← Finset.sum_const_zero (s := S) (M := ℂ)]
      refine tendsto_finsetSum S fun w _ => ?_
      simpa [Function.comp_def, div_eq_mul_inv, inv_pow] using
        ((tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded w)).pow 2).const_mul
          (F (S.erase w))
    have hh : Tendsto H (cocompact ℂ) (𝓝 0) := by
      have ht := (hinf S).sub hp
      rw [sub_zero] at ht
      refine ht.congr' ?_
      have hout : ∀ᶠ x in cocompact ℂ, x ∉ S :=
        S.finite_toSet.isCompact.compl_mem_cocompact
      filter_upwards [hout] with x hx
      simp only [he x hx, add_sub_cancel_left]
    rw [he z hz, hd.apply_eq_of_tendsto_cocompact z hh, add_zero]
  refine ⟨rule, ?_⟩
  suffices ∀ k : ℕ, ∀ S : Finset ℂ, S.card ≤ k → F S = wick k S from
    fun S => this S.card S le_rfl
  intro k
  induction k with
  | zero =>
    intro S hs
    have h : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [h, wick, h0]
  | succ k ih =>
    intro S hs
    by_cases h : S.Nonempty
    · rw [wick, dif_pos h]
      have hz := h.choose_spec
      have hr := rule (S.erase h.choose) h.choose (Finset.notMem_erase _ _)
      rw [Finset.insert_erase hz] at hr
      rw [hr]
      have hb : (S.erase h.choose).card ≤ k := by
        rw [Finset.card_erase_of_mem hz]
        omega
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [ih _ (Finset.card_erase_le.trans hb)]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h, wick, h0]
