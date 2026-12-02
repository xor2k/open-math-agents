import OMAReductions.R_Erdos945_erdos_945_variants_constant_R2_H2_R1
import Mathlib

/-! Roth's theorem bounds the size of progression-free subsets of an interval by its length
times an arbitrarily small positive constant, uniformly over translations. -/

open Asymptotics Filter Finset

theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_constant_R2_H2_R1.H2 := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (isLittleO_iff.mp rothNumberNat_isLittleO_id (show (0 : ℝ) < 1 / 16 by norm_num))
  refine ⟨K, ?_⟩
  intro n k hk s hs hlarge
  by_contra hno
  have hfree : ThreeAPFree (s : Set ℕ) := by
    intro a ha b hb c hc habc
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine hno ⟨a, b - a, by omega, ha, ?_, ?_⟩
      · rwa [show a + (b - a) = b by omega]
      · rwa [show a + 2 * (b - a) = c by omega]
    · refine hno ⟨c, b - c, by omega, hc, ?_, ?_⟩
      · rwa [show c + (b - c) = b by omega]
      · rwa [show c + 2 * (b - c) = a by omega]
  have hinterval : Ioc n (n + 16 * k) = Ico (n + 1) (n + 16 * k + 1) := by
    ext x
    simp only [mem_Ioc, mem_Ico]
    omega
  have hcard := hfree.le_addRothNumber hs
  rw [hinterval, addRothNumber_Ico, show n + 16 * k + 1 - (n + 1) = 16 * k by omega] at hcard
  have hroth : rothNumberNat (16 * k) ≤ k := by
    have h := hK (16 * k) (by omega)
    simp only [RCLike.norm_natCast] at h
    push_cast at h
    exact_mod_cast (show (rothNumberNat (16 * k) : ℝ) ≤ k by linarith only [h])
  exact (not_lt_of_ge (hcard.trans hroth)) hlarge
