import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1
import Mathlib

/-! Number each fibre locally and select a largest class of four-coordinate ranks. -/

open OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1.H2 := by
  classical
  intro ι α β C P h v hv hf
  let fiber (i : Fin 4) (t : β) := (P i).filter (fun p => h p = t)
  let rank (i : Fin 4) (t : β) (p : ↥(fiber i t)) : Fin 4 :=
    let j := (fiber i t).equivFin p
    ⟨j.val, lt_of_lt_of_le j.isLt (hf i t)⟩
  have rank_injective (i : Fin 4) (t : β) : Function.Injective (rank i t) := by
    intro p q hpq
    apply (fiber i t).equivFin.injective
    apply Fin.ext
    exact congrArg (fun j : Fin 4 => j.val) hpq
  let color (a : ι) (i : Fin 4) : Fin 4 :=
    if ha : a ∈ C then
      rank i (h (v a i)) ⟨v a i, Finset.mem_filter.mpr ⟨hv a ha i, rfl⟩⟩
    else 0
  have color_eq_rank (a : ι) (ha : a ∈ C) (i : Fin 4) (t : β)
      (ht : h (v a i) = t) :
      color a i = rank i t ⟨v a i, Finset.mem_filter.mpr ⟨hv a ha i, ht⟩⟩ := by
    subst t
    simp only [color, dif_pos ha]
  let colorClass (k : Fin 4 → Fin 4) := C.filter (fun a => color a = k)
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 4 → Fin 4))
      (fun j => (colorClass j).card) ⟨fun _ => 0, Finset.mem_univ _⟩
  have hsum : (∑ j : Fin 4 → Fin 4, (colorClass j).card) = C.card := by
    simpa only [colorClass, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using
      (Finset.sum_fiberwise C color (fun _ => (1 : ℕ)))
  have hcard : (Finset.univ : Finset (Fin 4 → Fin 4)).card = 256 := by
    norm_num only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  refine ⟨colorClass k, Finset.filter_subset _ _, ?_, ?_⟩
  · calc
      C.card = ∑ j : Fin 4 → Fin 4, (colorClass j).card := hsum.symm
      _ ≤ ∑ _j : Fin 4 → Fin 4, (colorClass k).card :=
        Finset.sum_le_sum (fun j hj => hk j hj)
      _ = 256 * (colorClass k).card := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcard]
  · intro i a ha b hb hab
    have ha' : a ∈ C ∧ color a = k := Finset.mem_filter.mp ha
    have hb' : b ∈ C ∧ color b = k := Finset.mem_filter.mp hb
    have hcolor : color a i = color b i := congrFun (ha'.2.trans hb'.2.symm) i
    have hrank :=
      (color_eq_rank a ha'.1 i (h (v b i)) hab).symm.trans
        (hcolor.trans (color_eq_rank b hb'.1 i (h (v b i)) rfl))
    exact congrArg Subtype.val (rank_injective i (h (v b i)) hrank)
