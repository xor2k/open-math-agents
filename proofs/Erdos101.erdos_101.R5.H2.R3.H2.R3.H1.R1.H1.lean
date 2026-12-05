import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1.H1 := by
  classical
  intro α β V W A r hblocks hlinear
  have horder : ∀ b : ↥A, ∃ p : Fin 4 → α,
      Function.Injective p ∧ (∀ i, p i ∈ V) ∧ p 0 ∈ W ∧
        ∀ i, r (p i) b.val := by
    intro b
    obtain ⟨hcard, x, hxW, hxV, hxr⟩ := hblocks b.val b.property
    let S := V.filter (fun y => r y b.val)
    have hS : S.card = 4 := hcard
    let marked : ↥S := ⟨x, Finset.mem_filter.mpr ⟨hxV, hxr⟩⟩
    let e₀ : Fin 4 ≃ ↥S := (Finset.equivFinOfCardEq hS).symm
    let e : Fin 4 ≃ ↥S := (Equiv.swap 0 (e₀.symm marked)).trans e₀
    have he : e 0 = marked := by
      change e₀ (Equiv.swap 0 (e₀.symm marked) 0) = marked
      rw [Equiv.swap_apply_left, e₀.apply_symm_apply]
    have hmem (i : Fin 4) : (e i).val ∈ V ∧ r (e i).val b.val :=
      Finset.mem_filter.mp (e i).property
    refine ⟨fun i => (e i).val, ?_, fun i => (hmem i).1, ?_, fun i => (hmem i).2⟩
    · intro i j hij
      exact e.injective (Subtype.ext hij)
    · change (e 0).val ∈ W
      rw [he]
      exact hxW
  choose p hpInj hpV hpW hpR using horder
  have hpair (b c : ↥A) (i j : Fin 4) (hij : i ≠ j)
      (hi : p b i = p c i) (hj : p b j = p c j) : b = c := by
    apply Subtype.ext
    exact hlinear b.val b.property c.val c.property
      (p b i) (hpV b i) (p b j) (hpV b j)
      (fun h => hij (hpInj b h)) (hpR b i) (hpR b j)
      (hi.symm ▸ hpR c i) (hj.symm ▸ hpR c j)
  let pack : ↥A ↪ (Fin 4 → α) :=
    ⟨p, fun {b c} h =>
      hpair b c 0 1 (by decide)
        (congrFun h 0) (congrFun h 1)⟩
  refine ⟨A.attach.map pack, ?_, ?_, ?_⟩
  · simp only [Finset.card_map, Finset.card_attach, le_rfl]
  · intro f hf
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hf
    exact ⟨hpInj b, hpV b, hpW b, b.val, b.property, hpR b⟩
  · intro f hf g hg i j hij hi hj
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hf
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hg
    exact congrArg pack (hpair b c i j (ne_of_lt hij) hi hj)
