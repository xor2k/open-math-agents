import OMAStatements.S_mo_439233
import Mathlib

namespace Helper439233
open OMA.S_mo_439233

def pl : List (Fin 3 → ZMod 3) := [![1,0,0],![1,0,1],![1,0,2],![1,1,0],![1,1,1],![1,1,2],![1,2,0],![1,2,1],![1,2,2],![0,1,0],![0,1,1],![0,1,2],![0,0,1]]

theorem hp : points = pl.toFinset := by
  decide +kernel

def chk : Bool := (pl.sublistsLen 5).all fun S => pl.any fun w => decide (2 < (S.filter (fun v => decide (OnLine v w))).length)

theorem chk_true : chk = true := by decide +kernel
theorem mainAux : ∀ A : Finset (Fin 3 → ZMod 3), IsArc A → A.card ≤ 4 := by
  rintro A ⟨hA, h⟩
  by_contra hc
  rw [not_le] at hc
  obtain ⟨S, hS, hc5⟩ := Finset.exists_subset_card_eq (show 5 ≤ A.card by omega)
  have hSp : S ⊆ pl.toFinset := hp ▸ (hS.trans hA)
  have hnd : S.toList.Nodup := Finset.nodup_toList S
  have hsub : S.toList ⊆ pl := by
    intro x hx
    have := hSp (Finset.mem_toList.1 hx)
    simpa using this
  obtain ⟨l', hperm, hl'⟩ := hnd.subperm hsub
  have hlen : l'.length = 5 := by rw [hperm.length_eq, Finset.length_toList, hc5]
  have hmem : l' ∈ pl.sublistsLen 5 := List.mem_sublistsLen.2 ⟨hl', hlen⟩
  have h1 := List.all_eq_true.1 chk_true l' hmem
  obtain ⟨w, hw, hw2⟩ := List.any_eq_true.1 h1
  have hw3 : 2 < (l'.filter (fun v => decide (OnLine v w))).length := by simpa using hw2
  have hw4 : 2 < (S.filter (fun v => OnLine v w)).card := by
    have := (hperm.symm.filter (fun v => decide (OnLine v w))).length_eq
    rw [← this] at hw3
    have e : (S.toList.filter (fun v => decide (OnLine v w))).length = (S.filter (fun v => OnLine v w)).card := by
      have : (S.filter (fun v => OnLine v w)).val = ↑(S.toList.filter (fun v => decide (OnLine v w))) := by
        rw [Finset.filter_val]
        conv_lhs => rw [← Finset.coe_toList S]
        rw [Multiset.filter_coe]
      rw [← Finset.card_val, this]; simp
    omega
  have := h w (hp ▸ List.mem_toFinset.2 hw)
  have := Finset.card_le_card (Finset.filter_subset_filter (fun v => OnLine v w) hS)
  omega


end Helper439233

theorem OMA.solution : type_of% @OMA.S_mo_439233.main := Helper439233.mainAux
