import OMAStatements.S_mo_448440
import Mathlib

namespace OMA.P448440
open OMA.S_mo_448440

lemma shift {G : Type} [Group G] (H : Subgroup G) (hH : H < ⊤) (r : G →* H)
    (hr : ∀ h : H, r h = h) (k : ℕ) (hk : k ∈ retractChainLengths H) :
    k + 1 ∈ retractChainLengths (⊤ : Subgroup G) := by
  obtain ⟨hk1, L, hL0, hL⟩ := hk
  refine ⟨by omega, fun i => if i = 0 then ⊤ else L (i - 1), by simp, ?_⟩
  intro i hi
  rcases i with _ | i
  · simp only [Nat.zero_add, if_neg (Nat.succ_ne_zero 0), if_pos rfl]
    simp only [Nat.zero_add, Nat.sub_self, hL0]
    refine ⟨hH, r.comp (Subgroup.topEquiv (G := G)).toMonoidHom, ?_⟩
    intro x
    simpa using hr x
  · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.add_one_ne_zero]
    have := hL i (by omega)
    simpa using this

end OMA.P448440

open OMA.S_mo_448440 in
theorem OMA.solution : type_of% @OMA.S_mo_448440.main := by
  intro G _ _ hbdd H hH r hr
  have hne : (retractChainLengths H).Nonempty :=
    ⟨1, le_rfl, fun _ => H, rfl, fun i hi => by omega⟩
  have hbdd' : BddAbove (retractChainLengths H) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, fun k hk => ?_⟩
    have := hM (OMA.P448440.shift H hH r hr k hk)
    omega
  have hmem : retractChainLength H ∈ retractChainLengths H := Nat.sSup_mem hne hbdd'
  have := le_csSup hbdd (OMA.P448440.shift H hH r hr _ hmem)
  unfold retractChainLength at *
  omega
