import OMAStatements.S_mo_499982
import Mathlib

namespace OMA.P499982
open OMA.S_mo_499982

/-- Two leaves 0 and 1 attached to the node 2, followed by a path 2 - 3 - ... - (N-1). -/
def tG (N : ℕ) : SimpleGraph (Fin N) where
  Adj a b := (a.val ≤ 1 ∧ b.val = 2) ∨ (b.val ≤ 1 ∧ a.val = 2) ∨
    (2 ≤ a.val ∧ a.val + 1 = b.val) ∨ (2 ≤ b.val ∧ b.val + 1 = a.val)
  symm := ⟨fun a b h => by tauto⟩
  loopless := ⟨fun a h => by
    have : (a.val ≤ 1 ∧ a.val = 2) ∨ (a.val ≤ 1 ∧ a.val = 2) ∨
      (2 ≤ a.val ∧ a.val + 1 = a.val) ∨ (2 ≤ a.val ∧ a.val + 1 = a.val) := h
    omega⟩

theorem tG_adj (N : ℕ) (a b : Fin N) : (tG N).Adj a b ↔ (a.val ≤ 1 ∧ b.val = 2) ∨ (b.val ≤ 1 ∧ a.val = 2) ∨
    (2 ≤ a.val ∧ a.val + 1 = b.val) ∨ (2 ≤ b.val ∧ b.val + 1 = a.val) := Iff.rfl

theorem tG_reach (N : ℕ) (hN : 3 ≤ N) : ∀ m : ℕ, ∀ v : Fin N, v.val = m + 2 →
    (tG N).Reachable ⟨2, by omega⟩ v := by
  intro m
  induction m with
  | zero => intro v hv; have : v = ⟨2, by omega⟩ := Fin.ext (by simpa using hv); rw [this]
  | succ m ih =>
    intro v hv
    have h1 : (tG N).Reachable ⟨2, by omega⟩ ⟨m + 2, by omega⟩ := ih ⟨m + 2, by omega⟩ rfl
    refine h1.trans (SimpleGraph.Adj.reachable ?_)
    rw [tG_adj]
    right; right; left
    simp [hv]

theorem tG_conn (N : ℕ) (hN : 3 ≤ N) : (tG N).Connected := by
  have hr : ∀ v : Fin N, (tG N).Reachable ⟨2, by omega⟩ v := by
    intro v
    by_cases h : v.val ≤ 1
    · apply SimpleGraph.Adj.reachable
      rw [tG_adj]
      right; left
      exact ⟨h, rfl⟩
    · exact tG_reach N hN (v.val - 2) v (by omega)
  have : Nonempty (Fin N) := ⟨⟨2, by omega⟩⟩
  refine ⟨fun u v => ?_⟩
  exact (hr u).symm.trans (hr v)

theorem sub1 (N a : ℕ) : ({w : Fin N | w.val = a}).ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr (fun _ hx _ hy => Fin.ext (hx.trans hy.symm))

theorem tG_deg (N : ℕ) (v : Fin N) : ((tG N).neighborSet v).ncard ≤ 3 := by
  obtain ⟨a, b, c, h⟩ : ∃ a b c : ℕ, ∀ w : Fin N, (tG N).Adj v w → w.val = a ∨ w.val = b ∨ w.val = c := by
    by_cases h1 : v.val ≤ 1
    · exact ⟨2, 2, 2, fun w hw => by rw [tG_adj] at hw; omega⟩
    · by_cases h2 : v.val = 2
      · exact ⟨0, 1, 3, fun w hw => by rw [tG_adj] at hw; omega⟩
      · exact ⟨v.val - 1, v.val + 1, v.val + 1, fun w hw => by rw [tG_adj] at hw; omega⟩
  have hsub : (tG N).neighborSet v ⊆ ({w : Fin N | w.val = a} ∪ {w | w.val = b}) ∪ {w | w.val = c} := by
    intro w hw
    rcases h w hw with h | h | h <;> simp [h]
  calc ((tG N).neighborSet v).ncard
      ≤ (({w : Fin N | w.val = a} ∪ {w | w.val = b}) ∪ {w | w.val = c}).ncard :=
        Set.ncard_le_ncard hsub
    _ ≤ ({w : Fin N | w.val = a} ∪ {w | w.val = b}).ncard + ({w : Fin N | w.val = c}).ncard :=
        Set.ncard_union_le _ _
    _ ≤ ({w : Fin N | w.val = a}.ncard + ({w : Fin N | w.val = b}).ncard) + ({w : Fin N | w.val = c}).ncard :=
        Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ 3 := by
        have := sub1 N a; have := sub1 N b; have := sub1 N c; omega


theorem dist_iso_le {N : ℕ} {G H : SimpleGraph (Fin N)} (hG : G.Connected) (e : G ≃g H) (a b : Fin N) :
    H.dist (e a) (e b) ≤ G.dist a b := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  have := SimpleGraph.dist_le (p.map e.toHom)
  simpa [hp] using this

theorem dist_iso {N : ℕ} {G H : SimpleGraph (Fin N)} (hG : G.Connected) (hH : H.Connected)
    (e : G ≃g H) (a b : Fin N) : H.dist (e a) (e b) = G.dist a b := by
  apply le_antisymm (dist_iso_le hG e a b)
  have := dist_iso_le hH e.symm (e a) (e b)
  simpa using this

/-- The automorphism exchanging the two leaves. -/
def tSwap (N : ℕ) (hN : 3 ≤ N) : tG N ≃g tG N where
  toEquiv := Equiv.swap (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩
  map_rel_iff' := by
    intro a b
    have hs : ∀ c : Fin N, ((Equiv.swap (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩) c).val =
        if c.val = 0 then 1 else if c.val = 1 then 0 else c.val := by
      intro c
      rw [Equiv.swap_apply_def]
      by_cases h0 : c = ⟨0, by omega⟩
      · subst h0; simp
      · by_cases h1 : c = ⟨1, by omega⟩
        · subst h1; simp
        · have h0' : c.val ≠ 0 := fun h => h0 (Fin.ext h)
          have h1' : c.val ≠ 1 := fun h => h1 (Fin.ext h)
          simp [h0, h1, h0', h1']
    show (tG N).Adj _ _ ↔ (tG N).Adj a b
    rw [tG_adj, tG_adj, hs, hs]
    split_ifs <;> (try simp only [and_false, or_false, false_or, false_iff, iff_false]) <;> omega


theorem mem_pred {N : ℕ} (G : SimpleGraph (Fin N)) (hG : G.Connected) :
    N - 1 ∈ {k : ℕ | ∀ W : Finset (Fin N), k ≤ W.card → ∀ x : Fin N, suspects G x W = {x}} := by
  intro W hW x
  ext w
  simp only [suspects, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hx : x ∈ W
    · have := h x hx
      rw [SimpleGraph.dist_self] at this
      exact (hG.dist_eq_zero_iff.mp this)
    · by_contra hwx
      have hsub : W ⊆ Finset.univ.erase x := by
        intro y hy
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact fun h => hx (h ▸ hy)
      have hcard : (Finset.univ.erase x).card = N - 1 := by simp
      have heq : W = Finset.univ.erase x := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hwW : w ∈ W := by rw [heq]; simp [hwx]
      have := h w hwW
      rw [SimpleGraph.dist_self] at this
      exact hwx (hG.dist_eq_zero_iff.mp this.symm).symm
  · rintro rfl v _; rfl

theorem ck_le {N : ℕ} (G : SimpleGraph (Fin N)) (hG : G.Connected) : capturedKiller G ≤ N - 1 :=
  Nat.sInf_le (mem_pred G hG)

theorem ck_ge (N : ℕ) (hN : 3 ≤ N) : N - 1 ≤ capturedKiller (tG N) := by
  have hne : ({k : ℕ | ∀ W : Finset (Fin N), k ≤ W.card → ∀ x : Fin N, suspects (tG N) x W = {x}}).Nonempty :=
    ⟨_, mem_pred _ (tG_conn N hN)⟩
  apply le_csInf hne
  intro k hk
  by_contra hlt
  push_neg at hlt
  let a0 : Fin N := ⟨0, by omega⟩
  let a1 : Fin N := ⟨1, by omega⟩
  let W : Finset (Fin N) := (Finset.univ.erase a0).erase a1
  have hW : W.card = N - 2 := by
    have h1 : a1 ∈ Finset.univ.erase a0 := by simp [a0, a1, Fin.ext_iff]
    simp [W, Finset.card_erase_of_mem h1]
    omega
  have := hk W (by omega) a0
  have h1 : a1 ∈ suspects (tG N) a0 W := by
    intro v hv
    have hv0 : v ≠ a0 := fun h => by simp [W, h] at hv
    have hv1 : v ≠ a1 := fun h => by simp [W, h] at hv
    have := dist_iso (tG_conn N hN) (tG_conn N hN) (tSwap N hN) a0 v
    have e0 : (tSwap N hN) a0 = a1 := by simp [tSwap, a0, a1]
    have e1 : (tSwap N hN) v = v := Equiv.swap_apply_of_ne_of_ne hv0 hv1
    rw [e0, e1] at this
    exact this
  rw [this] at h1
  simp [a0, a1, Fin.ext_iff] at h1

end OMA.P499982

theorem OMA.solution : type_of% @OMA.S_mo_499982.main := by
  intro N K hN hK
  constructor
  · refine ⟨OMA.P499982.tG N, OMA.P499982.tG_conn N hN, fun v => ?_, ?_⟩
    · exact (OMA.P499982.tG_deg N v).trans hK
    · exact le_antisymm (OMA.P499982.ck_le _ (OMA.P499982.tG_conn N hN)) (OMA.P499982.ck_ge N hN)
  · rintro c ⟨G, hG, _, rfl⟩
    exact OMA.P499982.ck_le G hG
