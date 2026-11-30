import OMAStatements.S_mo_186131
import Mathlib

namespace P186131
open OMA.S_mo_186131

noncomputable def S {n : Nat} (H : Graph n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => H u v = true)

noncomputable def sig {n : Nat} (H : Graph n) (u : Fin n) : Fin (S H u).card ≃o (S H u) :=
  (S H u).orderIsoOfFin rfl

lemma card_le {n : Nat} (H : Graph n) (u : Fin n) : (S H u).card ≤ n := by
  simpa using Finset.card_le_univ (S H u)

lemma memS {n : Nat} {H : Graph n} {u v : Fin n} (h : H u v = true) : v ∈ S H u := by
  simp [S, h]

noncomputable def mateF {n : Nat} (G H : Graph n) : Vertex n → Vertex n
  | (u, v, false) =>
    if G u v then
      (if h : H u v = true then
        (u, ⟨((sig H u).symm ⟨v, memS h⟩).val,
          lt_of_lt_of_le (Fin.isLt _) (card_le H u)⟩, true)
      else (v, u, false))
    else (u, v, false)
  | (u, i, true) =>
    if h : i.val < (S H u).card then (u, (sig H u ⟨i.val, h⟩).val, false) else (u, i, true)

lemma forward {n : Nat} (G : Graph n) (f : Fin n → Nat) (hG : simple n G)
    (H : Graph n) (hH : simple n H) (hHG : ∀ u v, H u v = true → G u v = true)
    (hc : ∀ u, (Finset.univ.filter (fun v => H u v = true)).card = f u) :
    gadgetHasMatching n G f := by
  have hc' : ∀ u, (S H u).card = f u := hc
  refine ⟨mateF G H, ?_, ?_⟩
  · rintro ⟨u, v, b⟩
    cases b with
    | false =>
      by_cases hg : G u v = true
      · by_cases hh : H u v = true
        · have hlt : ((sig H u).symm ⟨v, memS hh⟩).val < (S H u).card := Fin.isLt _
          simp only [mateF, hg, hh, if_true, dif_pos, hlt]
          simp
        · have hg' : G v u = true := by rw [hG.1]; exact hg
          have hh' : ¬ H v u = true := by rw [hH.1]; exact hh
          simp [mateF, hg, hh, hg', hh']
      · simp [mateF, hg]
    | true =>
      by_cases hi : v.val < (S H u).card
      · have hw : (sig H u ⟨v.val, hi⟩).val ∈ S H u := (sig H u ⟨v.val, hi⟩).2
        have hh : H u (sig H u ⟨v.val, hi⟩).val = true := by
          have := hw; simp only [S, Finset.mem_filter] at this; exact this.2
        have hg := hHG _ _ hh
        have e1 : mateF G H (u, v, true) = (u, (sig H u ⟨v.val, hi⟩).val, false) := by
          simp [mateF, hi]
        rw [e1]
        simp only [mateF, hg, hh, if_true, dif_pos]
        simp
      · simp [mateF, hi]
  · rintro ⟨u, v, b⟩
    cases b with
    | false =>
      by_cases hg : G u v = true
      · by_cases hh : H u v = true
        · have hlt : ((sig H u).symm ⟨v, memS hh⟩).val < f u := hc' u ▸ Fin.isLt _
          simp [mateF, hg, hh, active, gadgetAdj, hlt]
        · have hg' : G v u = true := by rw [hG.1]; exact hg
          simp [mateF, hg, hh, hg', active, gadgetAdj]
      · simp [mateF, hg, active]
    | true =>
      by_cases hi : v.val < (S H u).card
      · have hw : (sig H u ⟨v.val, hi⟩).val ∈ S H u := (sig H u ⟨v.val, hi⟩).2
        have hh : H u (sig H u ⟨v.val, hi⟩).val = true := by
          have := hw; simp only [S, Finset.mem_filter] at this; exact this.2
        have hg := hHG _ _ hh
        have e1 : mateF G H (u, v, true) = (u, (sig H u ⟨v.val, hi⟩).val, false) := by
          simp [mateF, hi]
        rw [e1]
        have hi' : v.val < f u := hc' u ▸ hi
        simp [active, gadgetAdj, hi', hg]
      · have hi' : ¬ v.val < f u := hc' u ▸ hi
        simp [mateF, hi, active, hi']

lemma inc_cases {n : Nat} {G : Graph n} {f : Fin n → Nat} {mate : Vertex n → Vertex n}
    (hm : ∀ a, if active n G f a then gadgetAdj n G f a (mate a) = true else mate a = a)
    {u v : Fin n} (hg : G u v = true) :
    mate (u, v, false) = (v, u, false) ∨ ∃ i : Fin n, i.val < f u ∧ mate (u, v, false) = (u, i, true) := by
  have h := hm (u, v, false)
  simp only [active, hg, if_true] at h
  rcases hx : mate (u, v, false) with ⟨w, z, b⟩
  rw [hx] at h
  cases b with
  | false =>
    left
    simp [gadgetAdj, active] at h
    obtain ⟨_, rfl, rfl⟩ := h
    rfl
  | true =>
    right
    simp [gadgetAdj, active] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨z, h1.2, rfl⟩

lemma slot_cases {n : Nat} {G : Graph n} {f : Fin n → Nat} {mate : Vertex n → Vertex n}
    (hm : ∀ a, if active n G f a then gadgetAdj n G f a (mate a) = true else mate a = a)
    {u i : Fin n} (hi : i.val < f u) :
    ∃ z, G u z = true ∧ mate (u, i, true) = (u, z, false) := by
  have h := hm (u, i, true)
  simp only [active, hi, decide_true, if_true] at h
  rcases hx : mate (u, i, true) with ⟨w, z, b⟩
  rw [hx] at h
  cases b with
  | false =>
    simp [gadgetAdj, active] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨z, h1.2, rfl⟩
  | true =>
    simp [gadgetAdj, active] at h

lemma backward {n : Nat} (G : Graph n) (f : Fin n → Nat) (hG : simple n G)
    (hf : ∀ u, f u ≤ n) (mate : Vertex n → Vertex n) (hinv : ∀ a, mate (mate a) = a)
    (hm : ∀ a, if active n G f a then gadgetAdj n G f a (mate a) = true else mate a = a) :
    hasFactor n G f := by
  let H : Graph n := fun u v => G u v && (mate (u, v, false)).2.2
  have key : ∀ u v, H u v = true ↔ G u v = true ∧ ∃ i : Fin n, i.val < f u ∧ mate (u, v, false) = (u, i, true) := by
    intro u v
    constructor
    · intro h
      simp only [H, Bool.and_eq_true] at h
      refine ⟨h.1, ?_⟩
      rcases inc_cases hm h.1 with h2 | h2
      · rw [h2] at h; simp at h
      · exact h2
    · rintro ⟨h1, i, hi, h2⟩
      simp [H, h1, h2]
  have hsymm : ∀ u v, H u v = true → H v u = true := by
    intro u v h
    obtain ⟨hg, i, hi, h2⟩ := (key u v).1 h
    have hg' : G v u = true := by rw [hG.1]; exact hg
    refine (key v u).2 ⟨hg', ?_⟩
    rcases inc_cases hm hg' with h3 | h3
    · have := hinv (v, u, false)
      rw [h3, h2] at this
      simp at this
    · exact h3
  refine ⟨H, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u v
    by_cases h : H u v = true
    · rw [h, hsymm u v h]
    · have h' : ¬ H v u = true := fun h' => h (hsymm v u h')
      simp only [Bool.not_eq_true] at h h'
      rw [h, h']
  · intro u
    cases h : H u u
    · rfl
    · have := ((key u u).1 h).1
      rw [hG.2 u] at this
      exact absurd this (by simp)
  · intro u v h
    exact ((key u v).1 h).1
  · intro u
    have hslot : (Finset.univ.filter (fun i : Fin n => i.val < f u)).card = f u := by
      rw [Fin.card_filter_val_lt]
      exact min_eq_right (hf u)
    rw [← hslot]
    refine Finset.card_nbij' (fun v => (mate (u, v, false)).2.1) (fun i => (mate (u, i, true)).2.1)
      ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨_, i, hi, h2⟩ := (key u v).1 hv
      rw [h2]; exact hi
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
      obtain ⟨z, hz, h2⟩ := slot_cases hm hi
      rw [h2]
      refine (key u z).2 ⟨hz, i, hi, ?_⟩
      have := hinv (u, i, true)
      rw [h2] at this
      exact this
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
      obtain ⟨_, i, hi, h2⟩ := (key u v).1 hv
      have := hinv (u, v, false)
      rw [h2] at this
      simp only [h2]
      rw [this]
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      obtain ⟨z, hz, h2⟩ := slot_cases hm hi
      have := hinv (u, i, true)
      rw [h2] at this
      simp only [h2]
      rw [this]

end P186131

theorem OMA.solution : type_of% @OMA.S_mo_186131.main := by
  intro n G f hG
  constructor
  · rintro ⟨H, hH, hHG, hc⟩
    refine ⟨fun u => ?_, P186131.forward G f hG H hH hHG hc⟩
    rw [← hc u]
    simpa using Finset.card_le_univ (Finset.univ.filter (fun v => H u v = true))
  · rintro ⟨hf, mate, hinv, hm⟩
    exact P186131.backward G f hG hf mate hinv hm
