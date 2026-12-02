import OMAStatements.S_mo_385740
import Mathlib

open OMA.S_mo_385740

theorem OMA.solution : type_of% @OMA.S_mo_385740.main := by

  intro n hn G H ⟨σ, hσ, he⟩
  have hσu : ∀ x : Fin n, ¬ x.val < n - 2 → ¬ (σ x).val < n - 2 := by
    intro x hx hlt
    have h1 := hσ (σ x) hlt
    have h2 : σ x = x := σ.injective h1
    exact hx (h2 ▸ hlt)
  have hcard : ∀ v : Fin n, ∃ f : {x : Fin n // x ≠ v} → Fin n, (∀ x, f x ≠ σ v) ∧
      Function.Injective f ∧ (∀ x y : {x : Fin n // x ≠ v}, G.Adj x.val y.val ↔ H.Adj (f x) (f y)) ∧
      (∀ x, x.val.val < n - 2 → f x = x.val) ∧ (∀ x, ¬ x.val.val < n - 2 → ¬ (f x).val < n - 2) := by
    intro v
    obtain ⟨e, he'⟩ := he v
    have hinj : Function.Injective (fun x => (e x).val) := by
      intro x y h; exact e.injective (Subtype.ext h)
    refine ⟨fun x => (e x).val, fun x => (e x).property, hinj, ?_, he', ?_⟩
    · intro x y
      have := e.map_adj_iff (v := x) (w := y)
      simpa [deleted] using this.symm
    · intro x hx hlt
      have hne : (e x).val ≠ v := by
        by_cases hv : v.val < n - 2
        · have := (e x).property; exact fun h => this (h.trans (hσ v hv).symm)
        · intro h; exact hv (h ▸ hlt)
      have h1 := he' ⟨(e x).val, hne⟩ hlt
      have h2 : (⟨(e x).val, hne⟩ : {x : Fin n // x ≠ v}) = x := hinj (by simpa using h1)
      exact hx (h2 ▸ hlt)
  have hmix : ∀ a b : Fin n, a.val < n - 2 → ¬ b.val < n - 2 → (G.Adj a b ↔ H.Adj (σ a) (σ b)) := by
    intro a b ha hb
    have hbn := b.isLt
    let v' : Fin n := if b.val = n - 2 then ⟨n - 1, by omega⟩ else ⟨n - 2, by omega⟩
    have hv' : ¬ v'.val < n - 2 ∧ v' ≠ b := by
      by_cases h : b.val = n - 2
      · simp only [v', if_pos h]; refine ⟨by show ¬ (n - 1 < n - 2); omega, fun h' => ?_⟩; have := congrArg Fin.val h'; simp at this; omega
      · simp only [v', if_neg h]; refine ⟨by show ¬ (n - 2 < n - 2); omega, fun h' => ?_⟩; have := congrArg Fin.val h'; simp at this; omega
    obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ := hcard v'
    have hav : a ≠ v' := fun h => hv'.1 (h ▸ ha)
    have hbv : b ≠ v' := fun h => hv'.2 h.symm
    have := hf3 ⟨a, hav⟩ ⟨b, hbv⟩
    rw [hσ a ha]
    have hfa := hf4 ⟨a, hav⟩ ha
    simp only at this hfa
    rw [this, hfa]
    have h1 := hf1 ⟨b, hbv⟩
    have h2 : σ b ≠ σ v' := fun h => hbv (σ.injective h)
    have h3 := hf5 ⟨b, hbv⟩ hb
    have h4 := hσu b hb
    have h5 := hσu v' hv'.1
    have : f ⟨b, hbv⟩ = σ b := by
      apply Fin.ext
      have := (f ⟨b, hbv⟩).isLt
      have := (σ b).isLt
      have := (σ v').isLt
      have h1' : (f ⟨b, hbv⟩).val ≠ (σ v').val := fun h => h1 (Fin.ext h)
      have h2' : (σ b).val ≠ (σ v').val := fun h => h2 (Fin.ext h)
      omega
    rw [this]
  have hiso : ∀ a b : Fin n, G.Adj a b ↔ H.Adj (σ a) (σ b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    by_cases ha : a.val < n - 2
    · by_cases hb : b.val < n - 2
      · let u : Fin n := ⟨n - 2, by omega⟩
        obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ := hcard u
        have hau : a ≠ u := fun h => by have := congrArg Fin.val h; simp [u] at this; omega
        have hbu : b ≠ u := fun h => by have := congrArg Fin.val h; simp [u] at this; omega
        rw [hσ a ha, hσ b hb, hf3 ⟨a, hau⟩ ⟨b, hbu⟩, hf4 ⟨a, hau⟩ ha, hf4 ⟨b, hbu⟩ hb]
      · exact hmix a b ha hb
    · by_cases hb : b.val < n - 2
      · rw [G.adj_comm, H.adj_comm]; exact hmix b a hb ha
      · let z : Fin n := ⟨0, by omega⟩
        obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ := hcard z
        have haz : a ≠ z := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
        have hbz : b ≠ z := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
        have hne : (⟨a, haz⟩ : {x : Fin n // x ≠ z}) ≠ ⟨b, hbz⟩ := fun h => hab (by simpa using h)
        have := hf3 ⟨a, haz⟩ ⟨b, hbz⟩
        have hfne := fun h => hne (hf2 h)
        have h1 := hf5 ⟨a, haz⟩ ha
        have h2 := hf5 ⟨b, hbz⟩ hb
        have h3 := hσu a ha
        have h4 := hσu b hb
        have hσne : σ a ≠ σ b := fun h => hab (σ.injective h)
        have l1 := (f ⟨a, haz⟩).isLt
        have l2 := (f ⟨b, hbz⟩).isLt
        have l3 := (σ a).isLt
        have l4 := (σ b).isLt
        have n1 : (f ⟨a, haz⟩).val ≠ (f ⟨b, hbz⟩).val := fun h => hfne (Fin.ext h)
        have n2 : (σ a).val ≠ (σ b).val := fun h => hσne (Fin.ext h)
        rw [this]
        by_cases hc : (f ⟨a, haz⟩).val = (σ a).val
        · have hc' : (f ⟨b, hbz⟩).val = (σ b).val := by omega
          rw [Fin.ext hc, Fin.ext hc']
        · have hc1 : f ⟨a, haz⟩ = σ b := Fin.ext (by omega)
          have hc2 : f ⟨b, hbz⟩ = σ a := Fin.ext (by omega)
          rw [hc1, hc2, H.adj_comm]
  exact ⟨⟨σ, fun {a b} => (hiso a b).symm⟩, fun v hv => hσ v hv⟩
