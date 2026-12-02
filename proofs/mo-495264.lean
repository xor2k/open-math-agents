import OMAStatements.S_mo_495264
import Mathlib

namespace OMA.S_mo_495264.Aux

lemma cyc_mul {A : Type} (mem : A → A → Prop) (a : A) (p q : ℕ) (hp : 1 ≤ p)
    (h : Cyc mem a p) : Cyc mem a (p * q) := by
  obtain ⟨x, h0, hn, hs⟩ := h
  refine ⟨fun i => x (i % p), ?_, ?_, ?_⟩
  · simp [h0]
  · simp [h0]
  · intro i hi
    have hpp : 0 < p := hp
    have hlt : i % p < p := Nat.mod_lt _ hpp
    by_cases hc : i % p + 1 < p
    · have : (i + 1) % p = i % p + 1 := by
        have h1p : 1 < p := by
          generalize i % p = r at hc
          omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt h1p]
        exact Nat.mod_eq_of_lt hc
      simp only [this]
      exact hs _ hlt
    · have h1 : i % p + 1 = p := by omega
      have : (i + 1) % p = 0 := by
        have hd := Nat.div_add_mod i p
        apply Nat.mod_eq_zero_of_dvd
        exact ⟨i / p + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
      simp only [this, h0]
      have := hs (i % p) hlt
      rw [h1, hn] at this
      rw [← h0] at this
      simpa [h0] using this

end OMA.S_mo_495264.Aux

theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by
  intro A mem
  constructor
  · intro h a b
    have := h mem
    refine this (fun a _ => ⟨fun _ => a, rfl, rfl, by simp⟩) a b (fun y => Iff.rfl) (fun y => Iff.rfl)
  · intro hU h a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
    classical
    let n := p * q
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have ha' : OMA.S_mo_495264.Cyc mem a n := OMA.S_mo_495264.Aux.cyc_mul mem a p q hp ha
    have hb' : OMA.S_mo_495264.Cyc mem b n := by
      have := OMA.S_mo_495264.Aux.cyc_mul mem b q p hq hb
      rwa [Nat.mul_comm] at this
    let φ : A → A → Prop := fun y c => mem y c ∨ ¬ OMA.S_mo_495264.Cyc mem c n
    have hφ : ∀ c, OMA.S_mo_495264.Cyc mem c n → ∀ y, mem y c ↔ φ y c := by
      intro c hc y
      simp [φ, hc]
    have key := h n hn φ
    refine key ?_ a b (hφ a ha') (hφ b hb')
    intro c hc
    by_contra hnc
    obtain ⟨y, hy⟩ := hU c
    exact hy ((hc y).mpr (Or.inr hnc))
