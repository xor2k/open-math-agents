import OMAStatements.S_mo_326944

open OMA.S_mo_326944

namespace OMA_Helpers

def P : Circle := ⟨1, 0, by norm_num⟩
def M : Circle := ⟨-1, 0, by norm_num⟩

lemma poles (x : Circle) (h : x.s = 0) : x = P ∨ x = M := by
  obtain ⟨c, s, u⟩ := x
  change s = 0 at h
  subst s
  have e : (c - 1) * (c + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp e with a | a
  · have : c = 1 := by linarith
    subst c
    exact Or.inl rfl
  · have : c = -1 := by linarith
    subst c
    exact Or.inr rfl

lemma classify (p : Point) (h : critical p) :
    p = (M,M,M) ∨ p = (M,P,M) ∨ p = (P,M,M) ∨
    p = (M,P,P) ∨ p = (P,M,P) ∨ p = (M,M,P) := by
  obtain ⟨x,y,z⟩ := p
  rcases h with ⟨_, hc, hs⟩ | ⟨hn, hx, hy, hz⟩
  · have u := z.unit
    change z.c = 0 at hc
    change z.s = 0 at hs
    norm_num [hc, hs] at u
  · change z.s = 0 at hz
    have hc : z.c ≠ 0 := by
      intro he
      have u := z.unit
      norm_num [he, hz] at u
    rcases poles x ((mul_eq_zero.mp hx).resolve_right hc) with rfl | rfl <;>
      rcases poles y ((mul_eq_zero.mp hy).resolve_right hc) with rfl | rfl <;>
      rcases poles z hz with rfl | rfl <;>
      simp [central, M, P] at hn ⊢

lemma locus (p : Point) (n : ℕ) :
    p ∈ atIndex n ↔
    (p = (M,M,M) ∧ 0 = n) ∨ (p = (M,P,M) ∧ 1 = n) ∨
    (p = (P,M,M) ∧ 1 = n) ∨ (p = (M,P,P) ∧ 2 = n) ∨
    (p = (P,M,P) ∧ 2 = n) ∨ (p = (M,M,P) ∧ 3 = n) := by
  constructor
  · rintro ⟨h, rfl⟩
    rcases classify p h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [index, negCount, M, P]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
      norm_num [atIndex, critical, central, index, negCount, M, P]

lemma obstruct : obstruction := by
  intro A B inst f g m₂ m₃ U W g0 sur inj h₂ h₃
  obtain ⟨a, ha⟩ := sur (1,0,0) rfl
  obtain ⟨b, hb⟩ := sur (0,1,0) rfl
  have aux (x y : A) (t : ℝ) (h : wedge (f x) (f y) = (t,0,0)) :
      m₂ x y = 0 ∧ (U x y).2.2 = t := by
    have e := h₂ x y
    rw [h] at e
    have z : m₂ x y = 0 := by
      apply inj _ (0,0,t - (U x y).2.2)
      rw [eq_sub_of_add_eq e]
      simp [d, Prod.mk_sub_mk]
      rfl
    rw [z, g0, zero_add] at e
    exact ⟨z, congrArg Prod.fst e⟩
  obtain ⟨aa, u⟩ := aux a a 0 (by norm_num [ha, wedge])
  obtain ⟨ab, v⟩ := aux a b 1 (by norm_num [ha, hb, wedge])
  refine ⟨a, b, fun h => ?_⟩
  have e := h₃ a a b aa ab
  rw [h, g0, zero_add, ha, hb] at e
  have w := congrArg (fun x : Forms => x.2.1) e
  norm_num [d, wedge, u, v] at w

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_326944.main := by
  have h0 : atIndex 0 = {(M,M,M)} := by ext p; simp [locus]
  have h1 : atIndex 1 = {(M,P,M), (P,M,M)} := by ext p; simp [locus]
  have h2 : atIndex 2 = {(M,P,P), (P,M,P)} := by ext p; simp [locus]
  have h3 : atIndex 3 = {(M,M,P)} := by ext p; simp [locus]
  rw [h0, h1, h2, h3, Set.ncard_singleton, Set.ncard_singleton,
    Set.ncard_pair (by norm_num [M,P]), Set.ncard_pair (by norm_num [M,P])]
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, obstruct⟩
  · intro p h
    rcases classify p h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [central, M, P]
  · intros
    omega
