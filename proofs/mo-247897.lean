import OMAStatements.S_mo_247897
open OMA.S_mo_247897
open Finset

def exampleDist247897 (i j : Fin 5) : ℕ :=
  if i = j then 0 else
    if i.val < 3 then (if j.val < 3 then 2 else 4)
    else (if j.val < 3 then 4 else 1)

lemma lowerSum247897 (n : ℕ) (δ : ℝ) :
    (∑ i : Fin n, if i.val = 0 then 0 else δ) = ((n - 1 : ℕ) : ℝ) * δ := by
  cases n with
  | zero => simp
  | succ n => simp [Fin.sum_univ_succ, nsmul_eq_mul]

lemma upperCost247897 (n : ℕ) (d D : Fin n → Fin n → ℝ) (K : ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (hd : ∀ i j, d i j ≤ K * D i j)
    (hK : 0 ≤ K) (m : ℝ)
    (hm : ∀ e p, (∀ i : Fin n, i.val ≠ 0 → p i < i) → m ≤ cost d e p) :
    m ≤ K * (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), D i j) := by
  let p (i : Fin n) : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hp (i : Fin n) (hi : i.val ≠ 0) : p i < i :=
    Nat.pos_of_ne_zero hi
  refine (hm (Equiv.refl _) p hp).trans ?_
  rw [cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val = 0
  · rw [if_pos hi]
    exact mul_nonneg hK (Finset.sum_nonneg fun j _ => hD i j)
  · rw [if_neg hi]
    refine (hd i (p i)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact Finset.single_le_sum (fun j _ => hD i j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp i hi⟩)

set_option maxHeartbeats 2000000 in
lemma exampleMin247897 :
    (∀ a b c x : Fin 5, ∀ p : Fin 2, ∀ q : Fin 3,
      distinct4 a b c x → ({a,b,c,x} : Finset (Fin 5)) = {0,1,2,3} →
      8 ≤ tree4 exampleDist247897 a b c x p q) ∧
    (∀ a b c x : Fin 5, ∀ p : Fin 2, ∀ q : Fin 3,
      distinct4 a b c x → ({a,b,c,x} : Finset (Fin 5)) = {0,1,3,4} →
      7 ≤ tree4 exampleDist247897 a b c x p q) := by
  decide

set_option maxHeartbeats 2000000 in
lemma exampleSets247897 :
    ∀ a b c x : Fin 5, distinct4 a b c x →
      let u : Finset (Fin 5) := {a,b,c,x}
      u = {0,1,2,3} ∨ u = {0,1,2,4} ∨ u = {0,1,3,4} ∨
      u = {0,2,3,4} ∨ u = {1,2,3,4} := by
  decide

lemma exampleMax247897 (u : Finset (Fin 5)) (h : ℕ)
    (hu : mst4 exampleDist247897 u h) : h ≤ 8 := by
  obtain ⟨a,b,c,x,p,q,hab,hs,_⟩ := hu.1
  subst u
  rcases exampleSets247897 a b c x hab with h₁ | h₂ | h₃ | h₄ | h₅
  · exact (hu.2 0 1 2 3 0 0 (by decide) h₁.symm).trans (by decide)
  · exact (hu.2 0 1 2 4 0 0 (by decide) h₂.symm).trans (by decide)
  · exact (hu.2 0 1 3 4 0 2 (by decide) h₃.symm).trans (by decide)
  · exact (hu.2 0 2 3 4 0 2 (by decide) h₄.symm).trans (by decide)
  · exact (hu.2 1 2 3 4 0 2 (by decide) h₅.symm).trans (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_247897.main := by
  constructor
  · intro n d D K δ m hD _ hd hK hδ htree hmin
    constructor
    · obtain ⟨e, p, hp, rfl⟩ := htree
      rw [← lowerSum247897, cost]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.val = 0
      · simp [hi]
      · simp only [hi, if_false]
        exact hδ _ _ (fun hij => (ne_of_lt (hp i hi)) (e.injective hij).symm)
    · exact upperCost247897 n d D K hD hd hK m hmin
  · refine ⟨exampleDist247897, by decide, by decide,
      {0,1,2,3}, {0,1,3,4}, 8, 7, ?_, ?_, by decide, exampleMax247897,
      0, 1, 2, 3, 0, 3, 1, 4, by decide, by decide, rfl, ?_, by decide, by decide⟩
    · exact ⟨⟨0, 1, 2, 3, 0, 0, by decide, rfl, by decide⟩, exampleMin247897.1⟩
    · exact ⟨⟨0, 1, 3, 4, 0, 2, by decide, rfl, by decide⟩, exampleMin247897.2⟩
    · decide
