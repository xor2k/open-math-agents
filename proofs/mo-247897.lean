import OMAStatements.S_mo_247897

namespace OMA.Helper
open OMA.S_mo_247897 Finset

def dd : Fin 5 → Fin 5 → ℕ := ![![0,1,4,4,4],![1,0,4,4,4],![4,4,0,2,2],![4,4,2,0,2],![4,4,2,2,0]]

theorem part2 : ∃ d : Fin 5 → Fin 5 → ℕ, (∀ i j, (d i j = 0 ↔ i = j) ∧ d i j = d j i) ∧ (∀ i j k, d i k ≤ max (d i j) (d j k)) ∧ ∃ s t : Finset (Fin 5), ∃ m l : ℕ, mst4 d s m ∧ mst4 d t l ∧ l < m ∧ (∀ u h, mst4 d u h → h ≤ m) ∧ ∃ a b c x A B C X, distinct4 a b c x ∧ distinct4 A B C X ∧ {a,b,c,x} = s ∧ {A,B,C,X} = t ∧ greedy d A B C X ∧ sum4 d a b c x < sum4 d A B C X := by
  have h1 : ∀ a b c x : Fin 5, ∀ p q, distinct4 a b c x → a ≠ 1 → b ≠ 1 → c ≠ 1 → x ≠ 1 → 8 ≤ tree4 dd a b c x p q := by decide
  have h2 : ∀ a b c x : Fin 5, ∀ p q, distinct4 a b c x → a ≠ 4 → b ≠ 4 → c ≠ 4 → x ≠ 4 → 7 ≤ tree4 dd a b c x p q := by decide
  have h3 : ∀ a b c x : Fin 5, distinct4 a b c x → ∃ p q, tree4 dd a b c x p q ≤ 8 := by decide
  refine ⟨dd, by decide, by decide, {0,2,3,4}, {0,1,2,3}, 8, 7, ⟨⟨0,2,3,4,1,2, by decide, rfl, rfl⟩, ?_⟩, ⟨⟨0,2,3,1,1,0, by decide, by decide, rfl⟩, ?_⟩, by norm_num, ?_, 0,2,3,4,0,2,3,1, by decide, by decide, rfl, by decide, by decide, by decide⟩
  · intro a b c x p q hd hs
    have ha : a ∈ ({a,b,c,x} : Finset (Fin 5)) := by simp
    have hb : b ∈ ({a,b,c,x} : Finset (Fin 5)) := by simp
    have hc : c ∈ ({a,b,c,x} : Finset (Fin 5)) := by simp
    have hx : x ∈ ({a,b,c,x} : Finset (Fin 5)) := by simp
    rw [hs] at ha hb hc hx
    apply h1 a b c x p q hd <;> (intro h; subst h; first | exact absurd ha (by decide) | exact absurd hb (by decide) | exact absurd hc (by decide) | exact absurd hx (by decide))
  · intro a b c x p q hd hs
    have ha : a ∈ ({a,b,c,x} : Finset (Fin 5)) := by simp
    have hb : b ∈ ({a,b,c,x} : Finset (Fin 5)) := by simp
    have hc : c ∈ ({a,b,c,x} : Finset (Fin 5)) := by simp
    have hx : x ∈ ({a,b,c,x} : Finset (Fin 5)) := by simp
    rw [hs] at ha hb hc hx
    apply h2 a b c x p q hd <;> (intro h; subst h; first | exact absurd ha (by decide) | exact absurd hb (by decide) | exact absurd hc (by decide) | exact absurd hx (by decide))
  · rintro u h ⟨⟨a,b,c,x,p,q,hd,hs,ht⟩,hmin⟩
    obtain ⟨p', q', hpq⟩ := h3 a b c x hd
    exact (hmin a b c x p' q' hd hs).trans hpq

theorem part1 : ∀ (n : ℕ) (d D : Fin n → Fin n → ℝ) (K δ m : ℝ), (∀ i j, 0 ≤ D i j) → (∀ i j, D i j = D j i) → (∀ i j, d i j ≤ K * D i j) → 0 ≤ K → (∀ i j, i ≠ j → δ ≤ d i j) → (∃ e p, (∀ i : Fin n, i.val ≠ 0 → p i < i) ∧ cost d e p = m) → (∀ e p, (∀ i : Fin n, i.val ≠ 0 → p i < i) → m ≤ cost d e p) → ((n-1 : ℕ) : ℝ) * δ ≤ m ∧ m ≤ K * (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), D i j) := by
  intro n d D K δ m hD hDs hdD hK hδ ⟨e, p, hp, hc⟩ hmin
  cases n with
  | zero => subst hc; simp [cost]
  | succ k =>
    constructor
    · rw [← hc, cost, Fin.sum_univ_succ]
      simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.add_one_ne_zero, if_false, zero_add]
      have : ∑ j : Fin k, δ ≤ ∑ j : Fin k, d (e j.succ) (e (p j.succ)) := by
        apply Finset.sum_le_sum
        intro j _
        apply hδ
        apply e.injective.ne
        exact (ne_of_lt (hp j.succ (by simp))).symm
      simpa using this
    · have hm := hmin 1 (fun _ => 0) (by
        intro i hi
        show (0 : Fin (k+1)) < i
        rw [Fin.lt_def, Fin.val_zero]; omega)
      refine hm.trans ?_
      rw [cost, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · exact mul_nonneg hK (Finset.sum_nonneg (fun j _ => hD i j))
      · simp only [Equiv.Perm.coe_one, id]
        refine (hdD i 0).trans (mul_le_mul_of_nonneg_left ?_ hK)
        apply Finset.single_le_sum (f := fun j => D i j) (fun j _ => hD i j)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.lt_def, Fin.val_zero]; omega

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_247897.main := ⟨OMA.Helper.part1, OMA.Helper.part2⟩
