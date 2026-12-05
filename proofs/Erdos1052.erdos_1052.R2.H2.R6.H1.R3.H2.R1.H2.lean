import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R1

namespace Erdos1052SuccessorRatios

lemma large_product_lt (n : ℕ) :
    ∀ a b : ℕ, a < b → ∃ t : ℕ, ∀ s : Multiset ℕ,
      s.card ≤ n → (∀ p ∈ s, t < p) →
      a * (s.map (fun p => 1 + p)).prod < b * s.prod := by
  induction n with
  | zero =>
      intro a b hab
      refine ⟨0, ?_⟩
      intro s hcard _
      have hs : s = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      simpa [hs] using hab
  | succ n ih =>
      intro a b hab
      obtain ⟨t, ht⟩ := ih (a + b) (2 * b) (by omega)
      refine ⟨max t (2 * a), ?_⟩
      intro s
      rcases Multiset.empty_or_exists_mem s with rfl | ⟨p, hp⟩
      · intro _ _
        simpa using hab
      · obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hp
        intro hcard hlarge
        rw [Multiset.card_cons] at hcard
        have hp_large : 2 * a < p :=
          lt_of_le_of_lt (le_max_right t (2 * a))
            (hlarge p (Multiset.mem_cons_self p r))
        have hrest := ht r (by omega) (fun q hq =>
          lt_of_le_of_lt (le_max_left t (2 * a))
            (hlarge q (Multiset.mem_cons_of_mem hq)))
        have hfactor : 2 * a * (1 + p) ≤ (a + b) * p := by
          calc
            2 * a * (1 + p) = (2 * a) * p + 2 * a := by ring
            _ ≤ (2 * a) * p + p := Nat.add_le_add_left hp_large.le _
            _ = (2 * a + 1) * p := by ring
            _ ≤ (a + b) * p := Nat.mul_le_mul_right p (by omega)
        simp only [Multiset.map_cons, Multiset.prod_cons]
        apply Nat.lt_of_mul_lt_mul_left (a := 2)
        calc
          2 * (a * ((1 + p) * (r.map (fun q => 1 + q)).prod)) =
              (2 * a * (1 + p)) * (r.map (fun q => 1 + q)).prod := by ring
          _ ≤ ((a + b) * p) * (r.map (fun q => 1 + q)).prod :=
            Nat.mul_le_mul_right _ hfactor
          _ = ((a + b) * (r.map (fun q => 1 + q)).prod) * p := by ring
          _ < ((2 * b) * r.prod) * p :=
            Nat.mul_lt_mul_of_pos_right hrest (by omega)
          _ = 2 * (b * (p * r.prod)) := by ring

lemma bounded_product (n : ℕ) :
    ∀ a b : ℕ, 0 < a → ∃ D : ℕ, ∀ s : Multiset ℕ,
      s.card ≤ n → (∀ p ∈ s, 0 < p) →
      a * (s.map (fun p => 1 + p)).prod = b * s.prod →
      ∀ x ∈ s, x ≤ D := by
  classical
  induction n with
  | zero =>
      intro a b ha
      refine ⟨0, ?_⟩
      intro s hcard _ _ x hx
      have hs : s = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      simp [hs] at hx
  | succ n ih =>
      intro a b ha
      by_cases hab : a < b
      · obtain ⟨t, ht⟩ := large_product_lt (n + 1) a b hab
        have hbounds := fun p : ℕ =>
          ih (a * (1 + p)) (b * p) (Nat.mul_pos ha (by omega))
        choose d hd using hbounds
        refine ⟨max t ((Finset.range (t + 1)).sup d), ?_⟩
        intro s hcard hpos heq x hx
        have hsmall : ∃ p ∈ s, p ≤ t := by
          by_contra hn
          have hlarge : ∀ p ∈ s, t < p := by
            intro p hp
            exact lt_of_not_ge (fun h => hn ⟨p, hp, h⟩)
          exact (ne_of_lt (ht s hcard hlarge)) heq
        obtain ⟨p, hp, hpt⟩ := hsmall
        obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hp
        rw [Multiset.card_cons] at hcard
        simp only [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc] at heq
        rcases Multiset.mem_cons.mp hx with rfl | hxr
        · exact le_trans hpt (le_max_left _ _)
        · have hbnd := hd p r (by omega)
            (fun q hq => hpos q (Multiset.mem_cons_of_mem hq)) heq x hxr
          have hpr : p ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
          have hsup : d p ≤ (Finset.range (t + 1)).sup d := Finset.le_sup hpr
          exact hbnd.trans (hsup.trans (le_max_right _ _))
      · refine ⟨0, ?_⟩
        intro s _ hpos heq x hx
        exfalso
        have hs : s ≠ 0 := by
          intro h
          simpa [h] using hx
        have hprod : s.prod < (s.map (fun p => 1 + p)).prod := by
          simpa only [Multiset.map_id'] using
            (Multiset.prod_map_lt_prod_map hs (fun p : ℕ => p) (fun p => 1 + p)
              hpos (by
                intro p _
                change p < 1 + p
                omega))
        have hmul := Nat.mul_lt_mul_of_pos_left hprod ha
        rw [heq] at hmul
        exact (not_lt_of_ge (Nat.mul_le_mul_right s.prod (le_of_not_gt hab))) hmul

end Erdos1052SuccessorRatios

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R1.H2 := by
  intro A B N hA _
  obtain ⟨D, hD⟩ := Erdos1052SuccessorRatios.bounded_product (N + 1) A B hA
  refine ⟨D, ?_⟩
  intro x S hx hcard hpos heq
  refine hD (x ::ₘ S.val) ?_ ?_ ?_ x (Multiset.mem_cons_self x S.val)
  · rw [Multiset.card_cons]
    exact Nat.succ_le_succ hcard
  · intro p hp
    rcases Multiset.mem_cons.mp hp with rfl | hmem
    · exact hx
    · exact hpos p (Finset.mem_def.mpr hmem)
  · simp only [Multiset.map_cons, Multiset.prod_cons]
    calc
      A * ((1 + x) * (S.val.map (fun p => 1 + p)).prod) =
          ((x + 1) * A) * (S.val.map (fun p => 1 + p)).prod := by ring
      _ = B * x * S.val.prod := by
        simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id'] using heq
      _ = B * (x * S.val.prod) := by rw [mul_assoc]
