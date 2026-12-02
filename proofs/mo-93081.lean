import OMAStatements.S_mo_93081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_93081.main := by
  intro f A hA
  by_cases hc : ∃ c, (A ∩ f ⁻¹' {c}).Infinite
  · obtain ⟨c, hc⟩ := hc
    exact ⟨A ∩ f ⁻¹' {c}, Set.inter_subset_left, hc, Or.inl ⟨c, fun x hx => hx.2⟩⟩
  · push_neg at hc
    have hfin : ∀ m : ℕ, {x | x ∈ A ∧ f x ≤ m}.Finite := by
      intro m
      have : {x | x ∈ A ∧ f x ≤ m} = ⋃ c ∈ Finset.range (m+1), (A ∩ f ⁻¹' {c}) := by
        ext x; simp [Nat.lt_succ_iff]
      rw [this]
      exact Set.Finite.biUnion (Finset.finite_toSet _) (fun c _ => hc c)
    have step : ∀ a, ∃ b, a ∈ A → b ∈ A ∧ a < b ∧ f a < f b := by
      intro a
      by_cases ha : a ∈ A
      · have h1 : (({x | x ∈ A ∧ f x ≤ f a} ∪ Set.Iic a)).Finite :=
          (hfin _).union (Set.finite_Iic a)
        obtain ⟨b, hbA, hb⟩ := (hA.diff h1).nonempty
        have hb1 : ¬ f b ≤ f a := fun h => hb (Or.inl ⟨hbA, h⟩)
        have hb2 : ¬ b ≤ a := fun h => hb (Or.inr h)
        exact ⟨b, fun _ => ⟨hbA, by omega, by omega⟩⟩
      · exact ⟨a, fun h => absurd h ha⟩
    choose h hh using step
    obtain ⟨a0, ha0⟩ := hA.nonempty
    let s : ℕ → ℕ := fun n => h^[n] a0
    have hs : ∀ n, s n ∈ A := by
      intro n; induction n with
      | zero => exact ha0
      | succ n ih => show h^[n+1] a0 ∈ A; rw [Function.iterate_succ_apply']; exact (hh _ ih).1
    have hsucc : ∀ n, s n < s (n+1) ∧ f (s n) < f (s (n+1)) := by
      intro n; have := hh _ (hs n); rw [show s (n+1) = h (s n) from Function.iterate_succ_apply' _ _ _]
      exact ⟨this.2.1, this.2.2⟩
    have hm : StrictMono s := strictMono_nat_of_lt_succ (fun n => (hsucc n).1)
    have hm2 : StrictMono (f ∘ s) := strictMono_nat_of_lt_succ (fun n => (hsucc n).2)
    refine ⟨Set.range s, ?_, Set.infinite_range_of_injective hm.injective, Or.inr ?_⟩
    · rintro _ ⟨n, rfl⟩; exact hs n
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact hm2 (hm.lt_iff_lt.mp hij)
