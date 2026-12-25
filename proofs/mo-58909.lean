import OMAStatements.S_mo_58909

/-!
# The stable base locus is attained: B(L) = Bs|k m0 L| for one m0 and all k

Source: https://mathoverflow.net/questions/58909
Credit: @Kay0k1

Proof: by induction B (k m) is contained in B m. Choose B m0 minimal among the closed sets B m,
which is possible in a Noetherian space. Then B (n m0) lies in both B m0 and B n, so it equals
B m0 by minimality, hence B m0 lies in every B n.
Scope: stabilization only, no multiplier ideals. Partial fit.
-/

open OMA.S_mo_58909

theorem OMA.solution : type_of% @OMA.S_mo_58909.main := by
  intro X _ _ B hcl hsub
  have hmul : ∀ k m, 1 ≤ k → 1 ≤ m → B (k * m) ⊆ B m := by
    intro k m hk hm
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have e : (k + 1) * m = k * m + m := by ring
      rw [e]
      exact (hsub _ _ (Nat.mul_pos hk hm) hm).trans (Set.union_subset ih le_rfl)
  have wf : WellFounded (fun s t : TopologicalSpace.Closeds X => s < t) := by
    first
      | exact TopologicalSpace.NoetherianSpace.wellFounded_closeds
      | exact wellFounded_lt
  obtain ⟨C, ⟨⟨m0, hm0⟩, rfl⟩, hmin⟩ := wf.has_min
    (Set.range fun m : {m : ℕ // 1 ≤ m} => (⟨B m, hcl m⟩ : TopologicalSpace.Closeds X))
    ⟨_, ⟨⟨1, le_rfl⟩, rfl⟩⟩
  have hall : ∀ n, 1 ≤ n → B m0 ⊆ B n := by
    intro n hn
    have h1 : B (n * m0) ⊆ B m0 := hmul n m0 hn hm0
    have h2 : B (n * m0) ⊆ B n := by rw [mul_comm]; exact hmul m0 n hm0 hn
    have hnm : 1 ≤ n * m0 := Nat.mul_pos hn hm0
    have h3 : B (n * m0) = B m0 := by
      by_contra hne
      apply hmin ⟨B (n * m0), hcl _⟩ ⟨⟨n * m0, hnm⟩, rfl⟩
      refine lt_of_le_of_ne (fun x hx => h1 hx) ?_
      intro e
      exact hne (congrArg (fun c : TopologicalSpace.Closeds X => (c : Set X)) e)
    rw [← h3]
    exact h2
  refine ⟨m0, hm0, fun k hk => ?_⟩
  apply Set.Subset.antisymm
  · intro x hx m hm
    exact hall m hm (hmul k m0 hk hm0 hx)
  · intro x hx
    exact hx _ (Nat.mul_pos hk hm0)
