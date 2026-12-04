import OMAStatements.S_mo_143909
open OMA.S_mo_143909

lemma OMA.mo143909_finset {G : Type*} [Group G]
    (hp : ∀ a b : G, ∃ c : G, ∃ n m : ℤ, a = c ^ n ∧ b = c ^ m)
    (s : Finset G) : ∃ c : G, Subgroup.closure (s : Set G) ≤ Subgroup.zpowers c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, n, m, han, hbm⟩ := hp a b
      refine ⟨c, ?_⟩
      rw [Subgroup.closure_le]
      intro x hx
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact ⟨n, han.symm⟩
      · have hx' := hb (Subgroup.subset_closure hx)
        rcases hx' with ⟨k, hk⟩
        refine ⟨m * k, ?_⟩
        change b ^ k = x at hk
        change c ^ (m * k) = x
        rw [zpow_mul, ← hbm, hk]

theorem OMA.solution : type_of% @OMA.S_mo_143909.main := by
  intro G inst
  constructor
  · intro hp a b
    obtain ⟨c, n, m, rfl, rfl⟩ := hp a b
    exact (Commute.refl c).zpow_zpow n m
  · constructor
    · intro hp H hH
      obtain ⟨s, hs⟩ := hH
      obtain ⟨c, hc⟩ := OMA.mo143909_finset hp s
      rw [hs] at hc
      exact isCyclic_of_injective (Subgroup.inclusion hc) (Subgroup.inclusion_injective hc)
    · intro hp a b
      classical
      let s : Finset G := {a, b}
      let H := Subgroup.closure (s : Set G)
      have ha : a ∈ H := Subgroup.subset_closure (by simp [s])
      have hb : b ∈ H := Subgroup.subset_closure (by simp [s])
      have hcyc : IsCyclic H := hp H ⟨s, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c : H, Function.Surjective (fun n : ℤ => c ^ n) :=
        IsCyclic.exists_zpow_surjective
      obtain ⟨n, hn⟩ := hc ⟨a, ha⟩
      obtain ⟨m, hm⟩ := hc ⟨b, hb⟩
      exact ⟨c, n, m, congrArg Subtype.val hn.symm, congrArg Subtype.val hm.symm⟩
