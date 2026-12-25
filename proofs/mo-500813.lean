import OMAStatements.S_mo_500813

/-!
# The combinatorial core of the Kunen inconsistency: omega-Jonsson functions

Source: https://mathoverflow.net/questions/500813
Credit: @Kay0k1

A transfinite recursion picks pairwise distinct countably infinite subsets s(A, xi) of A, one for
each large set A and each value xi, and f sends s(A, xi) to xi.
-/

open Cardinal

/-- A family of at most `#I`-many large sets admits an injective system of representatives. -/
private lemma distinct_reps {I β : Type} (S : I → Set β) (h : ∀ i, #I ≤ #(S i)) :
    ∃ c : I → β, Function.Injective c ∧ ∀ i, c i ∈ S i := by
  classical
  obtain ⟨r, hr, hord⟩ := Cardinal.ord_eq I
  have key : ∀ (i : I) (g : ∀ j, r j i → β),
      ∃ x, x ∈ S i ∧ ∀ (j : I) (hj : r j i), g j hj ≠ x := by
    intro i g
    by_contra hcon
    push_neg at hcon
    have hsub : S i ⊆ Set.range (fun j : {j // r j i} => g j.1 j.2) := by
      intro x hx
      obtain ⟨j, hj, e⟩ := hcon x hx
      exact ⟨⟨j, hj⟩, e⟩
    have h1 : #(S i) ≤ #{j // r j i} := (mk_le_mk_of_subset hsub).trans mk_range_le
    have h2 : #{j // r j i} < #I := by
      have h3 : Ordinal.typein r i < (#I).ord := by
        rw [hord]; exact Ordinal.typein_lt_type r i
      have h4 := Cardinal.lt_ord.mp h3
      rwa [Ordinal.card_typein] at h4
    exact absurd ((h i).trans h1) (not_le.mpr h2)
  have wf : WellFounded r := hr.wf
  let c : I → β := wf.fix (fun i g => Classical.choose (key i g))
  have hc : ∀ i, c i ∈ S i ∧ ∀ j, r j i → c j ≠ c i := by
    intro i
    have e : c i = Classical.choose (key i (fun j _ => c j)) := wf.fix_eq _ i
    have sp := Classical.choose_spec (key i (fun j _ => c j))
    rw [← e] at sp
    exact sp
  refine ⟨c, ?_, fun i => (hc i).1⟩
  intro a b hab
  rcases trichotomous_of r a b with h1 | h1 | h1
  · exact absurd hab ((hc b).2 a h1)
  · exact h1
  · exact absurd hab.symm ((hc a).2 b h1)

private lemma many_countable {α : Type} [Infinite α] (A : Set α) (hA : #A = #α) :
    #(ℕ → α) ≤ #{s : Set α | s ⊆ A ∧ s.Countable ∧ s.Infinite} := by
  have hprod : #(ℕ × α) = #A := by
    rw [hA, mk_prod]
    simp only [mk_eq_aleph0, lift_aleph0, lift_uzero]
    exact aleph0_mul_eq (aleph0_le_mk α)
  obtain ⟨e⟩ := Cardinal.eq.mp hprod
  have inj : ∀ g : ℕ → α, Function.Injective (fun n => (e (n, g n)).1) := by
    intro g n m hnm
    have := e.injective (Subtype.ext hnm)
    exact (Prod.mk.inj this).1
  refine mk_le_of_injective (f := fun g : ℕ → α =>
    (⟨Set.range (fun n => (e (n, g n)).1), ?_, Set.countable_range _,
      Set.infinite_range_of_injective (inj g)⟩ :
      {s : Set α | s ⊆ A ∧ s.Countable ∧ s.Infinite})) ?_
  · rintro _ ⟨n, rfl⟩
    exact (e (n, g n)).2
  · intro g g' hgg
    have hr : Set.range (fun n => (e (n, g n)).1) = Set.range (fun n => (e (n, g' n)).1) :=
      congrArg Subtype.val hgg
    funext n
    have hm : (e (n, g n)).1 ∈ Set.range (fun n => (e (n, g' n)).1) := hr ▸ ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hm
    have := Prod.mk.inj (e.injective (Subtype.ext hm))
    obtain ⟨h1, h2⟩ := this
    subst h1
    exact h2.symm

private lemma jonsson (α : Type) [Infinite α] (hpow : #(Set α) ≤ #(ℕ → α)) :
    ∃ f : Set α → α, ∀ A : Set α, #A = #α → ∀ ξ : α,
      ∃ s : Set α, s ⊆ A ∧ s.Countable ∧ s.Infinite ∧ f s = ξ := by
  classical
  let I := {A : Set α // #A = #α} × α
  have hI : #I ≤ #(Set α) := by
    have h1 : #I ≤ #(Set α × α) :=
      mk_le_of_injective (f := fun p : I => (p.1.1, p.2)) (by
        rintro ⟨⟨a, ha⟩, x⟩ ⟨⟨b, hb⟩, y⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    have h2 : #(Set α × α) = #(Set α) := by
      rw [mk_prod, lift_id, lift_id]
      have hle : #α ≤ #(Set α) := by
        rw [mk_set]; exact (cantor _).le
      exact mul_eq_left ((aleph0_le_mk α).trans hle) hle (mk_ne_zero α)
    exact h1.trans h2.le
  obtain ⟨c, cinj, cmem⟩ := distinct_reps
    (fun i : I => {s : Set α | s ⊆ i.1.1 ∧ s.Countable ∧ s.Infinite})
    (fun i => hI.trans (hpow.trans (many_countable i.1.1 i.1.2)))
  let f : Set α → α := fun s =>
    if h : ∃ i, c i = s then (Classical.choose h).2 else Classical.arbitrary α
  refine ⟨f, fun A hA ξ => ?_⟩
  let i : I := (⟨A, hA⟩, ξ)
  obtain ⟨h1, h2, h3⟩ := cmem i
  refine ⟨c i, h1, h2, h3, ?_⟩
  have hex : ∃ j, c j = c i := ⟨i, rfl⟩
  have hj : Classical.choose hex = i := cinj (Classical.choose_spec hex)
  show (if h : ∃ j, c j = c i then (Classical.choose h).2 else Classical.arbitrary α) = ξ
  rw [dif_pos hex, hj]

private lemma cover_pow (α : Type) (B : ℕ → Set α) (hcov : (⋃ n, B n) = Set.univ)
    (hsmall : ∀ n, #(Set (B n)) ≤ #α) : #(Set α) ≤ #(ℕ → α) := by
  have e : ∀ n, Nonempty (Set (B n) ↪ α) := fun n => (Cardinal.le_def _ _).mp (hsmall n)
  let E : ∀ n, Set (B n) ↪ α := fun n => Classical.choice (e n)
  refine mk_le_of_injective (f := fun (A : Set α) (n : ℕ) => E n (Subtype.val ⁻¹' A)) ?_
  intro A A' h
  ext x
  have hx : x ∈ ⋃ n, B n := by rw [hcov]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  have h1 : (Subtype.val ⁻¹' A : Set (B n)) = Subtype.val ⁻¹' A' :=
    (E n).injective (congrFun h n)
  have h2 := Set.ext_iff.mp h1 ⟨x, hn⟩
  exact h2

private def Level : ℕ → Type
  | 0 => ℕ
  | n + 1 => Set (Level n)

private lemma witness : ∃ (α : Type) (B : ℕ → Set α), Infinite α ∧ (⋃ n, B n) = Set.univ ∧
    ∀ n, #(Set (B n)) ≤ #α := by
  refine ⟨Σ n, Level n, fun n => Set.range (Sigma.mk n), ?_, ?_, ?_⟩
  · have : Infinite (Level 0) := inferInstanceAs (Infinite ℕ)
    exact Infinite.of_injective (Sigma.mk (β := Level) 0) sigma_mk_injective
  · ext ⟨n, x⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨n, x, rfl⟩
  · intro n
    have e : Level n ≃ Set.range (Sigma.mk (β := Level) n) :=
      Equiv.ofInjective _ sigma_mk_injective
    have h1 : #(Set (Set.range (Sigma.mk (β := Level) n))) = #(Level (n + 1)) :=
      mk_congr (Equiv.Set.congr e.symm)
    rw [h1]
    exact mk_le_of_injective (f := Sigma.mk (β := Level) (n + 1)) sigma_mk_injective

theorem OMA.solution : type_of% @OMA.S_mo_500813.main := by
  refine ⟨?_, cover_pow, witness⟩
  intro α _ h
  exact jonsson α h
