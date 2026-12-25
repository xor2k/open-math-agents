import OMAStatements.S_mo_208647

namespace OMA.Proof_mo_208647

open OMA.S_mo_208647

lemma union_mem {X : Type} (I : SigmaIdeal X) (s t : Set X) (hs : s ∈ I.carrier)
    (ht : t ∈ I.carrier) : s ∪ t ∈ I.carrier := by
  have h := I.iUnion_mem (fun n => if n = 0 then s else t) (by
    intro n; by_cases h : n = 0 <;> simp [h, hs, ht])
  refine I.down _ _ h ?_
  intro x hx
  rcases hx with hx | hx
  · exact Set.mem_iUnion.2 ⟨0, by simpa using hx⟩
  · exact Set.mem_iUnion.2 ⟨1, by simpa using hx⟩

lemma countable_mem {X : Type} (I : SigmaIdeal X) (hI : Nontrivial I) (s : Set X)
    (hs : s.Countable) : s ∈ I.carrier := by
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h]; exact I.empty_mem
  · obtain ⟨f, rfl⟩ := hs.exists_eq_range h
    rw [← Set.iUnion_singleton_eq_range]
    exact I.iUnion_mem _ (fun n => hI.1 (f n))

/-- Ulam's theorem for an uncountable linear order with countable initial segments. -/
theorem ulam (X : Type) [LinearOrder X] (hX : ∀ x : X, (Set.Iio x).Countable)
    (hunc : ¬ (Set.univ : Set X).Countable) (I : SigmaIdeal X) (hI : Nontrivial I) :
    ∃ S : Set X, ¬ S.Countable ∧ ∃ A : X → Set X,
      (∀ ξ ∈ S, A ξ ∉ I.carrier) ∧
      (∀ ξ ∈ S, ∀ η ∈ S, ξ ≠ η → Disjoint (A ξ) (A η)) := by
  classical
  -- an injection of each initial segment into ℕ
  have hinj : ∀ α : X, ∃ f : Set.Iio α → ℕ, Function.Injective f := by
    intro α
    haveI : Countable (Set.Iio α) := (hX α).to_subtype
    exact exists_injective_nat _
  choose f hf using hinj
  let g : X → X → ℕ := fun α ξ => if h : ξ < α then f α ⟨ξ, h⟩ else 0
  have hg : ∀ α ξ η, ξ < α → η < α → g α ξ = g α η → ξ = η := by
    intro α ξ η hξ hη he
    simp only [g, dif_pos hξ, dif_pos hη] at he
    exact congrArg Subtype.val (hf α he)
  -- the Ulam matrix
  let U : ℕ → X → Set X := fun n ξ => {α | ξ < α ∧ g α ξ = n}
  have hrow : ∀ ξ, (⋃ n, U n ξ) = Set.Ioi ξ := by
    intro ξ; ext α
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_Ioi, U]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨g α ξ, h, rfl⟩⟩
  have hIoi : ∀ ξ, Set.Ioi ξ ∉ I.carrier := by
    intro ξ hξ
    apply hI.2
    have hc : (Set.Iic ξ).Countable := by
      rw [← Set.Iio_insert]; exact (hX ξ).insert ξ
    have := union_mem I _ _ (countable_mem I hI _ hc) hξ
    rwa [Set.Iic_union_Ioi] at this
  have hpos : ∀ ξ, ∃ n, U n ξ ∉ I.carrier := by
    intro ξ
    by_contra h
    push Not at h
    exact hIoi ξ (hrow ξ ▸ I.iUnion_mem _ h)
  choose N hN using hpos
  have hcov : (Set.univ : Set X) = ⋃ n, N ⁻¹' {n} := by
    ext x; simp
  obtain ⟨n, hn⟩ : ∃ n, ¬ (N ⁻¹' {n}).Countable := by
    by_contra h
    push Not at h
    exact hunc (hcov ▸ Set.countable_iUnion h)
  refine ⟨N ⁻¹' {n}, hn, U n, ?_, ?_⟩
  · intro ξ hξ
    have : N ξ = n := hξ
    have h := hN ξ
    rwa [this] at h
  · intro ξ _ η _ hne
    rw [Set.disjoint_left]
    rintro α ⟨h1, h2⟩ ⟨h3, h4⟩
    exact hne (hg α ξ η h1 h3 (h2.trans h4.symm))

lemma omega1_Iio (x : Omega1) : (Set.Iio x).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one]
  exact Cardinal.mk_Iio_toType_ord_lt x

lemma omega1_unc : ¬ (Set.univ : Set Omega1).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_univ, Cardinal.mk_ord_toType]
  exact lt_irrefl _

theorem omega1_antichain (I : SigmaIdeal Omega1) (hI : Nontrivial I) :
    ∃ A : Omega1 → Set Omega1, (∀ ξ, A ξ ∉ I.carrier) ∧
      (∀ ξ η, ξ ≠ η → Disjoint (A ξ) (A η)) := by
  obtain ⟨S, hS, A, hA1, hA2⟩ := ulam Omega1 omega1_Iio omega1_unc I hI
  have hcard : Cardinal.mk S = Cardinal.mk Omega1 := by
    apply le_antisymm (Cardinal.mk_set_le S)
    rw [Cardinal.mk_ord_toType]
    rw [Cardinal.countable_iff_lt_aleph_one, not_lt] at hS
    exact hS
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  refine ⟨fun ξ => A (e.symm ξ), fun ξ => hA1 _ (e.symm ξ).2, ?_⟩
  intro ξ η hne
  apply hA2 _ (e.symm ξ).2 _ (e.symm η).2
  intro h
  exact hne (e.symm.injective (Subtype.ext h))

end OMA.Proof_mo_208647

open OMA.Proof_mo_208647 OMA.S_mo_208647 in
theorem OMA.solution : type_of% @OMA.S_mo_208647.main := by
  refine ⟨fun X _ hX hunc I hI => ulam X hX hunc I hI, omega1_antichain, ?_⟩
  intro I hI hprime
  obtain ⟨A, hA1, hA2⟩ := omega1_antichain I hI
  -- two distinct points of omega_1
  have h2 : ∃ a b : Omega1, a ≠ b := by
    by_contra h
    push Not at h
    apply omega1_unc
    obtain ⟨a⟩ : Nonempty Omega1 := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      exact omega1_unc (by simp [Set.univ_eq_empty_iff.2 hne])
    have : (Set.univ : Set Omega1) = {a} := by
      ext x; simp [h x a]
    rw [this]; exact Set.countable_singleton a
  obtain ⟨a, b, hab⟩ := h2
  rcases hprime (A a) with h | h
  · exact hA1 a h
  · exact hA1 b (I.down _ _ h (fun x hx hxa => Set.disjoint_left.1 (hA2 a b hab) hxa hx))
