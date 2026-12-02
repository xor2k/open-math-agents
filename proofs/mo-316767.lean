import OMAStatements.S_mo_316767

open Set

private abbrev relationTopology {X : Type} (r : X → X → Prop) : TopologicalSpace X where
  IsOpen s := ∀ ⦃x y⦄, r x y → x ∈ s → y ∈ s
  isOpen_univ := fun _ _ _ _ => mem_univ _
  isOpen_inter _ _ hs ht _ _ hxy hx := ⟨hs hxy hx.1, ht hxy hx.2⟩
  isOpen_sUnion _ hs _ y hxy hx := by
    obtain ⟨s, hs', hx'⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨s, hs', hs s hs' hxy hx'⟩

private def down (x y : Bool × ℕ) : Prop := x.1 = y.1 ∧ y.2 ≤ x.2

private abbrev ambient : TopologicalSpace (Bool × ℕ) := relationTopology down

private def fiber (b : Bool) : Set (Bool × ℕ) := {x | x.1 = b}

private lemma compl_fiber (b : Bool) : (fiber b)ᶜ = fiber (!b) := by
  ext ⟨i, n⟩
  cases b <;> cases i <;> simp [fiber]

private lemma fiber_ne_empty (b : Bool) : fiber b ≠ ∅ :=
  nonempty_iff_ne_empty.mp ⟨(b, 0), rfl⟩

private lemma fiber_ne_univ (b : Bool) : fiber b ≠ univ := by
  intro h
  have hc : (fiber b)ᶜ = ∅ := by rw [h, compl_univ]
  exact fiber_ne_empty (!b) ((compl_fiber b).symm.trans hc)

private lemma missing_fiber {t : TopologicalSpace (Bool × ℕ)}
    (ht : @PreconnectedSpace _ t) : ∃ b, ¬ @IsOpen _ t (fiber b) := by
  by_contra! h
  have hc : @IsClosed _ t (fiber false) := by
    apply isOpen_compl_iff.mp
    rw [compl_fiber]
    exact h true
  exact ((@isClopen_iff _ t ht _).mp ⟨hc, h false⟩).elim
    (fiber_ne_empty false) (fiber_ne_univ false)

private lemma preconnected_of_cross {t : TopologicalSpace (Bool × ℕ)}
    (ht : ambient ≤ t) (b : Bool) (n : ℕ)
    (hcross : ∀ s, @IsOpen _ t s → (b, n) ∈ s → (!b, 0) ∈ s) :
    @PreconnectedSpace _ t := by
  apply (@preconnectedSpace_iff_clopen _ t).mpr
  intro s hs
  have same {x y : Bool × ℕ} (h : ∀ u, @IsOpen _ t u → x ∈ u → y ∈ u) :
      x ∈ s ↔ y ∈ s :=
    ⟨h s hs.2, not_imp_not.mp (h sᶜ hs.1.isOpen_compl)⟩
  have hbase (i : Bool) (m : ℕ) : (i, m) ∈ s ↔ (i, 0) ∈ s :=
    same fun u hu => ht u hu (show down (i, m) (i, 0) from ⟨rfl, Nat.zero_le _⟩)
  have hagree : (b, 0) ∈ s ↔ (!b, 0) ∈ s := (hbase b n).symm.trans (same hcross)
  have hmem (i : Bool) (m : ℕ) : (i, m) ∈ s ↔ (b, 0) ∈ s := by
    rw [hbase i m]
    by_cases hi : i = b
    · rw [hi]
    · rw [Bool.eq_not_of_ne hi]
      exact hagree.symm
  by_cases h : (b, 0) ∈ s
  · right
    ext ⟨i, n⟩
    simp [hmem, h]
  · left
    ext ⟨i, n⟩
    simp [hmem, h]

private lemma exists_finer_preconnected {t : TopologicalSpace (Bool × ℕ)}
    (ht : ambient ≤ t) (hc : @PreconnectedSpace _ t) :
    ∃ t', ambient ≤ t' ∧ t' ≤ t ∧ @PreconnectedSpace _ t' ∧ t' ≠ t := by
  classical
  obtain ⟨b, hb⟩ := missing_fiber hc
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (b, n) ∉ @interior _ t (fiber b) := by
    by_contra! h
    apply hb
    apply subset_interior_iff_isOpen.mp
    rintro ⟨i, n⟩ (rfl : i = b)
    exact h n
  -- An open set containing the chosen point must meet the opposite fiber.
  have hcross (s : Set (Bool × ℕ)) (hs : @IsOpen _ t s) (hns : (b, n) ∈ s) :
      (!b, 0) ∈ s := by
    by_contra h₀
    have hs' : s ⊆ fiber b := by
      intro y hy
      by_contra hyb
      have hyb' : y.1 = !b := Bool.eq_not_of_ne hyb
      exact h₀ (ht s hs (show down y (!b, 0) from ⟨hyb', Nat.zero_le _⟩) hy)
    exact hn (interior_maximal hs' hs hns)
  -- Move the implication to the successor so that the initial segment through n becomes open.
  let t' := relationTopology fun x y =>
    down x y ∨ (x = (b, n + 1) ∧ y = (!b, 0))
  have hle : ambient ≤ t' := fun _ hs _ _ hxy => hs (Or.inl hxy)
  have hle' : t' ≤ t := by
    intro s hs x y hxy hx
    rcases hxy with hxy | ⟨rfl, rfl⟩
    · exact ht s hs hxy hx
    · exact hcross s hs (ht s hs (show down (b, n + 1) (b, n) from ⟨rfl, Nat.le_succ _⟩) hx)
  have hcross' : ∀ s, @IsOpen _ t' s → (b, n + 1) ∈ s → (!b, 0) ∈ s :=
    fun _ hs => hs (Or.inr ⟨rfl, rfl⟩)
  refine ⟨t', hle, hle', preconnected_of_cross hle b (n + 1) hcross', ?_⟩
  let s : Set (Bool × ℕ) := {x | x.1 = b ∧ x.2 ≤ n}
  have hs : @IsOpen _ t' s := by
    intro x y hxy hx
    rcases hxy with hxy | ⟨rfl, rfl⟩
    · exact ⟨hxy.1.symm.trans hx.1, hxy.2.trans hx.2⟩
    · exact (Nat.not_succ_le_self n hx.2).elim
  intro heq
  have h' : (!b, 0) ∈ s := hcross s (heq ▸ hs) ⟨rfl, le_rfl⟩
  exact (Bool.not_eq_self b).mp h'.1

theorem OMA.solution : type_of% @OMA.S_mo_316767.main := by
  intro h
  obtain ⟨t, ht, hc, hmax⟩ := h (Bool × ℕ) ambient
  obtain ⟨t', h₁, h₂, hc', hne⟩ := exists_finer_preconnected ht hc
  exact hne (hmax t' h₁ h₂ hc')
