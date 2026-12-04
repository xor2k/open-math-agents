import OMAStatements.S_wp_advances_in_mathematics

open OMA.S_wp_advances_in_mathematics

lemma OMA.wp_advances_in_mathematics_no_regular (I : Type) (D : Ultrafilter I) : ¬ IsRegularUltrafilter I D := by
  classical
  rintro ⟨J, hJ, X, hX, hbound⟩
  cases finite_or_infinite I with
  | inl hfin =>
    have hp : ∃ i : I, ∀ j, i ∈ X j := by
      by_contra hn
      push Not at hn
      choose j hj using hn
      have hm : (⋂ i : I, X (j i)) ∈ (D : Filter I) := by
        exact Filter.iInter_mem.mpr fun i => hX (j i)
      obtain ⟨i, hi⟩ := Filter.nonempty_of_mem hm
      exact hj i (Set.mem_iInter.mp hi i)
    obtain ⟨i, hi⟩ := hp
    let e : J ↪ {j // i ∈ X j} := ⟨fun j => ⟨j, hi j⟩, fun _ _ h => congrArg Subtype.val h⟩
    have hle := Cardinal.mk_le_of_injective e.injective
    rw [hJ] at hle
    exact (not_lt_of_ge hle) (hbound i)
  | inr hinf =>
    have hex (j : J) : ∃ i, i ∈ X j :=
      Filter.nonempty_of_mem (show X j ∈ (D : Filter I) from hX j)
    choose f hf using hex
    have he (i : I) : Nonempty ({j // i ∈ X j} ↪ I) := by
      have hi : Cardinal.mk {j // i ∈ X j} ≤ Cardinal.mk I :=
        Order.le_of_lt_succ (hbound i)
      exact (Cardinal.le_def {j // i ∈ X j} I).mp hi
    let e (i : I) : {j // i ∈ X j} ↪ I := Classical.choice (he i)
    let g (j : J) : I × I := (f j, e (f j) ⟨j, hf j⟩)
    have hg : Function.Injective g := by
      intro j k h
      have h₁ : f j = f k := congrArg Prod.fst h
      have h₂ : e (f j) ⟨j, hf j⟩ = e (f k) ⟨k, hf k⟩ := congrArg Prod.snd h
      have hh : ∀ i l (hj : i ∈ X j) (hk : l ∈ X k), i = l →
          e i ⟨j, hj⟩ = e l ⟨k, hk⟩ → j = k := by
        intro i l hj hk hil
        subst l
        intro heq
        exact congrArg Subtype.val ((e i).injective heq)
      exact hh _ _ (hf j) (hf k) h₁ h₂
    have hle := Cardinal.mk_le_of_injective hg
    rw [hJ, Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.mul_eq_self (Cardinal.aleph0_le_mk I)] at hle
    exact (not_le_of_gt (Order.lt_succ (Cardinal.mk I))) hle

theorem OMA.solution : type_of% @OMA.S_wp_advances_in_mathematics.main := by
  intro L
  have hall (T1 T2 : L.Theory) : KeislerOrder L T1 T2 := by
    intro I D hD _
    exact (OMA.wp_advances_in_mathematics_no_regular I D hD).elim
  exact ⟨fun T1 T2 _ _ => Or.inl (hall T1 T2), fun ⟨f, _, hf⟩ => (hf 0).2 (hall _ _)⟩
