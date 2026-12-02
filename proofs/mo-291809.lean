import OMAStatements.S_mo_291809
import Mathlib

open Set OMA.S_mo_291809

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291809.main) := by
  intro h
  let : TopologicalSpace Unit := ⊥
  let : DiscreteTopology Unit := ⟨rfl⟩
  let U : Unit → ℕ → Set Unit := fun _ _ => univ
  have hU : localBase U := by
    constructor
    · intro x n
      exact ⟨isOpen_univ, mem_univ _, subset_univ _⟩
    · intro x O _ hx
      exact ⟨0, fun y _ => Subsingleton.elim x y ▸ hx⟩
  have hUnit : cellularBound Unit 1 := by
    intro F hF hd
    apply Cardinal.mk_le_one_iff_set_subsingleton.mpr
    intro A hA B hB
    by_contra hne
    obtain ⟨a, ha⟩ := (hF A hA).2
    obtain ⟨b, hb⟩ := (hF B hB).2
    exact Set.disjoint_left.mp (hd hA hB hne) ha (Subsingleton.elim b a ▸ hb)
  let V (n : ℕ) : Set (Unit × List ℕ) := basic U 0 ((), [n])
  -- Every point of this basic open set has the same first successor index.
  have hhead {n : ℕ} {q : Unit × List ℕ} (hq : q ∈ V n) : q.2.head! = n := by
    rcases hq with rfl | ⟨x, t, _, _, _, rfl⟩ <;> rfl
  have hcenter (n : ℕ) : ((), [n]) ∈ V n := Or.inl rfl
  have hV (n : ℕ) : @IsOpen _ (reedTopology U) (V n) ∧ (V n).Nonempty :=
    ⟨TopologicalSpace.isOpen_generateFrom_of_mem ⟨0, ((), [n]), rfl⟩,
      ⟨((), [n]), hcenter n⟩⟩
  have hdisj : Disjoint (V 0) (V 1) := by
    refine Set.disjoint_left.mpr (fun q hq₀ hq₁ => ?_)
    exact Nat.zero_ne_one ((hhead hq₀).symm.trans (hhead hq₁))
  have hne : V 0 ≠ V 1 := by
    intro heq
    exact Set.disjoint_left.mp hdisj (hcenter 0) (heq ▸ hcenter 0)
  have hbound := (h Unit U hU 1).mp hUnit {V 0, V 1}
    (by
      intro s hs
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact hV 0
      · exact hV 1)
    (Set.pairwise_pair.mpr fun _ => ⟨hdisj, hdisj.symm⟩)
  exact hne (Cardinal.mk_le_one_iff_set_subsingleton.mp hbound
    (by simp) (by simp))
