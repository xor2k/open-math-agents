import OMAStatements.S_mo_439056

namespace OMA.P_mo_439056

open S_mo_439056

private def G : Digraph Bool where
  Adj s t := s ≠ t

-- Distinct endpoints already exhaust the two vertices of the digraph.
private theorem internal_eq_nil {B : Set Bool} {s t : Bool} (hst : s ≠ t)
    {p : List Bool} (hp : IsPathIn G B s t p) : p = [] := by
  cases p with
  | nil => rfl
  | cons u us =>
    have hs : s ∉ u :: (us ++ [t]) := (List.nodup_cons.mp hp.1).1
    have hu : u ∉ us ++ [t] := (List.nodup_cons.mp (List.nodup_cons.mp hp.1).2).1
    have hus : u ≠ s := fun h => hs (by simp [h])
    have hut : u ≠ t := fun h => hu (by simp [h])
    cases s <;> cases t <;> cases u <;> contradiction

private theorem eq_of_twoStrong {B : Set Bool} (hB : TwoStrong G B)
    {s t : Bool} (hs : s ∈ B) (ht : t ∈ B) : s = t := by
  by_contra hst
  obtain ⟨p, q, hpq, _, hp, hq⟩ := hB s hs t ht hst
  exact hpq ((internal_eq_nil hst hp).trans (internal_eq_nil hst hq).symm)

private theorem singleton_isBlock (v : Bool) : IsBlock G {v} := by
  refine ⟨⟨v, Set.mem_singleton v⟩, ?_, ?_⟩
  · intro s hs t ht hst
    exact (hst ((Set.mem_singleton_iff.mp hs).trans (Set.mem_singleton_iff.mp ht).symm)).elim
  · intro C hsub hC u hu
    exact Set.mem_singleton_iff.mpr (eq_of_twoStrong hC hu (hsub (Set.mem_singleton v)))

private theorem no_shared (v : Bool) : ¬ IsShared G v := by
  rintro ⟨B, C, hB, hC, hne, hvB, hvC⟩
  have hBv : B = {v} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hvB, fun u hu => eq_of_twoStrong hB.2.1 hu hvB⟩
  have hCv : C = {v} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hvC, fun u hu => eq_of_twoStrong hC.2.1 hu hvC⟩
  exact hne (hBv.trans hCv.symm)

end OMA.P_mo_439056

open OMA.S_mo_439056 OMA.P_mo_439056 in
/-- The two oppositely directed arcs give strong connectivity, and the two singleton blocks
are isolated in the block-cut graph. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439056.main) := by
  intro h
  have hirrefl : Std.Irrefl G.Adj := ⟨fun _ hne => hne rfl⟩
  have hreach (s t : Bool) : Relation.ReflTransGen G.Adj s t := by
    by_cases hst : s = t
    · subst t
      exact .refl
    · exact .single hst
  have htree := h Bool G hirrefl hreach
  have hbot : blockCutGraph G = ⊥ := by
    ext x y
    cases x with
    | inl B =>
      cases y with
      | inl C => rfl
      | inr v => exact (no_shared v.1 v.2).elim
    | inr v => exact (no_shared v.1 v.2).elim
  let left : {B // IsBlock G B} ⊕ {v // IsShared G v} :=
    .inl ⟨{false}, singleton_isBlock false⟩
  let right : {B // IsBlock G B} ⊕ {v // IsShared G v} :=
    .inl ⟨{true}, singleton_isBlock true⟩
  have hwalk := htree.connected.preconnected left right
  rw [hbot, SimpleGraph.reachable_bot] at hwalk
  have hsets : ({false} : Set Bool) = {true} := congrArg Subtype.val (Sum.inl.inj hwalk)
  have hmem : false ∈ ({true} : Set Bool) := hsets ▸ Set.mem_singleton false
  simp at hmem
