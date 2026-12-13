import OMAStatements.S_mo_23793

open OMA.S_mo_23793

namespace OrbitProof

variable {X : Type*} [TopologicalSpace X] (D : X ≃ₜ X)

lemma invariant (F : Set X) :
    D '' F = F ↔ ∀ z, D z ∈ F ↔ z ∈ F := by
  constructor
  · intro h z
    calc
      D z ∈ F ↔ D z ∈ D '' F := by rw [h]
      _ ↔ z ∈ F := D.injective.mem_set_image
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact (h z).mpr hz
    · intro z hz
      exact ⟨D.symm z, (h _).mp (by simpa using hz), D.apply_symm_apply z⟩

lemma stable (x : X) : D '' orbit D x = orbit D x := by
  have pos (n : ℕ) : D^[n] x ∈ orbit D x := ⟨Int.ofNat n, rfl⟩
  have neg (n : ℕ) : D.symm^[n] x ∈ orbit D x := by
    cases n with
    | zero => exact pos 0
    | succ n => exact ⟨Int.negSucc n, rfl⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    cases n with
    | ofNat n =>
      change D (D^[n] x) ∈ orbit D x
      rw [← Function.iterate_succ_apply' D n x]
      exact pos _
    | negSucc n =>
      change D (D.symm^[n.succ] x) ∈ orbit D x
      rw [Function.iterate_succ_apply', D.apply_symm_apply]
      exact neg _
  · rintro _ ⟨n, rfl⟩
    cases n with
    | ofNat n =>
      cases n with
      | zero => exact ⟨_, neg 1, D.apply_symm_apply x⟩
      | succ n => exact ⟨_, pos n, (Function.iterate_succ_apply' D n x).symm⟩
    | negSucc n =>
      refine ⟨_, neg n.succ.succ, ?_⟩
      rw [Function.iterate_succ_apply', D.apply_symm_apply]
      rfl

end OrbitProof

open OrbitProof

theorem OMA.solution : type_of% @OMA.S_mo_23793.main := by
  intro X _ D
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h x
    have hx : x ∈ closure (orbit D x) := subset_closure ⟨Int.ofNat 0, rfl⟩
    rcases h _ isClosed_closure (by rw [D.image_closure, stable D x]) with he | hu
    · rw [he] at hx
      exact False.elim hx
    · intro y
      rw [hu]
      exact Set.mem_univ _
  · intro h F hc hi
    rcases F.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact Or.inl he
    right
    have hm := (invariant D F).mp hi
    have hp : Set.MapsTo D F F := fun {z} hz => (hm z).mpr hz
    have hn : Set.MapsTo D.symm F F := fun {z} hz => (hm _).mp (by simpa using hz)
    have hs : orbit D x ⊆ F := by
      rintro _ ⟨n, rfl⟩
      cases n with
      | ofNat n => exact hp.iterate n hx
      | negSucc n => exact hn.iterate (n + 1) hx
    exact Set.eq_univ_of_forall fun y => closure_minimal hs hc (h x y)
  · intro h Y _ _ f hf hi x y
    have hx : x ∈ f ⁻¹' ({f x} : Set Y) := rfl
    rcases h _ (isClosed_singleton.preimage hf)
        ((invariant D _).mpr (fun z => by simp [hi])) with he | hu
    · rw [he] at hx
      exact False.elim hx
    · have hy : y ∈ f ⁻¹' ({f x} : Set Y) := by rw [hu]; exact Set.mem_univ _
      exact Eq.symm hy
