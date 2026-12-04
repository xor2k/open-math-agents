import OMAStatements.S_mo_178624
open OMA.S_mo_178624

lemma mo178624_ss (R S : Type*) [Ring R] [Ring S] (p : R →+* S)
    (hp : Function.Surjective p) :
    letI := Module.compHom S p
    IsSemisimpleModule R S ↔ IsSemisimpleRing S := by
  let := Module.compHom S p
  let e : Submodule R S ≃o Submodule S S :=
    { toFun := fun U =>
        { carrier := U.carrier
          zero_mem' := U.zero_mem
          add_mem' := U.add_mem
          smul_mem' := by
            intro a x hx
            obtain ⟨r, rfl⟩ := hp a
            exact U.smul_mem r hx }
      invFun := fun U =>
        { carrier := U.carrier
          zero_mem' := U.zero_mem
          add_mem' := U.add_mem
          smul_mem' := fun r _ hx => U.smul_mem (p r) hx }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  change IsSemisimpleModule R S ↔ IsSemisimpleModule S S
  constructor <;> intro h <;> let := h
  · refine { toComplementedLattice := ⟨?_⟩ }
    intro U
    obtain ⟨V, hV⟩ := exists_isCompl (e.symm U)
    exact ⟨e V, by simpa using e.isCompl hV⟩
  · refine { toComplementedLattice := ⟨?_⟩ }
    intro U
    obtain ⟨V, hV⟩ := exists_isCompl (e U)
    exact ⟨e.symm V, by simpa using e.symm.isCompl hV⟩

theorem OMA.solution : type_of% @OMA.S_mo_178624.main := by
  classical
  intro A _ G _
  let p := GradedRing.projZeroRingHom' G
  have hp_eval (x : A) : p x = DirectSum.decompose G x 0 := by
    rfl
  have hp_id (x : G 0) : p x = x := by
    rw [hp_eval, DirectSum.decompose_of_mem G x.property]
    simp
  have hp_pos (n : ℕ) (hn : 0 < n) (x : A) (hx : x ∈ G n) : p x = 0 := by
    rw [hp_eval, DirectSum.decompose_of_mem G hx]
    simp [DirectSum.of_eq_of_ne, hn.ne]
  have hp_surj : Function.Surjective p := fun x => ⟨x, hp_id x⟩
  refine ⟨p, hp_surj, hp_id, hp_pos, fun x => by rw [hp_eval],
    ⟨RingHom.quotientKerEquivOfSurjective hp_surj⟩, ?_⟩
  let := Module.compHom (G 0) p
  refine ⟨fun _ _ => rfl, ?_, mo178624_ss A (G 0) p hp_surj⟩
  intro n m a ha x hx hnm
  by_cases hm : m = 0
  · subst m
    have hn : 0 < n := Nat.pos_of_ne_zero (by simpa using hnm)
    change p a * x = 0
    rw [hp_pos n hn a ha, zero_mul]
  · rw [hx hm, smul_zero]
