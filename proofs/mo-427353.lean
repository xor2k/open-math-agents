import OMAStatements.S_mo_427353

open OMA.S_mo_427353
open CategoryTheory CategoryTheory.Limits

universe u

theorem OMA.solution : type_of% @OMA.S_mo_427353.main := by
  intro C _ _ X Y
  classical
  refine ⟨fun f g => ?_⟩
  by_contra hfg
  let A := Σ U : C, Σ V : C, U ⟶ V
  let F : A → C := fun _ => Y
  let P := ∏ᶜ F
  let k (s : Set A) : X ⟶ P := Pi.lift (fun i : A => if i ∈ s then f else g)
  let e (s : Set A) : A := ⟨X, P, k s⟩
  have he : Function.Injective e := by
    intro s t h
    have hk : k s = k t := by
      change (⟨X, P, k s⟩ : A) = ⟨X, P, k t⟩ at h
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h
    apply Set.ext
    intro i
    have hp := congrArg (fun a : X ⟶ P => a ≫ Pi.π F i) hk
    have hπ (r : Set A) : k r ≫ Pi.π F i = (if i ∈ r then f else g) := by
      exact Pi.lift_π (fun j : A => if j ∈ r then f else g) i
    rw [hπ s, hπ t] at hp
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t
    · exact iff_of_true hs ht
    · exact (hfg (by simpa [hs, ht] using hp)).elim
    · exact (hfg (by simpa [hs, ht] using hp.symm)).elim
    · exact iff_of_false hs ht
  let d : Set A := {i | ∀ s : Set A, e s = i → i ∉ s}
  have hd : e d ∉ d := fun hn => hn d rfl hn
  exact hd (fun s hs => by simpa only [he hs] using hd)
