import OMAStatements.S_mo_324068

theorem OMA.solution : type_of% @OMA.S_mo_324068.main := by
  intro X _ n p uniqueLandmarks resolves H _
  have eq_one (e : H) : e = 1 := by
    have fixed : (fun i => (e : X ≃ᵢ X) (p i)) = p :=
      uniqueLandmarks _ (fun i j => (e : X ≃ᵢ X).dist_eq (p i) (p j))
    apply Subtype.ext
    apply IsometryEquiv.ext
    intro x
    change (e : X ≃ᵢ X) x = x
    apply resolves
    intro i
    calc
      dist ((e : X ≃ᵢ X) x) (p i) =
          dist ((e : X ≃ᵢ X) x) ((e : X ≃ᵢ X) (p i)) :=
        congrArg (dist ((e : X ≃ᵢ X) x)) (congrFun fixed i).symm
      _ = dist x (p i) := (e : X ≃ᵢ X).dist_eq x (p i)
  have univ_eq : (Set.univ : Set H) = {1} :=
    Set.eq_univ_of_forall (fun e => Set.mem_singleton_iff.mpr (eq_one e)) |>.symm
  apply connectedSpace_iff_univ.mpr
  rw [univ_eq]
  exact isConnected_singleton
