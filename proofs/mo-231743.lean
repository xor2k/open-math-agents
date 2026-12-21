import OMAStatements.S_mo_231743

theorem OMA.solution : type_of% @OMA.S_mo_231743.main := by
  intro k V G _ _ _ _ ρ hOne hScalar hFixed m T hAct hPerm
  by_cases hm : m = 0
  · subst m
    refine ⟨0, ?_⟩
    apply LinearMap.ext
    intro x
    funext i
    exact Fin.elim0 i
  let a : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  let S : V →ₗ[k] V :=
    { toFun := fun v => T (fun _ => v) a
      map_add' := by
        intro v w
        exact congrFun (T.map_add (fun _ => v) (fun _ => w)) a
      map_smul' := by
        intro r v
        exact congrFun (T.map_smul r (fun _ => v)) a }
  obtain ⟨c, hc⟩ := hScalar S (by
    intro g
    apply LinearMap.ext
    intro v
    exact hAct (fun _ => g) (fun _ => v) a)
  have hz (y : Fin m → V) (hy : y a = 0) : T y a = 0 := by
    apply hFixed
    intro g
    let f : Fin m → G := fun j => if j = a then g else 1
    have he : (fun j => ρ (f j) (y j)) = y := by
      funext j
      by_cases hj : j = a
      · subst j
        simp [f, hy]
      · simp [f, hj, hOne]
    have h := hAct f y a
    rw [he] at h
    simpa [f] using h.symm
  have ha (x : Fin m → V) : T x a = c • x a := by
    have h := hz (x - fun _ => x a) (sub_self (x a))
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at h
    change T x a = S (x a) at h
    rw [h, hc]
    rfl
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro x
  funext i
  change T x i = c • x i
  have h := ha (fun j => x (Equiv.swap a i j))
  rw [hPerm, Equiv.swap_apply_left] at h
  exact h
