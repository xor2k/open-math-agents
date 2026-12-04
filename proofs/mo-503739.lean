import OMAStatements.S_mo_503739

open OMA.S_mo_503739

theorem OMA.solution : type_of% @OMA.S_mo_503739.main := by
  classical
  intro L M _ _ _ _ _ _ G _ hG
  let K := fixedSubalgebra G hG
  let j : K →ₗ[ℝ] L := K.toSubmodule.subtype
  have hj : Function.Injective j := Subtype.val_injective
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective j (LinearMap.ker_eq_bot.mpr hj)
  let res (n : ℕ) : Cochain L M n →ₗ[ℝ] Cochain K M n :=
    { toFun := fun f => f.compLinearMap j
      map_add' := by
        intro f g
        apply AlternatingMap.ext
        intro x
        rfl
      map_smul' := by
        intro r f
        apply AlternatingMap.ext
        intro x
        rfl }
  have hres (n : ℕ) (f : Cochain L M n) (x : Fin n → K) :
      res n f x = f (fun i => (x i : L)) := rfl
  refine ⟨res, ?_, hres, ?_⟩
  · intro n f
    refine ⟨f.compLinearMap p, ?_⟩
    apply AlternatingMap.ext
    intro x
    change f (fun i => p (j (x i))) = f x
    congr 1
    funext i
    exact LinearMap.congr_fun hp (x i)
  · intro n f x
    have ha : actionSum (res n f) x = actionSum f (fun i => (x i : L)) := rfl
    cases n with
    | zero => exact ha
    | succ n =>
      change actionSum (res (n + 1) f) x + bracketSum (res (n + 1) f) x =
        actionSum f (fun i => (x i : L)) + bracketSum f (fun i => (x i : L))
      rw [ha]
      congr 1
      unfold bracketSum
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro k hk
      split_ifs
      · rw [hres]
        congr 2
        funext a
        refine Fin.cases ?_ (fun b => ?_) a
        · rfl
        · simp
      · rfl
