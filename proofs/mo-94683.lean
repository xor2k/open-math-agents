import OMAStatements.S_mo_94683

private theorem hom_apply_eq_one_of_coprime {H K : Type} [Group H] [Group K]
    (h : (Nat.card H).Coprime (Nat.card K)) (f : H →* K) (x : H) :
    f x = 1 :=
  orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes h ((orderOf_map_dvd f x).trans (orderOf_dvd_natCard x))
      (orderOf_dvd_natCard (f x)))

private theorem split_apply {H K : Type} [Group H] [Group K]
    (h : (Nat.card H).Coprime (Nat.card K)) (f : MulAut (H × K)) (x : H) (y : K) :
    f (x, y) = ((f (x, 1)).1, (f (1, y)).2) := by
  have snd_eq_one : (f (x, 1)).2 = 1 :=
    hom_apply_eq_one_of_coprime h
      ((MonoidHom.snd H K).comp (f.toMonoidHom.comp (MonoidHom.inl H K))) x
  have fst_eq_one : (f (1, y)).1 = 1 :=
    hom_apply_eq_one_of_coprime h.symm
      ((MonoidHom.fst H K).comp (f.toMonoidHom.comp (MonoidHom.inr H K))) y
  calc
    f (x, y) = f ((x, 1) * (1, y)) := by simp
    _ = _ := by
      rw [map_mul]
      simp [Prod.mul_def, fst_eq_one, snd_eq_one]

theorem OMA.solution : type_of% @OMA.S_mo_94683.main := by
  intro H K _ _ _ _ h
  let combine : MulAut H × MulAut K →* MulAut (H × K) :=
    { toFun := fun p => p.1.prodCongr p.2
      map_one' := MulEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => MulEquiv.ext fun _ => rfl }
  refine ⟨(MulEquiv.ofBijective combine ⟨?_, ?_⟩).symm⟩
  · intro p q hpq
    apply Prod.ext
    · exact MulEquiv.ext fun x => congrArg (fun f : MulAut (H × K) => (f (x, 1)).1) hpq
    · exact MulEquiv.ext fun y => congrArg (fun f : MulAut (H × K) => (f (1, y)).2) hpq
  · intro f
    let left (g : MulAut (H × K)) :=
      (MonoidHom.fst H K).comp (g.toMonoidHom.comp (MonoidHom.inl H K))
    let right (g : MulAut (H × K)) :=
      (MonoidHom.snd H K).comp (g.toMonoidHom.comp (MonoidHom.inr H K))
    have compose (g : MulAut (H × K)) (x : H) (y : K) :
        (left g.symm (left g x), right g.symm (right g y)) = (x, y) := by
      change ((g.symm ((g (x, 1)).1, 1)).1, (g.symm (1, (g (1, y)).2)).2) = _
      rw [← split_apply h g.symm, ← split_apply h g, MulEquiv.symm_apply_apply]
    let leftEquiv : MulAut H :=
      { toFun := left f
        invFun := left f.symm
        left_inv := fun x => congrArg Prod.fst (compose f x 1)
        right_inv := fun x => congrArg Prod.fst (compose f.symm x 1)
        map_mul' := map_mul (left f) }
    let rightEquiv : MulAut K :=
      { toFun := right f
        invFun := right f.symm
        left_inv := fun y => congrArg Prod.snd (compose f 1 y)
        right_inv := fun y => congrArg Prod.snd (compose f.symm 1 y)
        map_mul' := map_mul (right f) }
    exact ⟨(leftEquiv, rightEquiv), MulEquiv.ext fun p => (split_apply h f p.1 p.2).symm⟩
