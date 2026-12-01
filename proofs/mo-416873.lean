import OMAStatements.S_mo_416873

open Polynomial

/-- adapted from `LoeFields.realRootEquiv` in mo-119202.lean -/
private theorem existsUnique_rootLift {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R[X]) (y : S) (hy : aeval y f = 0) :
    ∃! φ : AdjoinRoot f →ₐ[R] S, φ (AdjoinRoot.root f) = y := by
  let lift := AdjoinRoot.liftAlgHom f (Algebra.ofId R S) y hy
  have hlift : lift (AdjoinRoot.root f) = y := AdjoinRoot.liftAlgHom_root _ _ _ _
  exact ⟨lift, hlift, fun φ hφ => AdjoinRoot.algHom_ext (hφ.trans hlift.symm)⟩

theorem OMA.solution : type_of% @OMA.S_mo_416873.main := by
  intro K L _ _ _ _ p _ _ x hx
  dsimp only
  let f := (minpoly K x).map (algebraMap K L)
  obtain ⟨n, hf⟩ : ∃ n : ℕ, f = (X - C x) ^ (p ^ n) :=
    IsPurelyInseparable.minpoly_eq_X_sub_C_pow K p x
  have hn : 0 < n := by
    by_contra! hn
    have hlinear : f = X - C x := by simpa [Nat.eq_zero_of_le_zero hn] using hf
    apply hx
    apply (minpoly.natDegree_eq_one_iff (A := K) (x := x)).mp
    simpa only [f, natDegree_map, natDegree_X_sub_C] using congrArg natDegree hlinear
  have hp : p.Prime := Fact.out
  have htwo : 2 ≤ p ^ n := hp.two_le.trans (le_self_pow hp.one_lt.le hn.ne')
  refine ⟨⟨n, hn, hf⟩, ?_, ?_, ?_⟩
  · exact existsUnique_rootLift f x (by simp [hf, hp.ne_zero])
  · intro φ
    have h := AdjoinRoot.aeval_algHom_eq_zero f φ
    simp only [hf, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self_apply] at h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  · intro c
    refine existsUnique_rootLift f _ ?_
    simp only [hf, map_pow, map_sub, aeval_X, aeval_C, TrivSqZeroExt.algebraMap_eq_inl,
      add_sub_cancel_left]
    exact pow_eq_zero_of_le htwo (by rw [pow_two, TrivSqZeroExt.inr_mul_inr])
