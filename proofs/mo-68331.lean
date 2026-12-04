import OMAStatements.S_mo_68331

open OMA.S_mo_68331

universe u v w i z

private lemma preserves_iff {R : Type u} [Ring R] {M : Type v} [AddCommGroup M]
    [Module R M] {I : Type i} {A : Type z} (q : (I → M) → A) (g : M ≃ₗ[R] M) :
    g ∈ isometries q ↔ ∀ x, q (fun j => g (x j)) = q x := by
  change ((fun x : I → M => q (fun j => g.symm (x j))) = q) ↔ _
  constructor
  · intro h x
    have hx := congrFun h (fun j => g (x j))
    simpa only [LinearEquiv.symm_apply_apply] using hx.symm
  · intro h
    funext x
    simpa only [LinearEquiv.apply_symm_apply] using (h (fun j => g.symm (x j))).symm

theorem OMA.solution : type_of% @OMA.S_mo_68331.main := by
  constructor
  · intro R _ M _ _ N _ _ I A q
    refine ⟨preserves_iff q, ?_⟩
    intro e
    ext h
    rw [Subgroup.mem_map, preserves_iff]
    constructor
    · rintro ⟨g, hg, rfl⟩ x
      simpa [transport, conjugate] using
        (preserves_iff q g).mp hg (fun j => e.symm (x j))
    · intro hh
      refine ⟨(conjugate e).symm h, (preserves_iff q _).mpr ?_, (conjugate e).apply_symm_apply h⟩
      intro x
      simpa [transport, conjugate] using hh (fun j => e (x j))
  · intro R _ n _ _ I A q
    let e : Matrix.GeneralLinearGroup n R ≃* ((n → R) ≃ₗ[R] (n → R)) :=
      Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv R (n → R))
    let K := isometries (R := R) q
    let H := K.comap e.toMonoidHom
    refine ⟨H, ?_, ?_⟩
    · intro g
      change e g ∈ isometries q ↔ _
      rw [preserves_iff]
      have he (v : n → R) : e g v = (↑g : Matrix n n R).mulVec v := by
        change (↑(Matrix.GeneralLinearGroup.toLin g) : Module.End R (n → R)) v = _
        exact Matrix.GeneralLinearGroup.toLin_apply g v
      simp only [he]
    · have hmap : H.map e.toMonoidHom = K := by
        ext k
        rw [Subgroup.mem_map]
        constructor
        · rintro ⟨g, hg, rfl⟩
          exact hg
        · intro hk
          refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
          change e (e.symm k) ∈ K
          simpa only [e.apply_symm_apply] using hk
      exact ⟨(e.subgroupMap H).trans (MulEquiv.subgroupCongr hmap)⟩
