import OMAStatements.S_mo_482832

open CategoryTheory OMA.S_mo_482832

theorem OMA.solution : type_of% @OMA.S_mo_482832.main := by
  intro G X _ _
  let thin (p q : HomotopyFiber G X) : Subsingleton (p ⟶ q) :=
    ⟨fun f h => Subtype.ext (mul_right_cancel (f.2.2.trans h.2.2.symm))⟩
  let F : HomotopyFiber G X ⥤ Discrete X :=
    { obj := fun p => Discrete.mk (p.g⁻¹ • p.x)
      map := fun {p q} f => eqToHom (by
        change Discrete.mk (p.g⁻¹ • p.x) = Discrete.mk (q.g⁻¹ • q.x)
        obtain ⟨h, hx, hg⟩ := f
        rw [← hx, ← hg, mul_inv_rev, mul_smul, inv_smul_smul])
      map_id := by intros; apply Subsingleton.elim
      map_comp := by intros; apply Subsingleton.elim }
  let H : Discrete X ⥤ HomotopyFiber G X :=
    Discrete.functor (fun x => ⟨x, 1⟩)
  let η : 𝟭 (HomotopyFiber G X) ≅ F ⋙ H :=
    NatIso.ofComponents (fun p => by
      have f : p ⟶ (⟨p.g⁻¹ • p.x, 1⟩ : HomotopyFiber G X) :=
        ⟨p.g⁻¹, rfl, inv_mul_cancel p.g⟩
      exact asIso f) (by intros; apply Subsingleton.elim)
  let ε : H ⋙ F ≅ 𝟭 (Discrete X) :=
    NatIso.ofComponents (fun x => eqToIso (by
      change Discrete.mk ((1 : G)⁻¹ • x.as) = x
      refine congrArg Discrete.mk (show (1 : G)⁻¹ • x.as = x.as from ?_)
      simpa only [one_smul] using inv_smul_smul (1 : G) x.as))
      (by intros; apply Subsingleton.elim)
  exact ⟨CategoryTheory.Equivalence.mk F H η ε, fun _ => rfl, fun _ => rfl⟩
