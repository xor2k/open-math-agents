import OMAStatements.S_mo_384023
open OMA.S_mo_384023

lemma oma_root_subtype_finite (K L : Type*) [Field K] [Field L] [Algebra K L]
    (p : Polynomial K) (hp : p ≠ 0) :
    Finite {x : L // Polynomial.aeval (R := K) x p = 0} := by
  classical
  have : Finite (p.rootSet L) := (p.rootSet_finite L).to_subtype
  have hmem (x : L) (hx : Polynomial.aeval (R := K) x p = 0) : x ∈ p.rootSet L := by
    exact (Polynomial.mem_rootSet_of_ne hp).2 hx
  exact Finite.of_injective
    (fun x : {x : L // Polynomial.aeval (R := K) x p = 0} =>
      (⟨x.val, hmem x.val x.property⟩ : p.rootSet L))
    (fun _ _ h => Subtype.ext (congrArg (fun y : p.rootSet L => y.val) h))

lemma oma_galois_residually_finite (K : Type*) [Field K]
    (H : Subgroup (AbsoluteGaloisGroup K)) : IsResiduallyFinite H := by
  classical
  intro g hg
  have hmove : ∃ x : AlgebraicClosure K, (g : AbsoluteGaloisGroup K) x ≠ x := by
    by_contra! h
    apply hg
    apply Subtype.ext
    apply AlgEquiv.ext
    exact h
  obtain ⟨x, hx⟩ := hmove
  let p := minpoly K x
  let R := {y : AlgebraicClosure K // Polynomial.aeval (R := K) y p = 0}
  have : Finite R :=
    oma_root_subtype_finite K (AlgebraicClosure K) p
      (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
  have hpres (e : AbsoluteGaloisGroup K) (y : R) :
      Polynomial.aeval (R := K) (e y.val) p = 0 := by
    rw [Polynomial.aeval_algHom_apply e, y.property, map_zero]
  let perm (e : AbsoluteGaloisGroup K) : Equiv.Perm R :=
    { toFun := fun y => ⟨e y.val, hpres e y⟩
      invFun := fun y => ⟨e.symm y.val, hpres e.symm y⟩
      left_inv := fun y => Subtype.ext (e.symm_apply_apply y.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  let ρ : H →* Equiv.Perm R :=
    { toFun := fun e => perm e.val
      map_one' := by ext y; rfl
      map_mul' := by intro e f; ext y; rfl }
  let y : R := ⟨x, minpoly.aeval K x⟩
  refine ⟨ρ.ker, inferInstance, Subgroup.finite_quotient_of_finiteIndex, ?_⟩
  intro h
  have he : ρ g = 1 := by
    simpa using congrArg (QuotientGroup.lift ρ.ker ρ le_rfl) h
  apply hx
  exact congrArg (fun e : Equiv.Perm R => (e y).val) he

lemma oma_finite_hom_of_fg (G F : Type*) [Group G] [Group F] [Group.FG G] [Finite F] :
    Finite (G →* F) := by
  classical
  obtain ⟨s, hs⟩ := (Group.FG.out : (⊤ : Subgroup G).FG)
  let r : (G →* F) → (s → F) := fun f x => f x.val
  apply Finite.of_injective r
  intro f g h
  apply MonoidHom.eq_of_eqOn_dense hs
  intro x hx
  exact congrFun h ⟨x, hx⟩

lemma oma_hopfian_of_fg_residually_finite (G : Type*) [Group G] [Group.FG G]
    (hres : IsResiduallyFinite G) : Hopfian G := by
  classical
  intro f hf
  suffices hh : ∀ g : G, f g = 1 → g = 1 by
    intro x y hxy
    have h := hh (x * y⁻¹) (by rw [map_mul, map_inv, hxy, mul_inv_cancel])
    exact mul_inv_eq_one.mp h
  intro g hg
  by_contra hne
  obtain ⟨N, hN, hfin, hsep⟩ := hres g hne
  have : Finite (G →* G ⧸ N) := oma_finite_hom_of_fg G (G ⧸ N)
  let P : (G →* G ⧸ N) → (G →* G ⧸ N) := fun q => q.comp f
  have hinj : Function.Injective P := by
    intro q r h
    ext x
    obtain ⟨y, rfl⟩ := hf x
    exact DFunLike.congr_fun h y
  obtain ⟨q, hq⟩ := Finite.surjective_of_injective hinj (QuotientGroup.mk' N)
  apply hsep
  have hgq := DFunLike.congr_fun hq g
  change q (f g) = (QuotientGroup.mk g : G ⧸ N) at hgq
  rw [hg, map_one] at hgq
  exact hgq.symm

theorem OMA.solution : type_of% @OMA.S_mo_384023.main := by
  intro K _ H hfg
  have hres := oma_galois_residually_finite K H
  exact ⟨hres, oma_hopfian_of_fg_residually_finite H hres⟩
