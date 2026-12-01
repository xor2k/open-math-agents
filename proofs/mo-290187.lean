import OMAStatements.S_mo_290187

namespace OMA_mo_290187

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open OMA.S_mo_290187

-- Use the category of presheaves on the one-object category of the cyclic group of order two.
private abbrev K := Multiplicative (ZMod 2)
private abbrev Site := SingleObj K
private abbrev J : GrothendieckTopology Site := ⊥
private abbrev S := Sheaf J (Type 0)
private abbrev Fiber := K → K

private abbrev arrow {U V : Siteᵒᵖ} (f : U ⟶ V) : K := f.unop

private abbrev point : Siteᵒᵖ := op (SingleObj.star K)

private theorem eq_of_app_eq {P Q : S} {f g : P ⟶ Q}
    (h : ∀ (U : Siteᵒᵖ) (x : P.obj.obj U), f.hom.app U x = g.hom.app U x) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact ConcreteCategory.hom_ext (f.hom.app U) (g.hom.app U) (h U)

private def regularPresheaf : Siteᵒᵖ ⥤ Type 0 where
  obj _ := K
  map f := ↾fun b => b * arrow f
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro b
    exact mul_one b
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro b
    exact (mul_assoc b (arrow f) (arrow g)).symm

private def regular : S := ⟨regularPresheaf, Presheaf.isSheaf_bot _⟩

-- The two actions on the group of functions are trivial and by translation of the argument.
private def restrict (twisted : Bool) (k : K) (x : Fiber) : Fiber :=
  if twisted then fun i => x (k * i) else x

private def groupPresheaf (twisted : Bool) : Siteᵒᵖ ⥤ Type 0 where
  obj _ := Fiber
  map f := ↾restrict twisted (arrow f)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    change restrict twisted 1 x = x
    cases twisted
    · rfl
    · funext i
      exact congrArg x (one_mul i)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change restrict twisted (arrow f * arrow g) x =
      restrict twisted (arrow g) (restrict twisted (arrow f) x)
    cases twisted
    · rfl
    · funext i
      exact congrArg x (mul_assoc (arrow f) (arrow g) i)

private def groupSheaf (twisted : Bool) : S := ⟨groupPresheaf twisted, Presheaf.isSheaf_bot _⟩

private def groupObject (twisted : Bool) : Grp S where
  X := groupSheaf twisted
  grp :=
    { one := ⟨{ app _ := ↾fun _ => (1 : Fiber)
                naturality := by intros; cases twisted <;> rfl }⟩
      mul := ⟨{ app _ := ↾fun (xy : Fiber × Fiber) => xy.1 * xy.2
                naturality := by intros; cases twisted <;> rfl }⟩
      inv := ⟨{ app _ := ↾fun (x : Fiber) => (x⁻¹ : Fiber)
                naturality := by intros; cases twisted <;> rfl }⟩
      one_mul := by
        apply eq_of_app_eq
        intro _ x
        change PUnit × Fiber at x
        exact one_mul x.2
      mul_one := by
        apply eq_of_app_eq
        intro _ x
        change Fiber × PUnit at x
        exact mul_one x.1
      mul_assoc := by
        apply eq_of_app_eq
        intro _ x
        change (Fiber × Fiber) × Fiber at x
        exact mul_assoc x.1.1 x.1.2 x.2
      left_inv := by
        apply eq_of_app_eq
        intro _ x
        change Fiber at x
        exact inv_mul_cancel x
      right_inv := by
        apply eq_of_app_eq
        intro _ x
        change Fiber at x
        exact mul_inv_cancel x }

private theorem support_iff (P : S) :
    HasGlobalSupport P ↔ Nonempty (P.obj.obj point) := by
  let F : S ⥤ Siteᵒᵖ ⥤ Type 0 := (sheafBotEquivalence (A := Type 0) (C := Site)).functor
  change Epi (toUnit P) ↔ _
  rw [← F.epi_map_iff_epi (f := toUnit P), NatTrans.epi_iff_epi_app]
  constructor
  · intro h
    obtain ⟨p, _⟩ := (epi_iff_surjective _).mp (h point) PUnit.unit
    exact ⟨p⟩
  · rintro ⟨p⟩ U
    have hU : U = point := Subsingleton.elim _ _
    subst U
    exact (epi_iff_surjective _).mpr (fun _ => ⟨p, @Subsingleton.elim PUnit _ _ _⟩)

private def localEquiv : K × Fiber ≃ K × Fiber where
  toFun bx := (bx.1, fun i => bx.2 (bx.1 * i))
  invFun bx := (bx.1, fun i => bx.2 (bx.1⁻¹ * i))
  left_inv := by
    rintro ⟨b, x⟩
    refine Prod.ext ?_ ?_
    · rfl
    · funext i
      change x (b * (b⁻¹ * i)) = x i
      rw [← mul_assoc, mul_inv_cancel, one_mul]
  right_inv := by
    rintro ⟨b, x⟩
    refine Prod.ext ?_ ?_
    · rfl
    · funext i
      change x (b⁻¹ * (b * i)) = x i
      rw [← mul_assoc, inv_mul_cancel, one_mul]

private def localIso : regular ⊗ (groupObject false).X ≅ regular ⊗ (groupObject true).X := by
  refine ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => localEquiv.toIso) ?_)
  intro U V f
  apply ConcreteCategory.hom_ext
  intro bx
  change K × Fiber at bx
  change (bx.1 * arrow f, fun i => bx.2 ((bx.1 * arrow f) * i)) =
    (bx.1 * arrow f, fun i => bx.2 (bx.1 * (arrow f * i)))
  exact Prod.ext rfl (funext fun i => congrArg bx.2 (mul_assoc _ _ _))

private theorem locallyIso : LocallyIsoGroups (groupObject false) (groupObject true) := by
  refine ⟨regular, (support_iff regular).2 ⟨(1 : K)⟩, localIso, ?_, ?_, ?_⟩
  all_goals
    apply eq_of_app_eq
    intros
    rfl

private theorem noBitorsor : ¬ ExistsBitorsor (groupObject false) (groupObject true) := by
  rintro ⟨P, L, R, ⟨hs, ⟨_, hAssoc⟩, hleft⟩, ⟨_, _, hright⟩, hComm⟩
  obtain ⟨p⟩ := (support_iff P).mp hs
  let eval := (sheafSections J (Type 0)).obj point
  let actLeft (g : Fiber) (q : P.obj.obj point) := L.hom.app point (g, q)
  let actRight (q : P.obj.obj point) (x : Fiber) := R.hom.app point (q, x)
  have leftTrans (q : P.obj.obj point) : ∃ g : Fiber, actLeft g p = q := by
    let e := (eval.mapIso (asIso (lift L (snd (groupObject false).X P)))).toEquiv
    obtain ⟨⟨g, z⟩, hgz⟩ := e.surjective (q, p)
    change (actLeft g z, z) = (q, p) at hgz
    obtain ⟨hg, rfl⟩ := Prod.mk.inj hgz
    exact ⟨g, hg⟩
  have rightFree (q : P.obj.obj point) : Function.Injective (actRight q) := by
    intro x y heq
    let e := (eval.mapIso (asIso (lift (fst P (groupObject true).X) R))).toEquiv
    have h : e (q, x) = e (q, y) := by
      change (q, actRight q x) = (q, actRight q y)
      rw [heq]
    exact congrArg Prod.snd (e.injective h)
  have leftAssoc (g a : Fiber) (q : P.obj.obj point) :
      actLeft g (actLeft a q) = actLeft (g * a) q :=
    congrArg (fun f => f.hom.app point ((g, a), q)) hAssoc
  have commute (g : Fiber) (q : P.obj.obj point) (x : Fiber) :
      actLeft g (actRight q x) = actRight (actLeft g q) x :=
    congrArg (fun f => f.hom.app point ((g, q), x)) hComm
  let σ : point ⟶ point :=
    (show SingleObj.star K ⟶ SingleObj.star K from Multiplicative.ofAdd (1 : ZMod 2)).op
  let move (q : P.obj.obj point) := P.obj.map σ q
  let twist (x : Fiber) := restrict true (arrow σ) x
  have leftNatural (g : Fiber) (q : P.obj.obj point) :
      actLeft g (move q) = move (actLeft g q) :=
    congrArg (fun (f : Fiber × P.obj.obj point ⟶ P.obj.obj point) => f (g, q))
      (L.hom.naturality σ)
  have rightNatural (q : P.obj.obj point) (x : Fiber) :
      actRight (move q) (twist x) = move (actRight q x) :=
    congrArg (fun (f : P.obj.obj point × Fiber ⟶ P.obj.obj point) => f (q, x))
      (R.hom.naturality σ)
  obtain ⟨a, ha⟩ := leftTrans (move p)
  -- The site automorphism acts on the torsor by a left translation.
  have move_eq (q : P.obj.obj point) : move q = actLeft a q := by
    obtain ⟨g, rfl⟩ := leftTrans q
    calc
      move (actLeft g p) = actLeft g (move p) := (leftNatural g p).symm
      _ = actLeft g (actLeft a p) := by rw [ha]
      _ = actLeft (g * a) p := leftAssoc g a p
      _ = actLeft (a * g) p := by rw [mul_comm g a]
      _ = actLeft a (actLeft g p) := (leftAssoc a g p).symm
  -- Commutation and freeness force the same automorphism to fix every right group element.
  have twist_eq (x : Fiber) : twist x = x := rightFree (move p) (calc
    actRight (move p) (twist x) = move (actRight p x) := rightNatural p x
    _ = actLeft a (actRight p x) := move_eq _
    _ = actRight (actLeft a p) x := commute a p x
    _ = actRight (move p) x := by rw [ha])
  have he := congrFun (twist_eq id) (1 : K)
  change arrow σ * 1 = 1 at he
  rw [mul_one] at he
  exact one_ne_zero (show (1 : ZMod 2) = 0 from he)

end OMA_mo_290187

open OMA_mo_290187 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290187.main) := by
  intro h
  exact noBitorsor (h Site J (groupObject false) (groupObject true) locallyIso)
