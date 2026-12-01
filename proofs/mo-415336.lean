import OMAStatements.S_mo_415336

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open OMA.S_mo_415336

private abbrev cyclicCategory : EnrichedCategory Type Unit where
  Hom _ _ := Fin 4
  id _ := ↾fun _ => 0
  comp _ _ _ := ↾fun p => p.1 + p.2
  id_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    change 0 + x = x
    exact zero_add x
  comp_id _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    change x + 0 = x
    exact add_zero x
  assoc _ _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    change (p.1 + p.2.1) + p.2.2 = p.1 + (p.2.1 + p.2.2)
    exact add_assoc _ _ _

private def identityHom : ∀ X Y, cyclicCategory.Hom X Y ⟶ cyclicCategory.Hom X Y :=
  fun _ _ => 𝟙 _

private def inversionHom : ∀ X Y, cyclicCategory.Hom X Y ⟶ cyclicCategory.Hom X Y :=
  fun _ _ => ↾fun (x : Fin 4) => -x

private lemma identityPreserves : PreservesEnrichment cyclicCategory cyclicCategory identityHom := by
  constructor <;> intros <;> simp [identityHom]

private lemma inversionPreserves : PreservesEnrichment cyclicCategory cyclicCategory inversionHom := by
  constructor
  · intro X
    apply ConcreteCategory.hom_ext
    intro u
    change -(0 : Fin 4) = 0
    exact neg_zero
  · intro X Y Z
    apply ConcreteCategory.hom_ext
    intro p
    change Fin 4 × Fin 4 at p
    change -(p.1 + p.2) = -p.1 + -p.2
    exact neg_add _ _

/-- The orbits of inversion are represented by 0, 1, and 2. -/
private def orbitProjection : (Fin 4 : Type) ⟶ Fin 3 :=
  ↾(![0, 1, 2, 1] : Fin 4 → Fin 3)

private def orbitRepresentative : (Fin 3 : Type) ⟶ Fin 4 :=
  ↾(![0, 1, 2] : Fin 3 → Fin 4)

private lemma orbitCoequalizer (X Y : Unit) :
    IsCoequalizer (identityHom X Y) (inversionHom X Y) (orbitProjection) := by
  constructor
  · apply ConcreteCategory.hom_ext
    intro x
    change Fin 4 at x
    change orbitProjection x = orbitProjection (-x)
    decide +revert
  · intro Z k hk
    have h13 : k (1 : Fin 4) = k (3 : Fin 4) :=
      types_congr_hom hk (1 : Fin 4)
    have fac : orbitProjection ≫ orbitRepresentative ≫ k = k := by
      apply ConcreteCategory.hom_ext
      intro x
      change Fin 4 at x
      change k (orbitRepresentative (orbitProjection x)) = k x
      fin_cases x
      · rfl
      · rfl
      · rfl
      · exact h13
    refine ⟨orbitRepresentative ≫ k, fac, ?_⟩
    intro l hl
    apply ConcreteCategory.hom_ext
    intro x
    have hx : orbitProjection (orbitRepresentative x) = x := by decide +revert
    have hlx := types_congr_hom hl (orbitRepresentative x)
    change l (orbitProjection (orbitRepresentative x)) = k (orbitRepresentative x) at hlx
    rwa [hx] at hlx

/-- Translation by 1 takes the pair (1, 3) to the pair (2, 0). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415336.main) := by
  intro claim
  obtain ⟨E, e, hE⟩ := claim Type Unit cyclicCategory cyclicCategory
    identityHom inversionHom identityHom identityPreserves inversionPreserves identityPreserves
    (by intros; simp [identityHom]) (fun _ _ => Fin 3) (fun _ _ => orbitProjection)
    orbitCoequalizer
  let e' : E.Hom () () = Fin 3 := congrFun (congrFun e ()) ()
  let p : (Fin 4 : Type) ⟶ E.Hom () () := orbitProjection ≫ eqToHom e'.symm
  have hcomp (a b : Fin 4) : p (a + b) = E.comp () () () (p a, p b) :=
    types_congr_hom (hE.2 () () ()) (a, b)
  have h13 : p 1 = p 3 := rfl
  have h20 : p 2 = p 0 := calc
    p 2 = E.comp () () () (p 1, p 1) := hcomp 1 1
    _ = E.comp () () () (p 3, p 1) := by rw [← h13]
    _ = p 0 := (hcomp 3 1).symm
  have hq : orbitProjection 2 = orbitProjection 0 :=
    (eqToIso e').symm.toEquiv.injective h20
  exact (by decide : (2 : Fin 3) ≠ 0) hq

