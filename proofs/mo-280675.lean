import OMAStatements.S_mo_280675
open OMA.S_mo_280675

def moTarget (R K : Type) [CommRing R] [Field K] [Algebra R K] : Sh R K where
  A := PUnit
  B := K
  ag := inferInstance
  bg := inferInstance
  am := inferInstance
  bm := inferInstance
  res := 0
  compat := by simp

def moSource (R K : Type) [CommRing R] [Field K] [Algebra R K] : Sh R K where
  A := R
  B := K
  ag := inferInstance
  bg := inferInstance
  am := inferInstance
  bm := inferInstance
  res := (algebraMap R K).toAddMonoidHom
  compat := by simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280675.main) := by
  intro h
  let R := PowerSeries ℚ
  let K := FractionRing R
  let F := moTarget R K
  let H := moSource R K
  have : IsDiscreteValuationRing R := inferInstanceAs (IsDiscreteValuationRing (PowerSeries ℚ))
  have hp : Module.Injective R PUnit := by
    constructor
    intro M N _ _ _ _ j hj u
    exact ⟨0, fun x => Subsingleton.elim _ _⟩
  have hi : Inj F := (h R K F).2 ⟨hp, Module.injective_of_isSemisimpleRing K K⟩
  let i : Hom F H :=
    { a := 0
      b := LinearMap.id
      comm := by
        intro x
        change algebraMap R K 0 = 0
        simp }
  let f : Hom F F :=
    { a := LinearMap.id
      b := LinearMap.id
      comm := by intro x; rfl }
  obtain ⟨g, _, hb⟩ := hi F H i (fun x y _ => @Subsingleton.elim PUnit inferInstance x y) (fun _ _ e => e) f
  have hg : g.b (1 : K) = (0 : K) := by
    have hc := g.comm (1 : R)
    change (0 : K) = g.b (algebraMap R K 1) at hc
    rw [map_one] at hc
    exact hc.symm
  have he := hb (1 : K)
  change g.b (1 : K) = (1 : K) at he
  exact (zero_ne_one : (0 : K) ≠ 1) (hg.symm.trans he)
