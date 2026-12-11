import OMAStatements.S_mo_322890
import Mathlib.Tactic
import Mathlib.Data.Fintype.Card

open OMA.S_mo_322890

namespace OMA.Mo322890Aux

private theorem hit_spec {m d : Nat} (f : Fin (m + 1) → Fin (d + 1))
    (j : Fin (d + 1)) (k : Nat) (hk : k ≤ m + 1) :
    finHitFrom m d f j k = true ↔ ∃ i : Fin (m + 1), i.val < k ∧ f i = j := by
  induction k with
  | zero => simp [finHitFrom]
  | succ k ih =>
    have h : k < m + 1 := by omega
    by_cases he : f ⟨k, h⟩ = j
    · have hv : (f ⟨k, h⟩).val = j.val := congrArg Fin.val he
      simp only [finHitFrom, dif_pos h, hv, beq_self_eq_true, if_true]
      exact ⟨fun _ => ⟨⟨k, h⟩, Nat.lt_succ_self k, he⟩, fun _ => trivial⟩
    · have hv : (f ⟨k, h⟩).val ≠ j.val := fun e => he (Fin.ext e)
      rw [finHitFrom, dif_pos h, if_neg (by simpa using hv), ih (by omega)]
      constructor
      · rintro ⟨i, hi, e⟩
        exact ⟨i, by omega, e⟩
      · rintro ⟨i, hi, e⟩
        have hn : i.val ≠ k := fun eq => he ((congrArg f (Fin.ext eq)).symm.trans e)
        exact ⟨i, by omega, e⟩

private theorem all_spec {m d : Nat} (f : Fin (m + 1) → Fin (d + 1))
    (k : Nat) (hk : k ≤ d + 1) :
    allHitBelow m d f k = true ↔
      ∀ j : Fin (d + 1), j.val < k → ∃ i : Fin (m + 1), f i = j := by
  induction k with
  | zero => simp [allHitBelow]
  | succ k ih =>
    have h : k < d + 1 := by omega
    rw [allHitBelow, dif_pos h, Bool.and_eq_true, hit_spec _ _ _ (Nat.le_refl _), ih (by omega)]
    constructor
    · rintro ⟨⟨i, _, ei⟩, hprev⟩ j hj
      by_cases e : j.val = k
      · exact ⟨i, ei.trans (Fin.ext e.symm)⟩
      · exact hprev j (by omega)
    · intro hall
      obtain ⟨i, hi⟩ := hall ⟨k, h⟩ (Nat.lt_succ_self k)
      exact ⟨⟨i, i.isLt, hi⟩, fun j hj => hall j (by omega)⟩

private theorem surj_false (d n : Nat) (α : MonoMap n d) :
    isSurjBool α = false ↔ ∃ j : Fin (d + 1), ∀ i : Fin (n + 1), α.toFun i ≠ j := by
  classical
  have h : isSurjBool α = true ↔ ∀ j : Fin (d + 1), ∃ i, α.toFun i = j := by
    exact (all_spec α.toFun (d + 1) (Nat.le_refl _)).trans
      ⟨fun h j => h j j.isLt, fun h j _ => h j⟩
  rw [← Bool.not_eq_true, h]
  push Not
  rfl

private def stdModel (d : Nat) : SubdivModel d where
  space := standardSimplex d
  boundaryIncl := boundaryInclMap d
  approx := ssetId _
  approx_boundary := fun _ _ => rfl
  isInterior := fun _ => isSurjBool
  isInterior_boundary := fun n x => (surj_false d n x.val).mpr x.property
  toBoundary := fun n x h => ⟨x, (surj_false d n x).mp h⟩
  boundaryIncl_toBoundary := fun _ _ _ => rfl
  toBoundary_boundaryIncl := fun _ _ => rfl

private def compHom {K L Z : SSet} (g : SSetHom L Z) (f : SSetHom K L) :
    SSetHom K Z where
  app := fun n x => g.app n (f.app n x)
  naturality := fun α x => by rw [f.naturality, g.naturality]

section Pushout

variable {d : Nat} {B : SSet} (φ : SSetHom (boundarySimplex d) B) (M : SubdivModel d)

private abbrev PObj (_ : SSetHom (boundarySimplex d) B) (M : SubdivModel d) (n : Nat) :=
  B.obj n ⊕ {x : M.space.obj n // M.isInterior n x = true}

private def put (n : Nat) (x : M.space.obj n) : PObj φ M n :=
  if h : M.isInterior n x = false then
    Sum.inl (φ.app n (M.toBoundary n x h))
  else
    Sum.inr ⟨x, Bool.eq_true_of_not_eq_false h⟩

private theorem put_boundary (n : Nat) (x : (boundarySimplex d).obj n) :
    put φ M n (M.boundaryIncl.app n x) = Sum.inl (φ.app n x) := by
  simp [put, M.isInterior_boundary, M.toBoundary_boundaryIncl]

private def pmap {m n : Nat} (α : MonoMap m n) : PObj φ M n → PObj φ M m
  | .inl y => .inl (B.map α y)
  | .inr x => put φ M m (M.space.map α x.val)

private theorem pmap_put {m n : Nat} (α : MonoMap m n) (x : M.space.obj n) :
    pmap φ M α (put φ M n x) = put φ M m (M.space.map α x) := by
  by_cases h : M.isInterior n x = false
  · have hx := M.boundaryIncl_toBoundary n x h
    conv_rhs => rw [← hx, ← M.boundaryIncl.naturality, put_boundary]
    simp only [put, dif_pos h, pmap, φ.naturality]
  · simp [put, h, pmap]

private def pushout : SSet where
  obj := PObj φ M
  map := pmap φ M
  map_id := by
    intro n x
    cases x with
    | inl y => simp [pmap, B.map_id]
    | inr x => simp [pmap, M.space.map_id, put, x.property]
  map_comp := by
    intro k m n β α x
    cases x with
    | inl y => simp [pmap, B.map_comp]
    | inr x =>
      change put φ M k (M.space.map (monoComp β α) x.val) =
        pmap φ M α (put φ M m (M.space.map β x.val))
      rw [pmap_put, M.space.map_comp]

private def pushInl : SSetHom B (pushout φ M) where
  app := fun _ => Sum.inl
  naturality := fun _ _ => rfl

private def pushInr : SSetHom M.space (pushout φ M) where
  app := put φ M
  naturality := fun α x => (pmap_put φ M α x).symm

private theorem pushout_spec :
    IsLocalSubdivPushout B φ M (pushout φ M) (pushInl φ M) (pushInr φ M) := by
  refine ⟨put_boundary φ M, ?_⟩
  intro Z u v huv
  let desc : ∀ n, PObj φ M n → Z.obj n := fun n x =>
    match x with
    | .inl y => u.app n y
    | .inr y => v.app n y.val
  have desc_put (n : Nat) (x : M.space.obj n) : desc n (put φ M n x) = v.app n x := by
    by_cases h : M.isInterior n x = false
    · simp only [put, dif_pos h, desc]
      rw [← huv, M.boundaryIncl_toBoundary]
    · simp [put, h, desc]
  refine ⟨⟨desc, ?_⟩, fun _ _ => rfl, desc_put, ?_⟩
  · intro m n α x
    cases x with
    | inl y => exact u.naturality α y
    | inr y => exact (desc_put m (M.space.map α y.val)).trans (v.naturality α y.val)
  · intro w hw₁ hw₂ n x
    cases x with
    | inl y => exact hw₁ n y
    | inr y =>
      have h := hw₂ n y.val
      change w.app n (put φ M n y.val) = v.app n y.val at h
      simpa [put, y.property, desc] using h

private theorem exists_step (φ : SSetHom (boundarySimplex d) B) (M : SubdivModel d) :
    ∃ K L, Nonempty (LocalSubdivStep K L) := by
  let D := stdModel d
  let v : SSetHom M.space (pushout φ D) := compHom (pushInr φ D) M.approx
  have hv n (x : (boundarySimplex d).obj n) :
      v.app n (M.boundaryIncl.app n x) = (pushInl φ D).app n (φ.app n x) := by
    change put φ D n (M.approx.app n (M.boundaryIncl.app n x)) = _
    rw [M.approx_boundary]
    exact put_boundary φ D n x
  obtain ⟨w, hw, _, _⟩ := (pushout_spec φ M).2 _ (pushInl φ D) v hv
  exact ⟨_, _, ⟨⟨d, B, φ, M, D, rfl, pushInl φ M, pushInr φ M, pushout_spec φ M,
    pushInl φ D, pushInr φ D, pushout_spec φ D, w, hw⟩⟩⟩

end Pushout

private def finerHom {K L : SSet} : IsFiner K L → SSetHom K L
  | .refl K => ssetId K
  | .iso e => e.toHom
  | .step s => s.approx
  | .trans f g => compHom (finerHom g) (finerHom f)

private def stdMap {C : OrderedSimpComplex} {d : Nat} (p : C.V → Fin (d + 1))
    (hp : ∀ u v, C.le u v → (p u).val ≤ (p v).val) : CombSubdivMap C (stdComplex d) :=
  ⟨p, hp, fun _ _ => trivial⟩

private def boundaryNerve {C : OrderedSimpComplex} {d : Nat} (b : Fin (d + 1) → C.V)
    (hb : ∀ i j, i.val ≤ j.val → C.le (b i) (b j))
    (hf : ∀ {n : Nat} (f : Fin (n + 1) → Fin (d + 1)),
      (∃ j, ∀ i, f i ≠ j) → C.IsFace (fun i => b (f i))) :
    SSetHom (boundarySimplex d) (nerve C) where
  app := fun _ x => ⟨fun i => b (x.val.toFun i),
    ⟨fun i j h => hb _ _ (x.val.monotone i j h), hf _ x.property⟩⟩
  naturality := fun _ _ => rfl

private theorem mono_ext {n d : Nat} {a b : MonoMap n d} (h : a.toFun = b.toFun) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

private noncomputable def nerveModel {C : OrderedSimpComplex} {d : Nat}
    (b : Fin (d + 1) → C.V) (p : CombSubdivMap C (stdComplex d))
    (hb : ∀ i j, i.val ≤ j.val → C.le (b i) (b j))
    (hpb : ∀ j, p.onVert (b j) = j)
    (hf : ∀ {n : Nat} (f : Fin (n + 1) → Fin (d + 1)),
      (∃ j, ∀ i, f i ≠ j) ↔ C.IsFace (fun i => b (f i))) : SubdivModel d := by
  classical
  let inc := boundaryNerve b hb (fun _ f => (hf _).mp f)
  let proj : SSetHom (nerve C) (standardSimplex d) :=
    ⟨fun _ x => ⟨fun i => p.onVert (x.val i), fun i j h => p.mono _ _ (x.property.1 i j h)⟩,
      fun _ _ => rfl⟩
  let interior (n : Nat) (x : (nerve C).obj n) :=
    if ∀ i, b (p.onVert (x.val i)) = x.val i then false else true
  let back (n : Nat) (x : (nerve C).obj n) (h : interior n x = false) :
      (boundarySimplex d).obj n := by
    refine ⟨proj.app n x, (hf _).mpr ?_⟩
    have he : ∀ i, b (p.onVert (x.val i)) = x.val i := by
      by_contra hn
      simp [interior, hn] at h
    change C.IsFace (fun i => b (p.onVert (x.val i)))
    rw [show (fun i => b (p.onVert (x.val i))) = x.val from funext he]
    exact x.property.2
  have proj_inc (n : Nat) (x : (boundarySimplex d).obj n) :
      proj.app n (inc.app n x) = (boundaryInclMap d).app n x := by
    apply mono_ext
    exact funext (fun i => hpb (x.val.toFun i))
  refine ⟨nerve C, inc, proj, proj_inc, interior, ?_, back, ?_, ?_⟩
  · intro n x
    simp [interior, inc, boundaryNerve, hpb]
  · intro n x h
    apply Subtype.ext
    have he : ∀ i, b (p.onVert (x.val i)) = x.val i := by
      by_contra hn
      simp [interior, hn] at h
    exact funext he
  · intro n x
    exact Subtype.ext (proj_inc n x)

private theorem face_of_missing {C : OrderedSimpComplex} {d : Nat}
    (b : Fin (d + 1) → C.V) (hb : Function.Injective b)
    (hm : ∀ {n : Nat} (g : Fin (n + 1) → C.V),
      C.IsFace g ↔ ∃ j, ∀ i, g i ≠ b j)
    {n : Nat} (f : Fin (n + 1) → Fin (d + 1)) :
    (∃ j, ∀ i, f i ≠ j) ↔ C.IsFace (fun i => b (f i)) := by
  rw [hm]
  exact ⟨fun ⟨j, h⟩ => ⟨j, fun i e => h i (hb e)⟩,
    fun ⟨j, h⟩ => ⟨j, fun i e => h i (congrArg b e)⟩⟩

private def edgeB (i : Fin 2) : EdgeVert := if i = 0 then .v0 else .v1

private def starB (i : Fin 3) : Star2Vert :=
  if i = 0 then .v0 else if i = 1 then .v1 else .v2

private def edgeP : EdgeVert → Fin 2
  | .v0 => 0
  | .v1 | .vm => 1

private def starP : Star2Vert → Fin 3
  | .v0 => 0
  | .v1 => 1
  | .v2 | .vc => 2

private theorem edgeBP (i : Fin 2) : edgeP (edgeB i) = i := by
  fin_cases i <;> rfl

private theorem starBP (i : Fin 3) : starP (starB i) = i := by
  fin_cases i <;> rfl

private theorem edgeMissing {n : Nat} (g : Fin (n + 1) → EdgeVert) :
    edgeSubdivComplex.IsFace g ↔ ∃ j, ∀ i, g i ≠ edgeB j := by
  change ((∀ i, g i = .v0 ∨ g i = .vm) ∨ (∀ i, g i = .v1 ∨ g i = .vm)) ↔ _
  constructor
  · rintro (h | h)
    · exact ⟨1, fun i e => by rcases h i with hi | hi <;> rw [hi] at e <;> cases e⟩
    · exact ⟨0, fun i e => by rcases h i with hi | hi <;> rw [hi] at e <;> cases e⟩
  · rintro ⟨j, h⟩
    fin_cases j
    · right
      intro i
      have hi : g i ≠ .v0 := h i
      cases e : g i <;> simp_all
    · left
      intro i
      have hi : g i ≠ .v1 := h i
      cases e : g i <;> simp_all

private theorem starMissing {n : Nat} (g : Fin (n + 1) → Star2Vert) :
    star2SubdivComplex.IsFace g ↔ ∃ j, ∀ i, g i ≠ starB j := by
  change ((∀ i, g i ≠ .v2) ∨ (∀ i, g i ≠ .v1) ∨ (∀ i, g i ≠ .v0)) ↔ _
  constructor
  · rintro (h | h | h)
    · exact ⟨2, h⟩
    · exact ⟨1, h⟩
    · exact ⟨0, h⟩
  · rintro ⟨j, h⟩
    fin_cases j
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

private def edgeComb : CombSubdivMap edgeSubdivComplex (stdComplex 1) :=
  stdMap edgeP (by
    intro u v h
    cases u <;> cases v <;> first | decide | exact False.elim (by contradiction))

private def starComb : CombSubdivMap star2SubdivComplex (stdComplex 2) :=
  stdMap starP (by
    intro u v h
    cases u <;> cases v <;> first | decide | exact False.elim (by contradiction))

private noncomputable def edgeModel : SubdivModel 1 :=
  @nerveModel edgeSubdivComplex 1 edgeB edgeComb
    (by
      intro i j h
      change edgeVertRank (edgeB i) ≤ edgeVertRank (edgeB j)
      fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (by contradiction))
    edgeBP
    (face_of_missing (C := edgeSubdivComplex) (d := 1) edgeB (fun {_ _} e => by
      simpa only [edgeBP] using congrArg edgeP e) edgeMissing)

private noncomputable def starModel : SubdivModel 2 :=
  @nerveModel star2SubdivComplex 2 starB starComb
    (by
      intro i j h
      change star2VertRank (starB i) ≤ star2VertRank (starB j)
      fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (by contradiction))
    starBP
    (face_of_missing (C := star2SubdivComplex) (d := 2) starB (fun {_ _} e => by
      simpa only [starBP] using congrArg starP e) starMissing)

private theorem cone_contractible (C : OrderedSimpComplex) (a : C.V)
    (htop : ∀ v, C.le v a)
    (hv : C.IsFace (fun _ : Fin 1 => a))
    (hface : ∀ {n : Nat} (f g : Fin (n + 1) → C.V),
      C.IsFace f → (∀ i, g i = f i ∨ g i = a) → C.IsFace g) :
    IsSimpliciallyContractible (nerve C) := by
  let v : (nerve C).obj 0 := ⟨fun _ => a, ⟨fun _ _ _ => C.le_refl a, hv⟩⟩
  let verts (n : Nat) (x : (nerve C).obj n) (t : MonoMap n 1) (i : Fin (n + 1)) :=
    if (t.toFun i).val = 0 then x.val i else a
  let H : SSetHom (ssetProd (nerve C) (standardSimplex 1)) (nerve C) := {
    app := fun n (x, t) => ⟨verts n x t, ⟨by
      intro i j hij
      by_cases hj : (t.toFun j).val = 0
      · have hi : (t.toFun i).val = 0 := by
          have ht := t.monotone i j hij
          omega
        simpa only [verts, if_pos hi, if_pos hj] using x.property.1 i j hij
      · rw [show verts n x t j = a from if_neg hj]
        exact htop _, hface _ _ x.property.2 (fun i => by
          unfold verts
          split
          · exact Or.inl rfl
          · exact Or.inr rfl)⟩⟩
    naturality := fun _ _ => rfl }
  refine ⟨v, ⟨⟨H, ?_, ?_⟩⟩⟩
  · intro n x
    rfl
  · intro n x
    rfl

private theorem preserve_missing {V : Type} {n : Nat} {f g : Fin (n + 1) → V} {a b : V}
    (hne : a ≠ b) (hf : ∀ i, f i ≠ b) (hfg : ∀ i, g i = f i ∨ g i = a) :
    ∀ i, g i ≠ b := by
  intro i
  rcases hfg i with hi | hi
  · simpa only [hi] using hf i
  · simpa only [hi] using hne

private theorem edgeContract : IsSimpliciallyContractible (nerve edgeSubdivComplex) := by
  apply cone_contractible edgeSubdivComplex EdgeVert.vm
  · intro v
    change edgeVertRank v ≤ edgeVertRank EdgeVert.vm
    cases v <;> decide
  · exact (edgeMissing _).mpr ⟨0, fun _ => by decide⟩
  · intro n f g hf hg
    obtain ⟨j, hj⟩ := (edgeMissing f).mp hf
    exact (edgeMissing g).mpr ⟨j, preserve_missing (by fin_cases j <;> decide) hj hg⟩

private theorem starContract : IsSimpliciallyContractible (nerve star2SubdivComplex) := by
  apply cone_contractible star2SubdivComplex Star2Vert.vc
  · intro v
    change star2VertRank v ≤ star2VertRank Star2Vert.vc
    cases v <;> decide
  · exact (starMissing _).mpr ⟨0, fun _ => by decide⟩
  · intro n f g hf hg
    obtain ⟨j, hj⟩ := (starMissing f).mp hf
    exact (starMissing g).mpr ⟨j, preserve_missing (by fin_cases j <;> decide) hj hg⟩

private theorem triContract : IsSimpliciallyContractible (nerve edgeInTriComplex) := by
  apply cone_contractible edgeInTriComplex EdgeInTriVert.v2
  · intro v
    change edgeInTriRank v ≤ edgeInTriRank EdgeInTriVert.v2
    cases v <;> decide
  · exact Or.inl (fun _ => by decide +revert)
  · intro n f g hf hg
    change (∀ i, f i ≠ EdgeInTriVert.v1) ∨ (∀ i, f i ≠ EdgeInTriVert.v0) at hf
    rcases hf with h | h
    · exact Or.inl (preserve_missing (by decide) h hg)
    · exact Or.inr (preserve_missing (by decide) h hg)

private def point {n : Nat} (i : Fin (n + 1)) : MonoMap 0 n :=
  ⟨fun _ => i, fun _ _ _ => Nat.le_refl _⟩

private theorem vertex_at {C : OrderedSimpComplex} {d : Nat}
    (f : SSetHom (standardSimplex d) (nerve C)) (i : Fin (d + 1)) :
    (f.app d (monoId d)).val i = (f.app 0 (point i)).val 0 := by
  exact (congrArg (fun y : (nerve C).obj 0 => y.val 0) (f.naturality (point i) (monoId d))).symm

private def edgeEnd (i : Fin 2) : (boundarySimplex 1).obj 0 :=
  ⟨point i, ⟨if i = 0 then 1 else 0, fun _ => by fin_cases i <;> decide +revert⟩⟩

private theorem edgeObstruction :
    ¬ ∃ s : SSetHom (standardSimplex 1) edgeModel.space,
      ∀ n x, s.app n ((boundaryInclMap 1).app n x) = edgeModel.boundaryIncl.app n x := by
  rintro ⟨s, hs⟩
  have he (i : Fin 2) : (s.app 1 (monoId 1)).val i = edgeB i := by
    refine (vertex_at (C := edgeSubdivComplex) s i).trans ?_
    exact congrArg (fun y : (nerve edgeSubdivComplex).obj 0 => y.val 0) (hs 0 (edgeEnd i))
  obtain ⟨j, hj⟩ := (edgeMissing (s.app 1 (monoId 1)).val).mp (s.app 1 (monoId 1)).property.2
  exact hj j (he j)

private def triP : EdgeInTriVert → Fin 3
  | .v0 => 0
  | .v1 | .vm => 1
  | .v2 => 2

private def triComb : CombSubdivMap edgeInTriComplex (stdComplex 2) :=
  stdMap triP (by
    intro u v h
    cases u <;> cases v <;> first | decide | exact False.elim (by contradiction))

private def edgeToTri : EdgeVert → EdgeInTriVert
  | .v0 => .v0
  | .v1 => .v1
  | .vm => .vm

private def triInclusion : CombSubdivMap edgeSubdivComplex edgeInTriComplex where
  onVert := edgeToTri
  mono := by
    intro u v h
    cases u <;> cases v <;> exact h
  preserves_face := by
    intro n f h
    change (∀ i, f i = EdgeVert.v0 ∨ f i = EdgeVert.vm) ∨
      (∀ i, f i = EdgeVert.v1 ∨ f i = EdgeVert.vm) at h
    change (∀ i, edgeToTri (f i) ≠ EdgeInTriVert.v1) ∨
      (∀ i, edgeToTri (f i) ≠ EdgeInTriVert.v0)
    rcases h with h | h
    · left
      intro i
      rcases h i with hi | hi <;> simp [hi, edgeToTri]
    · right
      intro i
      rcases h i with hi | hi <;> simp [hi, edgeToTri]

private theorem triObstruction (f : SSetHom (standardSimplex 2) (nerve edgeInTriComplex))
    (h₀ : (f.app 0 (point 0)).val 0 = EdgeInTriVert.v0)
    (h₁ : (f.app 0 (point 1)).val 0 = EdgeInTriVert.v1) : False := by
  have hf := (f.app 2 (monoId 2)).property.2
  change (∀ i, (f.app 2 (monoId 2)).val i ≠ EdgeInTriVert.v1) ∨
    (∀ i, (f.app 2 (monoId 2)).val i ≠ EdgeInTriVert.v0) at hf
  rcases hf with h | h
  · exact h 1 ((vertex_at f 1).trans h₁)
  · exact h 0 ((vertex_at f 0).trans h₀)

private def baryP : Bary2Vert → Fin 3
  | .s0 => 0
  | .s1 | .s01 => 1
  | .s2 | .s02 | .s12 | .s012 => 2

private def baryComb : CombSubdivMap barycentricSd2Complex (stdComplex 2) :=
  stdMap baryP (by
    intro u v h
    cases u <;> cases v <;> first | decide | exact False.elim (by contradiction))

private def starToFin : Star2Vert → Fin 4
  | .v0 => 0
  | .v1 => 1
  | .v2 => 2
  | .vc => 3

private def finToStar (i : Fin 4) : Star2Vert :=
  if i = 0 then .v0 else if i = 1 then .v1 else if i = 2 then .v2 else .vc

private def baryToFin : Bary2Vert → Fin 7
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2
  | .s01 => 3
  | .s02 => 4
  | .s12 => 5
  | .s012 => 6

private theorem starNotBary :
    ¬ ∃ (f : Star2Vert → Bary2Vert) (g : Bary2Vert → Star2Vert), ∀ b, f (g b) = b := by
  rintro ⟨f, g, hg⟩
  have hs : Function.Surjective (fun i => baryToFin (f (finToStar i))) := by
    have hstar (v : Star2Vert) : finToStar (starToFin v) = v := by
      cases v <;> rfl
    have hbary : Function.Surjective baryToFin := by
      intro i
      fin_cases i
      exacts [⟨.s0, rfl⟩, ⟨.s1, rfl⟩, ⟨.s2, rfl⟩, ⟨.s01, rfl⟩,
        ⟨.s02, rfl⟩, ⟨.s12, rfl⟩, ⟨.s012, rfl⟩]
    intro i
    obtain ⟨b, rfl⟩ := hbary i
    exact ⟨starToFin (g b), by simp only [hstar, hg]⟩
  have h := Fintype.card_le_of_surjective _ hs
  simp at h

private noncomputable def starEdge (i j k : Fin 3) (hij : i.val ≤ j.val) (hik : i ≠ k) (hjk : j ≠ k) :
    (nerve star2SubdivComplex).obj 1 :=
  starModel.boundaryIncl.app 1 ⟨⟨fun a => if a = 0 then i else j, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact hij | simp_all⟩,
    ⟨k, fun a => by
      change (if a = 0 then i else j) ≠ k
      split <;> assumption⟩⟩

end OMA.Mo322890Aux

open OMA.Mo322890Aux

theorem OMA.solution : type_of% @OMA.S_mo_322890.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro d B φ M
    exact exists_step φ M
  · exact fun L => ⟨IsFiner.refl L⟩
  · rintro K M L ⟨f⟩ ⟨g⟩
    exact ⟨IsFiner.trans f g⟩
  · exact fun _ _ f => ⟨finerHom f⟩
  · exact ⟨edgeModel, rfl, edgeContract, edgeObstruction⟩
  · refine ⟨starModel, rfl, starContract, starNotBary,
      starEdge 0 1 2 (by decide) (by decide) (by decide),
      starEdge 0 2 1 (by decide) (by decide) (by decide),
      starEdge 1 2 0 (by decide) (by decide) (by decide),
      ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals intro h; cases h
  · exact triContract
  · exact ⟨triComb, triInclusion, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨f, h₀, h₁, _⟩
    exact triObstruction f h₀ h₁
  · exact ⟨edgeComb, rfl, rfl, fun _ => rfl⟩
  · exact ⟨starComb, rfl, rfl, rfl, fun _ => rfl⟩
  · exact ⟨baryComb, rfl, rfl, rfl, fun _ => rfl⟩
  · exact surj_false
