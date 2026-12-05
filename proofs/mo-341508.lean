import OMAStatements.S_mo_341508
open OMA.S_mo_341508
open CategoryTheory Opposite Convexity
open scoped Simplicial ContinuousMap Convexity

namespace Mo341508

abbrev A := pointedEdges ⦋1⦌
abbrev C := StructuredArrow A i

def identityEdge : Edge ⦋1⦌ := ⟨𝟙 _, fun x => ⟨x, rfl⟩⟩

def vertex {d : SimplexCategory} (j : Fin (d.len + 1)) : ⦋0⦌ ⟶ d :=
  SimplexCategory.Hom.mk ⟨fun _ => j, fun _ _ _ => le_rfl⟩

def zeroCut (d : SimplexCategory) : d ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

noncomputable def cut (X : C) : X.right.unop ⟶ ⦋1⦌ :=
  (X.hom.hom.toFun (some identityEdge)).elim (zeroCut _) Subtype.val

lemma constant_of_not_surj {α : Type*} (f : α → Fin 2)
    (h : ¬ Function.Surjective f) (x y : α) : f x = f y := by
  by_contra hn
  apply h
  intro j
  have hx : (f x).val < 2 := (f x).isLt
  have hy : (f y).val < 2 := (f y).isLt
  have hj : j.val < 2 := j.isLt
  have hv : (f x).val ≠ (f y).val := fun e => hn (Fin.ext e)
  by_cases he : j.val = (f x).val
  · exact ⟨x, Fin.ext he.symm⟩
  · exact ⟨y, Fin.ext (by omega)⟩

lemma cut_map_none {X Y : C} (f : X ⟶ Y) :
    f.right.unop ≫ cut X = cut Y ∨
      (cut Y = zeroCut _ ∧ ∃ j : Fin 2, ∀ k, (f.right.unop ≫ cut X).toOrderHom k = j) := by
  classical
  have hw := congrArg (fun m : A ⟶ i.obj Y.right => m.hom.toFun (some identityEdge)) f.w
  change pullEdge f.right.unop (X.hom.hom.toFun (some identityEdge)) =
    Y.hom.hom.toFun (some identityEdge) at hw
  unfold cut
  rw [← hw]
  cases he : X.hom.hom.toFun (some identityEdge) with
  | none => exact Or.inl rfl
  | some e =>
    by_cases h : Function.Surjective (f.right.unop ≫ e.val).toOrderHom
    · exact Or.inl (by simp only [pullEdge, Option.elim, dif_pos h])
    · right
      exact ⟨by simp only [pullEdge, Option.elim, dif_neg h], _, fun k => constant_of_not_surj _ h k 0⟩

def chainArrow {n : ℕ} (s : ComposableArrows C n) {j k : Fin (n+1)} (h : j ≤ k) :
    s.obj j ⟶ s.obj k := s.map (homOfLE h)

lemma chainArrow_comp {n : ℕ} (s : ComposableArrows C n)
    {j k l : Fin (n+1)} (h : j ≤ k) (h' : k ≤ l) :
    chainArrow s h ≫ chainArrow s h' = chainArrow s (h.trans h') := by
  rw [chainArrow, chainArrow, ← Functor.map_comp]
  rfl

noncomputable def sample {n : ℕ} (s : ComposableArrows C n) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun j => ((chainArrow s (Fin.zero_le j)).right.unop ≫ cut (s.obj 0)).toOrderHom 0,
    by
      intro j k h
      dsimp only
      rw [← chainArrow_comp s (Fin.zero_le j) h]
      exact ((chainArrow s (Fin.zero_le j)).right.unop ≫ cut (s.obj 0)).toOrderHom.monotone
        (Fin.zero_le _)⟩

lemma sampled_restrict {a b : SimplexCategory} (f : a ⟶ b)
    (s : (nerve C).obj (op b)) :
    f ≫ sample s = sample ((nerve C).map f.op s) ∨
      ∃ j : Fin 2, (∀ k, (f ≫ sample s).toOrderHom k = j) ∧
        ∀ k, (sample ((nerve C).map f.op s)).toOrderHom k = 0 := by
  let t := (nerve C).map f.op s
  have he (k : Fin (a.len+1)) :
      chainArrow t (Fin.zero_le k) =
        chainArrow s (f.toOrderHom.monotone (Fin.zero_le k)) := rfl
  rcases cut_map_none (chainArrow s (Fin.zero_le (f.toOrderHom 0))) with h | ⟨h, j, hj⟩
  · left
    apply SimplexCategory.Hom.ext'
    apply DFunLike.ext
    intro k
    change (sample s).toOrderHom (f.toOrderHom k) = (sample t).toOrderHom k
    change ((chainArrow s (Fin.zero_le (f.toOrderHom k))).right.unop ≫ cut (s.obj 0)).toOrderHom 0 =
      ((chainArrow t (Fin.zero_le k)).right.unop ≫ cut (t.obj 0)).toOrderHom 0
    rw [he, ← chainArrow_comp s (Fin.zero_le (f.toOrderHom 0))
      (f.toOrderHom.monotone (Fin.zero_le k))]
    change (((chainArrow s (f.toOrderHom.monotone (Fin.zero_le k))).right.unop ≫
      (chainArrow s (Fin.zero_le (f.toOrderHom 0))).right.unop) ≫ cut (s.obj 0)).toOrderHom 0 = _
    rw [Category.assoc, h]
    rfl
  · right
    refine ⟨j, fun k => ?_, fun k => ?_⟩
    · change ((chainArrow s (Fin.zero_le (f.toOrderHom k))).right.unop ≫ cut (s.obj 0)).toOrderHom 0 = j
      rw [← chainArrow_comp s (Fin.zero_le (f.toOrderHom 0))
        (f.toOrderHom.monotone (Fin.zero_le k))]
      exact hj _
    · change ((chainArrow t (Fin.zero_le k)).right.unop ≫ cut (t.obj 0)).toOrderHom 0 = 0
      rw [show cut (t.obj 0) = zeroCut _ from h]
      rfl

abbrev T := TopCat.of (AddCircle (1 : ℝ))

noncomputable def intervalValue : C(↑(stdSimplex ℝ (Fin 2)), ℝ) :=
  ⟨fun z => (stdSimplexHomeomorphUnitInterval z : ℝ), by fun_prop⟩

noncomputable def circleValue {d : SimplexCategory} (f : d ⟶ ⦋1⦌) :
    C(↑(stdSimplex ℝ (Fin (d.len+1))), T) :=
  ⟨fun z => (intervalValue (stdSimplex.map f.toOrderHom z) : AddCircle (1 : ℝ)), by
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (intervalValue.continuous.comp (stdSimplex.continuous_map _))⟩

lemma circleValue_const {d : SimplexCategory} (f : d ⟶ ⦋1⦌) (j : Fin 2)
    (h : ∀ k, f.toOrderHom k = j) (z : ↑(stdSimplex ℝ (Fin (d.len+1)))) :
    circleValue f z = 0 := by
  have hf : (f.toOrderHom : Fin (d.len+1) → Fin 2) = fun _ => j := funext h
  change (intervalValue (stdSimplex.map (f.toOrderHom : Fin (d.len+1) → Fin 2) z) :
    AddCircle (1 : ℝ)) = 0
  have hc : stdSimplex.map (fun _ : Fin (d.len+1) => j) z = stdSimplex.vertex j := by
    rw [show (fun _ : Fin (d.len+1) => j) = (fun _ : Fin 1 => j) ∘ (fun _ => 0) from rfl,
      ← stdSimplex.map_comp_apply]
    rw [Subsingleton.elim (stdSimplex.map (fun _ : Fin (d.len+1) => (0 : Fin 1)) z)
      (stdSimplex.vertex 0)]
    simp
  rw [hf, hc]
  fin_cases j
  · simp [intervalValue]
  · change ((↑(stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (1 : Fin 2))) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [stdSimplexHomeomorphUnitInterval_one]
    exact AddCircle.coe_period (1 : ℝ)

noncomputable def circleSSet : nerve C ⟶ TopCat.toSSet.obj T where
  app d := ↾fun s => (T.toSSetObjEquiv d).symm (circleValue (sample s))
  naturality {a b} f := by
    apply ConcreteCategory.ext_apply
    intro s
    change (T.toSSetObjEquiv b).symm (circleValue (sample ((nerve C).map f s))) =
      (TopCat.toSSet.obj T).map f ((T.toSSetObjEquiv a).symm (circleValue (sample s)))
    refine Eq.trans ?_ (TopCat.toSSetObjEquiv_symm_naturality (X := T) f.unop (circleValue (sample s))).symm
    change (T.toSSetObjEquiv b).symm _ = (T.toSSetObjEquiv b).symm _
    congr 1
    apply ContinuousMap.ext
    intro z
    change circleValue (sample ((nerve C).map f s)) z =
      circleValue (sample s) (stdSimplex.map f.unop.toOrderHom z)
    have hm : circleValue (sample s) (stdSimplex.map f.unop.toOrderHom z) =
        circleValue (f.unop ≫ sample s) z := by
      change (intervalValue (stdSimplex.map (sample s).toOrderHom
        (stdSimplex.map f.unop.toOrderHom z)) : AddCircle (1 : ℝ)) = _
      rw [stdSimplex.map_comp_apply]
      rfl
    rw [hm]
    rcases sampled_restrict f.unop s with h | ⟨j, hj, hk⟩
    · exact congrArg (fun g : ⦋b.unop.len⦌ ⟶ ⦋1⦌ => circleValue g z) h.symm
    · exact (circleValue_const _ _ hk z).trans (circleValue_const _ _ hj z).symm

noncomputable abbrev N := nerve C
noncomputable abbrev R := SSet.toTop.obj N

noncomputable def circleMap : R ⟶ T :=
  (sSetTopAdj.homEquiv N T).symm circleSSet

noncomputable def realized {d : SimplexCategory} (s : N.obj (op d)) :
    C(↑(stdSimplex ℝ (Fin (d.len+1))), R) :=
  R.toSSetObjEquiv _ ((sSetTopAdj.unit.app N).app _ s)

set_option maxHeartbeats 1500000 in
lemma realized_natural {a b : SimplexCategory} (f : a ⟶ b)
    (s : N.obj (op b)) (z : ↑(stdSimplex ℝ (Fin (a.len+1)))) :
    realized (N.map f.op s) z = realized s (stdSimplex.map f.toOrderHom z) := by
  unfold realized
  let u : N ⟶ TopCat.toSSet.obj R := sSetTopAdj.unit.app N
  have hh := congrArg (fun m : N.obj (op b) ⟶ (TopCat.toSSet.obj R).obj (op a) => m s)
    (u.naturality f.op)
  have he : u.app (op a) (N.map f.op s) =
      (TopCat.toSSet.obj R).map f.op (u.app (op b) s) := hh
  exact (congrArg (fun y => R.toSSetObjEquiv (op a) y z) he).trans (by rfl)

set_option maxHeartbeats 1500000 in
lemma circleMap_realized {d : SimplexCategory} (s : N.obj (op d))
    (z : ↑(stdSimplex ℝ (Fin (d.len+1)))) :
    circleMap (realized s z) = circleValue (sample s) z := by
  have hh : sSetTopAdj.unit.app N ≫ TopCat.toSSet.map circleMap = circleSSet := by
    exact (sSetTopAdj.homEquiv_unit N T circleMap).symm.trans (Equiv.apply_symm_apply _ _)
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app hh (op d)) s
  have he' := congrArg (fun y => T.toSSetObjEquiv (op d) y z) he
  exact he'.trans (congrArg (fun g : C(↑(stdSimplex ℝ (Fin (d.len+1))), T) => g z)
    ((T.toSSetObjEquiv (op d)).apply_symm_apply _))

noncomputable def X : C := StructuredArrow.mk (𝟙 A : A ⟶ i.obj (op ⦋1⦌))

noncomputable def Y : C := StructuredArrow.mk (Y := op ⦋0⦌) (⟨⟨fun _ => none, rfl⟩⟩ : A ⟶ i.obj (op ⦋0⦌))

noncomputable def arrow (j : Fin 2) : X ⟶ Y :=
  StructuredArrow.homMk (vertex j).op (by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    change pullEdge (vertex j) x = none
    cases x with
    | none => rfl
    | some e =>
      have h : ¬ Function.Surjective ((vertex j) ≫ e.val).toOrderHom := by
        intro hs
        obtain ⟨a, ha⟩ := hs 0
        obtain ⟨b, hb⟩ := hs 1
        obtain rfl : a = b := @Subsingleton.elim (Fin 1) inferInstance _ _
        exact Fin.zero_ne_one (ha.symm.trans hb)
      simp only [pullEdge, Option.elim, dif_neg h])

lemma sample_arrow (j : Fin 2) (k : Fin 2) :
    (sample (ComposableArrows.mk₁ (arrow j))).toOrderHom k =
      if k = 0 then 0 else j := by
  fin_cases k <;> rfl

noncomputable def point (x : C) : R :=
  realized (ComposableArrows.mk₀ x) (stdSimplex.vertex 0)

noncomputable def path (j : Fin 2) : Path (point X) (point Y) where
  toFun t := realized (ComposableArrows.mk₁ (arrow j)) (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := by fun_prop
  source' := by
    change realized (ComposableArrows.mk₁ (arrow j))
      (stdSimplexHomeomorphUnitInterval.symm 0) = point X
    rw [show stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex 0 from
      stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr stdSimplexHomeomorphUnitInterval_zero.symm]
    rw [← show stdSimplex.map (vertex (0 : Fin 2)).toOrderHom (stdSimplex.vertex 0) =
      stdSimplex.vertex 0 by rw [stdSimplex.map_vertex]; rfl]
    exact (realized_natural (vertex (0 : Fin 2)) (ComposableArrows.mk₁ (arrow j)) (stdSimplex.vertex 0)).symm
  target' := by
    change realized (ComposableArrows.mk₁ (arrow j))
      (stdSimplexHomeomorphUnitInterval.symm 1) = point Y
    rw [show stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex 1 from
      stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr stdSimplexHomeomorphUnitInterval_one.symm]
    rw [← show stdSimplex.map (vertex (1 : Fin 2)).toOrderHom (stdSimplex.vertex 0) =
      stdSimplex.vertex 1 by rw [stdSimplex.map_vertex]; rfl]
    exact (realized_natural (vertex (1 : Fin 2)) (ComposableArrows.mk₁ (arrow j)) (stdSimplex.vertex 0)).symm

lemma circleMap_path_zero (t : unitInterval) : circleMap (path 0 t) = 0 := by
  change circleMap (realized (ComposableArrows.mk₁ (arrow 0))
    (stdSimplexHomeomorphUnitInterval.symm t)) = 0
  refine (circleMap_realized (ComposableArrows.mk₁ (arrow 0)) _).trans ?_
  apply circleValue_const _ 0
  intro k
  rw [sample_arrow]
  split <;> rfl

lemma circleMap_path_one (t : unitInterval) :
    circleMap (path 1 t) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
  change circleMap (realized (ComposableArrows.mk₁ (arrow 1))
    (stdSimplexHomeomorphUnitInterval.symm t)) = _
  refine (circleMap_realized (ComposableArrows.mk₁ (arrow 1)) _).trans ?_
  have hi : sample (ComposableArrows.mk₁ (arrow 1)) = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext'
    apply DFunLike.ext
    intro k
    fin_cases k <;> rfl
  rw [hi]
  change ((intervalValue (stdSimplex.map (id : Fin 2 → Fin 2)
    (stdSimplexHomeomorphUnitInterval.symm t))) : AddCircle (1 : ℝ)) = _
  rw [stdSimplex.map_id_apply]
  change ((↑(stdSimplexHomeomorphUnitInterval (stdSimplexHomeomorphUnitInterval.symm t)) : ℝ) :
    AddCircle (1 : ℝ)) = _
  rw [Homeomorph.apply_symm_apply]

end Mo341508

open Mo341508 (A R path circleMap circleMap_path_zero circleMap_path_one)

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341508.main) := by
  intro h
  letI : SimplyConnectedSpace R := (h A).1
  have cov : IsCoveringMap (fun x : ℝ => (x : AddCircle (1 : ℝ))) :=
    (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  obtain ⟨H⟩ := (SimplyConnectedSpace.paths_homotopic (path 0) (path 1)).map circleMap.hom
  let z : C(↑unitInterval, ℝ) := ContinuousMap.const _ 0
  let o : C(↑unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hz : (fun x : ℝ => (x : AddCircle (1 : ℝ))) ∘ z =
      ((path 0).map circleMap.hom.continuous).toContinuousMap := by
    funext t
    exact (AddCircle.coe_zero (1 : ℝ)).trans (circleMap_path_zero t).symm
  have ho : (fun x : ℝ => (x : AddCircle (1 : ℝ))) ∘ o =
      ((path 1).map circleMap.hom.continuous).toContinuousMap :=
    funext fun t => (circleMap_path_one t).symm
  let L := cov.liftHomotopyRel H
    (f₀' := z) (f₁' := o) ⟨0, Or.inl rfl, rfl⟩ hz ho
  have e := (L.eq_fst 0 (Or.inr rfl : (1 : unitInterval) ∈ ({0, 1} : Set unitInterval))).symm.trans
    (L.eq_snd 0 (Or.inr rfl : (1 : unitInterval) ∈ ({0, 1} : Set unitInterval)))
  exact zero_ne_one (show (0 : ℝ) = 1 from e)
