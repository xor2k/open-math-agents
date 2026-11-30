import OMAStatements.S_mo_326644

namespace OMA.P_mo_326644
universe u

open CategoryTheory CategoryTheory.Limits OMA.S_mo_326644

/-- The counterexample poset: `a` is the base point; `m n i` with `i = 0, 1, 2, 3` is
`b_n, c_n, d_n, t_n`. -/
inductive P : Type u
  | a : P
  | m (n : ℕ) (i : Fin 4) : P

/-- The zeroth block contains the unfilled circle. The base point lies below
every element of every positive block, and each positive block has a top. -/
def P.le : P → P → Prop
  | .a, .a => True
  | .a, .m n i => i.val ≠ 0 ∨ 1 ≤ n
  | .m _ _, .a => False
  | .m n i, .m k j => n = k ∧ (i.val = j.val ∨ (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨
      (1 ≤ n ∧ i.val ≠ 3 ∧ j.val = 3))

instance : PartialOrder P where
  le := P.le
  le_refl x := by cases x <;> simp [P.le]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp only [P.le] <;>
      first | (intros; trivial) | (intros; omega)
  le_antisymm x y := by
    cases x with
    | a =>
      cases y with
      | a => intros; rfl
      | m k j => simp only [P.le]; intro _ h; exact h.elim
    | m n i =>
      cases y with
      | a => simp only [P.le]; intro h; exact h.elim
      | m k j =>
        simp only [P.le]
        rintro ⟨rfl, h1⟩ ⟨-, h2⟩
        obtain rfl : i = j := Fin.ext (by omega)
        rfl

lemma le_def (x y : P) : x ≤ y ↔ P.le x y := Iff.rfl

/-- The shift. -/
def beta : P.{u} → P.{u}
  | .a => .a
  | .m n i => .m (n + 1) i

lemma beta_injective : Function.Injective beta := by
  intro x y h
  cases x <;> cases y <;> simp_all [beta]

lemma beta_mono : Monotone beta := by
  intro x y
  cases x <;> cases y <;> simp only [le_def, P.le, beta] <;>
    first | (intros; trivial) | (intros; omega)

lemma a_le_beta (x : P) : P.a ≤ beta x := by
  cases x <;> simp [le_def, P.le, beta]

/-- `X`: the nerve of the one-point poset (a point). -/
noncomputable abbrev X : SSet.{u} := nerve PUnit.{u + 1}

/-- `Y`: the nerve of `P`. -/
noncomputable abbrev Y : SSet.{u} := nerve P

/-- `b`: the map induced by the shift. -/
noncomputable def b : Y ⟶ Y := nerveMap beta_mono.functor

/-- `f`: the vertex `a`. -/
noncomputable def f : X ⟶ Y :=
  nerveMap (Monotone.functor (f := fun _ : PUnit.{u + 1} => P.a) (fun _ _ _ => le_rfl))

lemma conn_of_zigzag {T : Type u} [Preorder T] (t0 : T)
    (h : ∀ t : T, SSet.π₀.mk (X := nerve T) (nerveEquiv.symm t) =
      SSet.π₀.mk (nerveEquiv.symm t0)) :
    (nerve T).IsConnected := by
  haveI : Nonempty T := ⟨t0⟩
  rw [SSet.isConnected_iff]
  refine ⟨⟨fun x y => ?_⟩, inferInstance⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  rw [h x, h y]

lemma mk_eq_of_le {T : Type u} [Preorder T] {s t : T} (hst : s ≤ t) :
    SSet.π₀.mk (X := nerve T) (nerveEquiv.symm s) = SSet.π₀.mk (nerveEquiv.symm t) :=
  SSet.π₀.sound (nerve.edgeMk (homOfLE hst))

lemma connX : X.IsConnected := conn_of_zigzag PUnit.unit (fun _ => rfl)

lemma connY : Y.IsConnected := by
  apply conn_of_zigzag P.a
  intro t
  cases t with
  | a => rfl
  | m n i =>
    by_cases hi : i.val = 0
    · have h1 : P.m n i ≤ P.m n 1 := by simp [le_def, P.le, hi]
      have h2 : P.a ≤ P.m n 1 := by simp [le_def, P.le]
      rw [mk_eq_of_le h1, mk_eq_of_le h2]
    · have h2 : P.a ≤ P.m n i := by simp [le_def, P.le, hi]
      rw [mk_eq_of_le h2]

lemma mono_b : Mono b := by
  haveI : ∀ n, Mono (b.app n) := fun n => by
    rw [mono_iff_injective]
    intro x y h
    apply nerve.ext_of_isThin
    funext i
    have h2 := congrArg (fun z : (nerve P).obj n => z.obj i) h
    exact beta_injective h2
  exact NatTrans.mono_of_mono_app b

lemma mono_f : Mono f := by
  haveI : ∀ n, Mono (f.app n) := fun n => by
    rw [mono_iff_injective]
    intro x y h
    apply nerve.ext_of_isThin
    funext i
    exact Subsingleton.elim _ _
  exact NatTrans.mono_of_mono_app f

lemma f_b : f ≫ b = f := by
  ext n x i
  rfl

lemma sq : IsPullback (𝟙 X) f f b := by
  haveI := mono_b
  have w : 𝟙 X ≫ f = f ≫ b := by rw [f_b]; simp
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => s.fst) (fun s => by simp) (fun s => ?_)
    (fun s m h1 _ => by simpa using h1)⟩⟩
  rw [← cancel_mono b, Category.assoc, f_b]
  exact s.condition

open Opposite
open scoped unitInterval ContinuousMap

abbrev simplexObj (n : ℕ) := op (SimplexCategory.mk n)

noncomputable abbrev Tel {S : SSet.{u}} (d : S ⟶ S) := colimit (tower d)

noncomputable abbrev leg {S : SSet.{u}} (d : S ⟶ S) (k : ℕ) : S ⟶ Tel d := colimit.ι (tower d) k

lemma leg_succ {S : SSet.{u}} (d : S ⟶ S) (k : ℕ) :
    d ≫ leg d (k+1) = leg d k := by
  have h := colimit.w (tower d) (homOfLE (k.le_add_right 1))
  rw [Functor.ofSequence_map_homOfLE_succ] at h
  exact h

noncomputable def evalColimit {S : SSet.{u}} (d : S ⟶ S) (j : SimplexCategoryᵒᵖ) :
    IsColimit (((evaluation _ _).obj j).mapCocone (colimit.cocone (tower d))) :=
  isColimitOfPreserves ((evaluation _ _).obj j) (colimit.isColimit (tower d))

lemma simplex_representative {S : SSet.{u}} (d : S ⟶ S) (j : SimplexCategoryᵒᵖ)
    (x : (Tel d).obj j) : ∃ (k : ℕ) (y : S.obj j), (leg d k).app j y = x :=
  Types.jointly_surjective_of_isColimit (evalColimit d j) x

noncomputable def stageCocone {S : SSet.{u}} (d : S ⟶ S) (j : SimplexCategoryᵒᵖ)
    {A : Type u} (g : ℕ → (S.obj j → A))
    (h : ∀ k y, g (k+1) (d.app j y) = g k y) :
    Cocone (tower d ⋙ (evaluation _ _).obj j) where
  pt := A
  ι := NatTrans.ofSequence (fun k => ↾(g k)) (by
    intro k
    simp only [Functor.comp_map, tower, Functor.ofSequence_map_homOfLE_succ]
    ext y
    exact h k y)

/-- Descend a compatible family of functions from the stages in a fixed degree. -/
noncomputable def stageDesc {S : SSet.{u}} (d : S ⟶ S) (j : SimplexCategoryᵒᵖ)
    {A : Type u} (g : ℕ → (S.obj j → A))
    (h : ∀ k y, g (k+1) (d.app j y) = g k y) : (Tel d).obj j → A :=
  ((evalColimit d j).desc (stageCocone d j g h)).hom

lemma stageDesc_leg {S : SSet.{u}} (d : S ⟶ S) (j : SimplexCategoryᵒᵖ)
    {A : Type u} (g : ℕ → (S.obj j → A))
    (h : ∀ k y, g (k+1) (d.app j y) = g k y) (k : ℕ) (y : S.obj j) :
    stageDesc d j g h ((leg d k).app j y) = g k y :=
  congrArg (fun t => t y) ((evalColimit d j).fac (stageCocone d j g h) k)

/-- Extend a simplex operator by fixing the new first vertex. -/
def front {n m : ℕ} (a : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    SimplexCategory.mk (n+1) ⟶ SimplexCategory.mk (m+1) :=
  SimplexCategory.Hom.mk ⟨Fin.cons 0 (fun i => (a.toOrderHom i).succ), by
    intro i j h
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j => simpa using a.toOrderHom.monotone ((Fin.succ_le_succ_iff.mp h))⟩

/-- Shift a chain so that the base point can be prepended. -/
noncomputable def prepend {n : ℕ} (x : Y.obj (simplexObj n)) : Y.obj (simplexObj (n+1)) :=
  Monotone.functor (f := Fin.cons (α := fun _ => P) P.a (fun i => beta (x.obj i))) (by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact le_rfl
      | succ j => exact a_le_beta _
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j => exact beta_mono (leOfHom (x.map (homOfLE ((Fin.succ_le_succ_iff.mp h))))))

lemma prepend_comm {n : ℕ} (x : Y.obj (simplexObj n)) :
    prepend (b.app _ x) = b.app _ (prepend x) := by
  apply nerve.ext_of_isThin
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change Fin.cons (α := fun _ => P) P.a (fun j => beta (beta (x.obj j))) i.succ =
      beta (Fin.cons (α := fun _ => P) P.a (fun j => beta (x.obj j)) i.succ)
    rw [Fin.cons_succ, Fin.cons_succ]

lemma prepend_map {n m : ℕ} (a : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (x : Y.obj (simplexObj m)) : prepend (Y.map a.op x) = Y.map (front a).op (prepend x) := by
  apply nerve.ext_of_isThin
  funext i
  cases i using Fin.cases <;> rfl

/-- Cone a simplex in the telescope by moving its representative one stage forward. -/
noncomputable def cone (n : ℕ) :
    (Tel b).obj (simplexObj n) → (Tel b).obj (simplexObj (n+1)) :=
  stageDesc b (simplexObj n) (fun k x => (leg b (k+1)).app _ (prepend x)) (by
    intro k x
    rw [prepend_comm]
    exact congrArg (fun z => z.app (simplexObj (n+1)) (prepend x)) (leg_succ b (k+1)))

lemma cone_leg {n : ℕ} (k : ℕ) (x : Y.obj (simplexObj n)) :
    cone n ((leg b k).app _ x) = (leg b (k+1)).app _ (prepend x) :=
  stageDesc_leg b _ _ _ k x

lemma app_naturality {S T : SSet.{u}} (f : S ⟶ T) {i j : SimplexCategoryᵒᵖ}
    (a : i ⟶ j) (x : S.obj i) :
    T.map a (f.app i x) = f.app j (S.map a x) :=
  (congrArg (fun t => t x) (f.naturality a)).symm

lemma cone_map {n m : ℕ} (a : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (x : (Tel b).obj (simplexObj m)) :
    cone n ((Tel b).map a.op x) = (Tel b).map (front a).op (cone m x) := by
  obtain ⟨k, y, rfl⟩ := simplex_representative b _ x
  rw [app_naturality (leg b k) a.op y, cone_leg, cone_leg,
    app_naturality (leg b (k+1)) (front a).op (prepend y), prepend_map]

abbrev Bary (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))

/-- Give the cone vertex weight s and scale the old weights by 1 - s. -/
noncomputable def baryCone {n : ℕ} (s : I) (t : Bary n) : Bary (n+1) :=
  ⟨Fin.cons (s : ℝ) (fun i => (1 - (s : ℝ)) * t.val i), by
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact s.2.1
      | succ i =>
        rw [Fin.cons_succ]
        exact mul_nonneg (sub_nonneg.mpr s.2.2) (t.2.1 i)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, t.2.2, mul_one]
      ring⟩

lemma continuous_baryCone (n : ℕ) : Continuous (fun p : I × Bary n => baryCone p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    change Continuous (fun p : I × Bary n => (p.1 : ℝ))
    exact continuous_subtype_val.comp continuous_fst
  | succ i =>
    change Continuous (fun p : I × Bary n => Fin.cons (α := fun _ => ℝ) (p.1 : ℝ)
      (fun j => (1 - (p.1 : ℝ)) * p.2.val j) i.succ)
    simp only [Fin.cons_succ]
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

lemma front_zero {n m : ℕ} (a : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    (front a).toOrderHom 0 = 0 := rfl

lemma front_succ {n m : ℕ} (a : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (j : Fin (n+1)) : (front a).toOrderHom j.succ = (a.toOrderHom j).succ := by
  change Fin.cons (α := fun _ => Fin (m+2)) 0 (fun k => (a.toOrderHom k).succ) j.succ = _
  rw [Fin.cons_succ]

lemma baryCone_coord_zero {n : ℕ} (s : I) (t : Bary n) : (baryCone s t).val 0 = (s : ℝ) := rfl

lemma baryCone_coord_succ {n : ℕ} (s : I) (t : Bary n) (i : Fin (n+1)) :
    (baryCone s t).val i.succ = (1 - (s : ℝ)) * t.val i := by
  change Fin.cons (α := fun _ => ℝ) (s : ℝ) (fun j => (1 - (s : ℝ)) * t.val j) i.succ = _
  rw [Fin.cons_succ]

lemma baryCone_map {n m : ℕ} (a : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (s : I) (t : Bary n) :
    stdSimplex.map (front a).toOrderHom (baryCone s t) =
      baryCone s (stdSimplex.map a.toOrderHom t) := by
  classical
  apply Subtype.ext
  funext i
  change FunOnFinite.linearMap ℝ ℝ (front a).toOrderHom (baryCone s t).val i = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    simp [front_zero, front_succ, baryCone_coord_zero]
  | succ i =>
    have hne : (0 : Fin (m+2)) ≠ i.succ := Fin.ne_of_lt i.succ_pos
    rw [baryCone_coord_succ]
    change _ = (1 - (s : ℝ)) * FunOnFinite.linearMap ℝ ℝ a.toOrderHom t.val i
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Finset.mul_sum]
    simp only [front_zero, front_succ, hne, if_false, zero_add, Fin.succ_inj,
      baryCone_coord_succ]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all

open Simplicial

lemma baryCone_zero {n : ℕ} (t : Bary n) :
    baryCone 0 t = stdSimplex.map (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom t := by
  classical
  apply Subtype.ext
  funext i
  change _ = FunOnFinite.linearMap ℝ ℝ _ t.val i
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  cases i using Fin.cases with
  | zero => simp [baryCone, SimplexCategory.δ, Fin.succAbove]
  | succ i =>
    simp [baryCone, SimplexCategory.δ, Fin.succAbove, Finset.sum_ite_eq']

lemma baryCone_one {n : ℕ} (t : Bary n) : baryCone 1 t = stdSimplex.vertex 0 := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases <;> simp [baryCone]

noncomputable def atVertex {S : SSet.{u}} (x : S.obj (simplexObj 0)) : Realization S :=
  Quot.mk (Glue S) ⟨⟨0, x⟩, stdSimplex.vertex 0⟩

noncomputable def baseY : (Tel b).obj (simplexObj 0) :=
  (leg b 0).app _ (ComposableArrows.mk₀ P.a)

lemma baseY_stage (k : ℕ) :
    (leg b k).app (simplexObj 0) (ComposableArrows.mk₀ P.a) = baseY := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    exact congrArg (fun z => z.app (simplexObj 0) (ComposableArrows.mk₀ P.a)) (leg_succ b k)

lemma cone_tail {n : ℕ} (x : (Tel b).obj (simplexObj n)) :
    (Tel b).map (SimplexCategory.δ (0 : Fin (n+2))).op (cone n x) = x := by
  obtain ⟨k, y, rfl⟩ := simplex_representative b _ x
  rw [cone_leg, app_naturality (leg b (k+1)) (SimplexCategory.δ (0 : Fin (n+2))).op (prepend y)]
  have h : Y.map (SimplexCategory.δ (0 : Fin (n+2))).op (prepend y) = b.app _ y := by
    apply nerve.ext_of_isThin
    funext j
    change Fin.cons (α := fun _ => P) P.a (fun i => beta (y.obj i)) ((0 : Fin (n+2)).succAbove j) = _
    rw [Fin.succAbove_zero, Fin.cons_succ]
    rfl
  rw [h]
  exact congrArg (fun z => z.app (simplexObj n) y) (leg_succ b k)

lemma cone_head {n : ℕ} (x : (Tel b).obj (simplexObj n)) :
    (Tel b).map (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0).op (cone n x) = baseY := by
  obtain ⟨k, y, rfl⟩ := simplex_representative b _ x
  rw [cone_leg, app_naturality (leg b (k+1)) (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0).op (prepend y)]
  have h : Y.map (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0).op (prepend y) =
      ComposableArrows.mk₀ P.a := by
    apply nerve.ext_of_isThin
    funext j
    rfl
  rw [h, baseY_stage]

lemma cone_base :
    cone 0 baseY = (Tel b).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op baseY := by
  let a : Y.obj (simplexObj 0) := ComposableArrows.mk₀ P.a
  change cone 0 ((leg b 0).app (simplexObj 0) a) = _
  rw [cone_leg]
  have e : prepend (ComposableArrows.mk₀ P.a) =
      Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ P.a) := by
    apply nerve.ext_of_isThin
    funext i
    cases i using Fin.cases <;> rfl
  change (leg b 1).app _ (prepend a) = _
  rw [show prepend a = Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a from e,
    ← app_naturality (leg b 1) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a]
  have h : (leg b 1).app (simplexObj 0) a = baseY := baseY_stage 1
  rw [h]

noncomputable def contractRep (p : SimplexPoints (Tel b)) (s : I) : Realization (Tel b) :=
  Quot.mk (Glue (Tel b)) ⟨⟨p.1.1 + 1, cone p.1.1 p.1.2⟩, baryCone s p.2⟩

lemma contractRep_glue (s : I) {p q : SimplexPoints (Tel b)} (h : Glue (Tel b) p q) :
    contractRep p s = contractRep q s := by
  cases h with
  | identify a x t =>
    unfold contractRep
    rw [cone_map, ← baryCone_map]
    exact Quot.sound (Glue.identify (front a) (cone _ x) (baryCone s t))

/-- The contraction of the realized telescope, defined on the realization quotient. -/
noncomputable def contract (p : I × Realization (Tel b)) : Realization (Tel b) :=
  Quot.lift (fun q => contractRep q p.1) (fun _ _ h => contractRep_glue p.1 h) p.2

lemma contract_mk (p : SimplexPoints (Tel b)) (s : I) :
    contract (s, Quot.mk _ p) = contractRep p s := rfl

lemma continuous_realizationSimplex {S : SSet.{u}} {n : ℕ} (x : S.obj (simplexObj n)) :
    Continuous (fun t : Bary n => Quot.mk (Glue S) ⟨⟨n, x⟩, t⟩) := by
  apply continuous_quot_mk.comp
  exact @continuous_sigmaMk (Σ k : ℕ, S.obj (simplexObj k)) (fun s => Bary s.1) _ ⟨n, x⟩

lemma continuous_contract : Continuous contract := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  change Continuous (fun p : I × SimplexPoints (Tel b) => contractRep p.2 p.1)
  suffices hh : Continuous (fun p : SimplexPoints (Tel b) × I => contractRep p.1 p.2) by
    exact hh.comp continuous_swap
  let g (z : SimplexPoints (Tel b)) : C(I, Realization (Tel b)) :=
    ⟨fun s => contractRep z s, by
      exact (continuous_realizationSimplex (cone z.1.1 z.1.2)).comp
        ((continuous_baryCone z.1.1).comp (continuous_id.prodMk continuous_const))⟩
  have hc : Continuous g := by
    apply continuous_sigma
    rintro ⟨n, x⟩
    let h : C(Bary n × I, Realization (Tel b)) :=
      ⟨fun p => contractRep ⟨⟨n, x⟩, p.1⟩ p.2, by
        exact (continuous_realizationSimplex (cone n x)).comp
          ((continuous_baryCone n).comp continuous_swap)⟩
    exact h.curry.continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨g, hc⟩

lemma contract_zero (p : Realization (Tel b)) : contract (0, p) = p := by
  induction p using Quot.inductionOn with
  | _ p =>
    obtain ⟨⟨n, x⟩, t⟩ := p
    rw [contract_mk]
    unfold contractRep
    dsimp only
    rw [baryCone_zero]
    have h := Quot.sound (Glue.identify (SimplexCategory.δ (0 : Fin (n+2))) (cone n x) t)
    rw [cone_tail] at h
    exact h.symm

lemma contract_one (p : Realization (Tel b)) : contract (1, p) = atVertex baseY := by
  induction p using Quot.inductionOn with
  | _ p =>
    obtain ⟨⟨n, x⟩, t⟩ := p
    rw [contract_mk]
    unfold contractRep
    dsimp only
    rw [baryCone_one]
    have h := Quot.sound (Glue.identify (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0)
      (cone n x) (stdSimplex.vertex (S := ℝ) 0))
    rw [cone_head, stdSimplex.map_vertex] at h
    exact h.symm

lemma bary_zero_unique (p q : Bary 0) : p = q := by
  apply Subtype.ext
  funext i
  have hp := p.2.2
  have hq := q.2.2
  rw [Fin.sum_univ_one] at hp hq
  have hi : i = 0 := Fin.ext (by omega)
  rw [hi, hp, hq]

lemma contract_base (s : I) : contract (s, atVertex baseY) = atVertex baseY := by
  change contractRep ⟨⟨0, baseY⟩, stdSimplex.vertex 0⟩ s = _
  unfold contractRep
  dsimp only
  rw [cone_base]
  have h := Quot.sound (Glue.identify (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) baseY
    (baryCone s (stdSimplex.vertex 0)))
  exact h.trans (congrArg (fun t => Quot.mk (Glue (Tel b)) ⟨⟨0, baseY⟩, t⟩) (bary_zero_unique _ _))

noncomputable def baseX : (Tel (𝟙 X)).obj (simplexObj 0) :=
  (leg (𝟙 X) 0).app _ (ComposableArrows.mk₀ PUnit.unit)

lemma baseX_stage (k : ℕ) :
    (leg (𝟙 X) k).app (simplexObj 0) (ComposableArrows.mk₀ PUnit.unit) = baseX := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    exact congrArg (fun z => z.app (simplexObj 0) (ComposableArrows.mk₀ PUnit.unit)) (leg_succ (𝟙 X) k)

lemma source_singleton (p : Realization (Tel (𝟙 X))) : p = atVertex baseX := by
  induction p using Quot.inductionOn with
  | _ p =>
    obtain ⟨⟨n, x⟩, t⟩ := p
    obtain ⟨k, y, rfl⟩ := simplex_representative (𝟙 X) (simplexObj n) x
    let a := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
    have e : y = X.map a.op (ComposableArrows.mk₀ PUnit.unit) := by
      apply nerve.ext_of_isThin
      funext i
      exact Subsingleton.elim _ _
    have h := Quot.sound (Glue.identify a
      ((leg (𝟙 X) k).app (simplexObj 0) (ComposableArrows.mk₀ PUnit.unit)) t)
    rw [app_naturality (leg (𝟙 X) k) a.op (ComposableArrows.mk₀ PUnit.unit),
      ← e, baseX_stage] at h
    exact h.trans (congrArg (fun t => Quot.mk (Glue (Tel (𝟙 X))) ⟨⟨0, baseX⟩, t⟩)
      (bary_zero_unique _ _))

lemma towerMap_base :
    realizationMap (towerMap f.{u} sq.w) (atVertex baseX) = atVertex baseY := by
  let x : X.{u}.obj (simplexObj 0) := ComposableArrows.mk₀ PUnit.unit
  change atVertex ((towerMap f sq.w).app (simplexObj 0) ((leg (𝟙 X) 0).app (simplexObj 0) x)) = atVertex baseY
  have h : leg (𝟙 X.{u}) 0 ≫ towerMap f sq.w = f ≫ leg b 0 := by
    unfold towerMap
    exact ι_colimMap _ 0
  have e : (towerMap f sq.w).app (simplexObj 0) ((leg (𝟙 X) 0).app (simplexObj 0) x) = baseY :=
    congrArg (fun z => z.app (simplexObj 0) x) h
  exact congrArg atVertex e

lemma weq : WeakHomotopyEquivalence (realizationMap (towerMap f sq.w)) := by
  have hconst : ∀ p : Realization (Tel (𝟙 X)),
      realizationMap (towerMap f sq.w) p = atVertex baseY :=
    fun p => (congrArg _ (source_singleton p)).trans towerMap_base
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨atVertex baseX, ?_⟩
    rw [towerMap_base]
    exact Joined.symm ⟨⟨⟨fun s => contract (s, y),
      continuous_contract.comp (continuous_id.prodMk continuous_const)⟩,
      contract_zero y, contract_one y⟩⟩
  · intro p q _
    have e := (source_singleton p).trans (source_singleton q).symm
    rw [e]
  · intro n x
    constructor
    · intro p q _
      have e : p = q := by
        ext t
        exact (source_singleton (p t)).trans (source_singleton (q t)).symm
      rw [e]
    · intro q
      refine ⟨GenLoop.const, GenLoop.Homotopic.symm ?_⟩
      refine ⟨⟨⟨⟨fun st => contract (st.1, q st.2),
        continuous_contract.comp (continuous_fst.prodMk (q.1.continuous.comp continuous_snd))⟩,
        ?_, ?_⟩, ?_⟩⟩
      · intro t
        exact contract_zero (q t)
      · intro t
        exact (contract_one (q t)).trans (hconst x).symm
      · intro s t ht
        change contract (s, q t) = q t
        have hq : q t = realizationMap (towerMap f sq.w) x := q.2 t ht
        rw [hq, hconst x, contract_base]

lemma dimX : X.HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [SSet.degenerate_eq_iUnion_range_σ]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.top_eq_univ, Set.mem_univ, iff_true]
    refine ⟨0, X.δ 0 x, ?_⟩
    apply nerve.ext_of_isThin
    funext i
    exact Subsingleton.elim _ _

/-- The cocycle: `1` on the edge `a < c_0`, `0` on every other edge. -/
noncomputable def cval (x : Y _⦋1⦌) : ℤ := by
  classical exact if x.obj 0 = P.a ∧ x.obj 1 = P.m 0 1 then 1 else 0

/-- The cocycle as a map from the 1-chains. -/
noncomputable def phi : (Y.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).X 1 ⟶ ModuleCat.of ℤ (ULift.{u} ℤ) :=
  Cofan.IsColimit.desc (Y.isColimitChainComplexXCofan (ModuleCat.of ℤ (ULift.{u} ℤ)) 1)
    (fun x => cval x • 𝟙 _)

lemma ι_phi (x : Y _⦋1⦌) :
    Y.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) x ≫ phi = cval x • 𝟙 _ :=
  Cofan.IsColimit.fac _ _ _

lemma top_c0 (q : P) (h : P.m 0 1 ≤ q) : q = P.m 0 1 := by
  cases q with
  | a => exact h.elim
  | m k j =>
    simp only [le_def, P.le] at h
    obtain ⟨rfl, h⟩ := h
    have : j = 1 := Fin.ext (by simp; omega)
    rw [this]

lemma bot_a (q : P) (h : q ≤ P.a) : q = P.a := by
  cases q with
  | a => rfl
  | m k j => exact h.elim

lemma between (q : P) (h1 : P.a ≤ q) (h2 : q ≤ P.m 0 1) : q = P.a ∨ q = P.m 0 1 := by
  cases q with
  | a => exact Or.inl rfl
  | m k j =>
    simp only [le_def, P.le] at h1 h2
    obtain ⟨rfl, h2⟩ := h2
    right
    have : j = 1 := Fin.ext (by simp; omega)
    rw [this]

lemma cval_cocycle (x : Y _⦋2⦌) : cval (Y.δ 0 x) - cval (Y.δ 1 x) + cval (Y.δ 2 x) = 0 := by
  have h01 : x.obj 0 ≤ x.obj 1 := leOfHom (x.map' 0 1 (by omega) (Nat.le_succ 1))
  have h12 : x.obj 1 ≤ x.obj 2 := leOfHom (x.map' 1 2 (by omega) (le_refl 2))
  have e0 : cval (Y.δ 0 x) = (by classical exact if x.obj 1 = P.a ∧ x.obj 2 = P.m 0 1 then 1 else 0) := rfl
  have e1 : cval (Y.δ 1 x) = (by classical exact if x.obj 0 = P.a ∧ x.obj 2 = P.m 0 1 then 1 else 0) := rfl
  have e2 : cval (Y.δ 2 x) = (by classical exact if x.obj 0 = P.a ∧ x.obj 1 = P.m 0 1 then 1 else 0) := rfl
  rw [e0, e1, e2]
  generalize x.obj 0 = p, x.obj 1 = q, x.obj 2 = r at h01 h12 ⊢
  by_cases hp : p = P.a
  · subst hp
    by_cases hr : r = P.m 0 1
    · subst hr
      rcases between q h01 h12 with rfl | rfl <;> simp
    · have hq : q ≠ P.m 0 1 := fun hq => hr (top_c0 r (hq ▸ h12))
      simp [hr, hq]
  · have hq : q ≠ P.a := fun hq => hp (bot_a p (hq ▸ h01))
    simp [hp, hq]

lemma d_phi : (Y.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).d 2 1 ≫ phi = 0 := by
  apply Y.chainComplex_hom_ext
  intro x
  rw [SSet.ιChainComplex_d_assoc, comp_zero, Preadditive.sum_comp, Fin.sum_univ_three]
  simp only [Preadditive.zsmul_comp, ι_phi]
  have h := cval_cocycle x
  have h' : cval (Y.δ 0 x) + cval (Y.δ 2 x) = cval (Y.δ 1 x) := by omega
  simp [← h', add_smul]

/-- The edge `p ≤ q` of the nerve. -/
noncomputable def edge (p q : P) (h : p ≤ q) : Y _⦋1⦌ := ComposableArrows.mk₁ (homOfLE h)

/-- The vertex `p` of the nerve. -/
noncomputable def vert (p : P) : Y _⦋0⦌ := ComposableArrows.mk₀ p

lemma δ0_edge (p q : P) (h : p ≤ q) : Y.δ 0 (edge p q h) = vert q := by
  apply nerve.ext_of_isThin
  funext i
  fin_cases i
  rfl

lemma δ1_edge (p q : P) (h : p ≤ q) : Y.δ 1 (edge p q h) = vert p := by
  apply nerve.ext_of_isThin
  funext i
  fin_cases i
  rfl

lemma δ0_edge' (p q : P) (h : p ≤ q) :
    (ConcreteCategory.hom (SimplicialObject.δ Y (0 : Fin 2))) (edge p q h) = vert q :=
  δ0_edge p q h

lemma δ1_edge' (p q : P) (h : p ≤ q) :
    (ConcreteCategory.hom (SimplicialObject.δ Y (1 : Fin 2))) (edge p q h) = vert p :=
  δ1_edge p q h

lemma cval_edge (p q : P) (h : p ≤ q) :
    cval (edge p q h) = (by classical exact if p = P.a ∧ q = P.m 0 1 then 1 else 0) := rfl

lemma le_ac : P.a ≤ P.m 0 1 := by simp [le_def, P.le]
lemma le_bc : P.m 0 0 ≤ P.m 0 1 := by simp [le_def, P.le]
lemma le_bd : P.m 0 0 ≤ P.m 0 2 := by simp [le_def, P.le]
lemma le_ad : P.a ≤ P.m 0 2 := by simp [le_def, P.le]

/-- The 1-cycle going around the unfilled circle. -/
noncomputable def zc : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (Y.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).X 1 :=
  Y.ιChainComplex (edge _ _ le_ac) - Y.ιChainComplex (edge _ _ le_bc)
    + Y.ιChainComplex (edge _ _ le_bd) - Y.ιChainComplex (edge _ _ le_ad)

lemma zc_d : zc ≫ (Y.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).d 1 0 = 0 := by
  simp only [zc, Preadditive.sub_comp, Preadditive.add_comp, SSet.ιChainComplex_d]
  simp
  simp only [δ0_edge', δ1_edge']
  abel

lemma zc_phi : zc ≫ phi = 𝟙 _ := by
  simp only [zc, Preadditive.sub_comp, Preadditive.add_comp, ι_phi, cval_edge]
  simp

/-- Step A of the plan: `H_1 (nerve P)` is not zero. -/
lemma H1Y_ne : ¬ IsZero (Y.homology (ModuleCat.of ℤ (ULift.{u} ℤ)) 1) := by
  intro hzero
  have hex : (Y.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hzero
  have hex' := ((Y.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).exactAt_iff' 2 1 0 (by simp) (by simp)).1 hex
  have h0 := (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).1 hex'
  have h0' : kernel.ι ((Y.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).d 1 0) ≫
      cokernel.π ((Y.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).d 2 1) = 0 := h0
  have e1 : kernel.lift ((Y.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).d 1 0) zc zc_d ≫ kernel.ι _ = zc :=
    kernel.lift_ι _ _ _
  have e2 : cokernel.π ((Y.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).d 2 1) ≫ cokernel.desc _ phi d_phi
      = phi := cokernel.π_desc _ _ _
  have key : zc ≫ phi = 0 := by
    rw [← e1, ← e2, Category.assoc, reassoc_of% h0', zero_comp, comp_zero]
  rw [zc_phi] at key
  have h1 := congrArg (fun g => g.hom (ULift.up (1 : ℤ))) key
  have h2 := congrArg ULift.down h1
  simpa using h2

lemma not_homEquiv : ¬ (∀ n : ℕ, IsIso (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n)) := by
  intro h
  haveI := h 1
  haveI := dimX
  have hX : IsZero (X.homology (ModuleCat.of ℤ (ULift.{u} ℤ)) 1) :=
    SSet.isZero_homology_of_hasDimensionLT X (ModuleCat.of ℤ (ULift.{u} ℤ)) 1 1
  exact H1Y_ne (hX.of_iso (asIso (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) 1)).symm)

end OMA.P_mo_326644

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326644.main) := by
  intro h
  have := OMA.P_mo_326644.connX
  have := OMA.P_mo_326644.connY
  have := OMA.P_mo_326644.mono_b
  have := OMA.P_mo_326644.mono_f
  exact OMA.P_mo_326644.not_homEquiv
    ((h OMA.P_mo_326644.X OMA.P_mo_326644.Y (CategoryTheory.CategoryStruct.id _) OMA.P_mo_326644.b OMA.P_mo_326644.f
      OMA.P_mo_326644.sq OMA.P_mo_326644.weq).2)
