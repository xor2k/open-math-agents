import OMAStatements.S_mo_437679
open OMA.S_mo_437679
open Set Metric Topology CategoryTheory CategoryTheory.Limits Simplicial Opposite
open scoped MonoidalCategory
universe u


namespace ExitProof

abbrev D (n : SimplexCategory) := stdSimplex ℝ (Fin (n.len + 1))

lemma push_coord {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → J) (t : stdSimplex ℝ I) (j : J) :
    stdSimplex.map f t j = ∑ i, if f i = j then t i else 0 := by
  change FunOnFinite.linearMap ℝ ℝ f t.val j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

lemma coord_nonneg {I : Type} [Fintype I] (t : stdSimplex ℝ I) (i : I) : 0 ≤ t i :=
  t.property.1 i

lemma push_zero {I J : Type} [Fintype I] [Fintype J] (f : I → J)
    (t : stdSimplex ℝ I) (j : J) (hj : j ∉ range f) :
    stdSimplex.map f t j = 0 := by
  classical
  rw [push_coord]
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (fun h => hj ⟨i, h⟩)]

lemma push_inj {I J : Type} [Fintype I] [Fintype J] (f : I → J)
    (hf : Function.Injective f) (t : stdSimplex ℝ I) (i : I) :
    stdSimplex.map f t (f i) = t i := by
  classical
  rw [push_coord, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact if_neg (fun h => hj (hf h))
  · simp

lemma push_pos {I J : Type} [Fintype I] [Fintype J] (f : I → J) (t : stdSimplex ℝ I)
    (ht : ∀ i, 0 < t i) (i : I) : 0 < stdSimplex.map f t (f i) := by
  classical
  rw [push_coord]
  apply lt_of_lt_of_le (ht i)
  simpa using
    (Finset.single_le_sum (f := fun j => if f j = f i then t j else 0)
      (fun j _ => by split_ifs <;> [exact coord_nonneg t j; exact le_rfl])
      (Finset.mem_univ i))

lemma pull_exists {I J : Type} [Fintype I] [Fintype J] (f : I → J)
    (hf : Function.Injective f) (x : stdSimplex ℝ J) (hx : ∀ j ∉ range f, x j = 0) :
    ∃ t : stdSimplex ℝ I, stdSimplex.map f t = x := by
  classical
  have hs : ∑ i, x (f i) = 1 := by
    rw [← x.property.2, ← Finset.sum_image (fun i _ j _ h => hf h)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    apply hx
    rintro ⟨i, rfl⟩
    exact hj (Finset.mem_image_of_mem f (Finset.mem_univ i))
  refine ⟨⟨fun i => x (f i), fun i => coord_nonneg x (f i), hs⟩, ?_⟩
  apply stdSimplex.ext
  funext j
  by_cases hj : j ∈ range f
  · obtain ⟨i, rfl⟩ := hj
    exact push_inj f hf _ i
  · exact (push_zero f _ j hj).trans (hx j hj).symm

lemma support_face {n : SimplexCategory} (x : D n) :
    ∃ (m : SimplexCategory) (g : m ⟶ n) (t : D m),
      Function.Injective g.toOrderHom ∧ (∀ i, 0 < t i) ∧ stdSimplex.map g.toOrderHom t = x := by
  classical
  let s := Finset.univ.filter fun i => 0 < x i
  have hne : s.Nonempty := by
    by_contra h
    have hz : ∀ i, x i = 0 := by
      intro i
      apply le_antisymm _ (coord_nonneg x i)
      exact le_of_not_gt (fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    have hh := x.property.2
    change (∑ i, x i) = 1 at hh
    norm_num [hz] at hh
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  let e := s.orderEmbOfFin hm
  let g : ⦋m⦌ ⟶ n := SimplexCategory.Hom.mk e.toOrderHom
  have hr : range g.toOrderHom = (s : Set _) := Finset.range_orderEmbOfFin s hm
  have hz : ∀ j ∉ range g.toOrderHom, x j = 0 := by
    intro j hj
    apply le_antisymm _ (coord_nonneg x j)
    exact le_of_not_gt (fun h => hj (hr.symm ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩ : j ∈ s)))
  obtain ⟨t, ht⟩ := pull_exists g.toOrderHom e.injective x hz
  refine ⟨_, g, t, e.injective, ?_, ht⟩
  intro i
  rw [← push_inj g.toOrderHom e.injective t i, ht]
  have hi : g.toOrderHom i ∈ (s : Set _) := hr ▸ mem_range_self i
  exact (Finset.mem_filter.mp (show g.toOrderHom i ∈ s from hi)).2

lemma factor_order {a b c : SimplexCategory} (f : a ⟶ c) (g : b ⟶ c)
    (hg : Function.Injective g.toOrderHom) (h : range f.toOrderHom ⊆ range g.toOrderHom) :
    ∃ k : a ⟶ b, k ≫ g = f := by
  classical
  have he (i) : ∃ j, g.toOrderHom j = f.toOrderHom i := h (mem_range_self i)
  choose k hk using he
  have hm : Monotone k := by
    intro i j hij
    by_contra! hji
    have hh := g.toOrderHom.monotone hji.le
    rw [hk, hk] at hh
    exact hji.ne (hg (by rw [hk, hk]; exact le_antisymm hh (f.toOrderHom.monotone hij)))
  refine ⟨SimplexCategory.Hom.mk ⟨k, hm⟩, ?_⟩
  apply SimplexCategory.Hom.ext
  exact OrderHom.ext _ _ (funext hk)

lemma range_factor {a c : SimplexCategory} (f : a ⟶ c) :
    ∃ (b : SimplexCategory) (g : b ⟶ c) (k : a ⟶ b),
      Function.Injective g.toOrderHom ∧ range g.toOrderHom = range f.toOrderHom ∧ k ≫ g = f := by
  classical
  let s := Finset.univ.image f.toOrderHom
  have hne : s.Nonempty := ⟨f.toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  let e := s.orderEmbOfFin hb
  let g : ⦋b⦌ ⟶ c := SimplexCategory.Hom.mk e.toOrderHom
  have hs : (s : Set _) = range f.toOrderHom := by ext j; simp [s]
  have hr : range g.toOrderHom = range f.toOrderHom := (Finset.range_orderEmbOfFin s hb).trans hs
  obtain ⟨k, hk⟩ := factor_order f g e.injective (le_of_eq hr.symm)
  exact ⟨_, g, k, e.injective, hr, hk⟩

lemma push_injective {a b : SimplexCategory} (g : a ⟶ b)
    (h : Function.Injective g.toOrderHom) : Function.Injective (stdSimplex.map (S := ℝ) g.toOrderHom) := by
  intro x y he
  apply stdSimplex.ext
  funext i
  rw [← push_inj g.toOrderHom h x i, ← push_inj g.toOrderHom h y i, he]

def edge (n : SimplexCategory) : Set (D n) := {x | ∃ i, x i = 0}

lemma closed_edge (n : SimplexCategory) : IsClosed (edge n) := by
  rw [show edge n = ⋃ i : Fin (n.len+1), Set.ofPred (fun x : D n => x i = 0) by ext x; simp [edge, Set.mem_ofPred_eq]]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

lemma push_edge {a b : SimplexCategory} (g : a ⟶ b) (h : ¬ Function.Surjective g.toOrderHom)
    (x : D a) : stdSimplex.map g.toOrderHom x ∈ edge b := by
  obtain ⟨j, hj⟩ := not_forall.mp h
  exact ⟨j, push_zero g.toOrderHom x j hj⟩

lemma interior_surjective {a b : SimplexCategory} (g : a ⟶ b) (x : D a)
    (hp : ∀ i, 0 < x i) (h : stdSimplex.map g.toOrderHom x ∈ edge b) :
    ¬ Function.Surjective g.toOrderHom := by
  intro hs
  obtain ⟨j, hj⟩ := h
  obtain ⟨i, rfl⟩ := hs j
  exact (ne_of_gt (push_pos g.toOrderHom x hp i)) hj

end ExitProof

namespace ExitProof

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

def atFace {n : ℕ} (b : (SSet.boundary n).toSSet ⟶ exitSet X)
    {m : SimplexCategory} (g : m ⟶ ⦋n⦌) (hg : ¬ Function.Surjective g.toOrderHom) :
    (exitSet X).obj (op m) :=
  b.app (op m) ⟨SSet.stdSimplex.objEquiv.symm g, hg⟩

noncomputable abbrev evalExit {m : SimplexCategory} (v : (exitSet X).obj (op m)) : C(D m, X) :=
  (TopCat.of X).toSSetObjEquiv (op m) v.val.2

lemma face_comp {n : ℕ} (b : (SSet.boundary n).toSSet ⟶ exitSet X)
    {m l : SimplexCategory} (g : m ⟶ ⦋n⦌) (k : l ⟶ m)
    (hg : ¬ Function.Surjective g.toOrderHom) (hk : ¬ Function.Surjective (k ≫ g).toOrderHom)
    (t : D l) :
    evalExit (atFace b (k ≫ g) hk) t = evalExit (atFace b g hg) (stdSimplex.map k.toOrderHom t) := by
  have hh := NatTrans.naturality_apply b k.op (⟨SSet.stdSimplex.objEquiv.symm g, hg⟩ :
    (SSet.boundary n).toSSet.obj (op m))
  exact congrArg (fun v => evalExit v t) hh

lemma same_face {n : ℕ} (b : (SSet.boundary n).toSSet ⟶ exitSet X)
    {m l : SimplexCategory} (g : m ⟶ ⦋n⦌) (k : l ⟶ ⦋n⦌)
    (hg : ¬ Function.Surjective g.toOrderHom) (hk : ¬ Function.Surjective k.toOrderHom)
    (hgi : Function.Injective g.toOrderHom)
    (t : D m) (z : D l) (hz : ∀ i, 0 < z i)
    (he : stdSimplex.map g.toOrderHom t = stdSimplex.map k.toOrderHom z) :
    evalExit (atFace b g hg) t = evalExit (atFace b k hk) z := by
  have hs : range k.toOrderHom ⊆ range g.toOrderHom := by
    rintro j ⟨i, rfl⟩
    by_contra hj
    have hh := push_pos k.toOrderHom z hz i
    rw [← he, push_zero g.toOrderHom t _ hj] at hh
    exact (lt_irrefl _ hh)
  obtain ⟨h, rfl⟩ := factor_order k g hgi hs
  rw [face_comp b g h hg hk]
  congr 1
  apply push_injective g hgi
  rw [stdSimplex.map_comp_apply]
  exact he

noncomputable def boundaryFun {n : ℕ} (b : (SSet.boundary n).toSSet ⟶ exitSet X)
    (y : X) (x : D ⦋n⦌) : X := by
  classical
  by_cases hx : x ∈ edge ⦋n⦌
  · let h := support_face x
    let m := h.choose
    let g := h.choose_spec.choose
    let t := h.choose_spec.choose_spec.choose
    have ht := h.choose_spec.choose_spec.choose_spec
    exact evalExit (atFace b g (interior_surjective g t ht.2.1 (ht.2.2.symm ▸ hx))) t
  · exact y

lemma boundary_eq_inj {n : ℕ} (b : (SSet.boundary n).toSSet ⟶ exitSet X) (y : X)
    {m : SimplexCategory} (g : m ⟶ ⦋n⦌) (hg : ¬ Function.Surjective g.toOrderHom)
    (hgi : Function.Injective g.toOrderHom) (t : D m) :
    boundaryFun b y (stdSimplex.map g.toOrderHom t) = evalExit (atFace b g hg) t := by
  classical
  let x := stdSimplex.map g.toOrderHom t
  have hx : x ∈ edge ⦋n⦌ := push_edge g hg t
  change boundaryFun b y x = _
  unfold boundaryFun
  rw [dif_pos hx]
  exact (same_face b g _ hg _ hgi t _ (support_face x).choose_spec.choose_spec.choose_spec.2.1
    (support_face x).choose_spec.choose_spec.choose_spec.2.2.symm).symm

lemma boundary_eq {n : ℕ} (b : (SSet.boundary n).toSSet ⟶ exitSet X) (y : X)
    {m : SimplexCategory} (g : m ⟶ ⦋n⦌) (hg : ¬ Function.Surjective g.toOrderHom) (t : D m) :
    boundaryFun b y (stdSimplex.map g.toOrderHom t) = evalExit (atFace b g hg) t := by
  obtain ⟨l, k, f, hki, hr, rfl⟩ := range_factor g
  have hk : ¬ Function.Surjective k.toOrderHom := by
    intro hs
    apply hg
    intro j
    have hj : j ∈ range k.toOrderHom := hs j
    change j ∈ range (f ≫ k).toOrderHom
    rw [← hr]
    exact hj
  rw [face_comp b k f hk hg]
  change boundaryFun b y (stdSimplex.map (k.toOrderHom ∘ f.toOrderHom) t) = _
  rw [← stdSimplex.map_comp_apply]
  exact boundary_eq_inj b y k hk hki _

lemma glue_closed {A B I : Type*} [TopologicalSpace A] [TopologicalSpace B] [Finite I]
    (f : A → B) (s : I → Set A) (hs : ∀ i, IsClosed (s i))
    (hf : ∀ i, ContinuousOn f (s i)) : ContinuousOn f (⋃ i, s i) := by
  classical
  letI := Fintype.ofFinite I
  have h (t : Finset I) : ContinuousOn f (⋃ i ∈ t, s i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.set_biUnion_insert]
      exact (hf i).union_of_isClosed ih (hs i) (isClosed_biUnion_finset (fun j _ => hs j))
  simpa using h Finset.univ

lemma continuous_boundary {n : ℕ} (b : (SSet.boundary n).toSSet ⟶ exitSet X) (y : X) :
    ContinuousOn (boundaryFun b y) (edge ⦋n⦌) := by
  classical
  rw [show edge ⦋n⦌ = ⋃ i : Fin (n+1), Set.ofPred (fun x : D ⦋n⦌ => x i = 0) by ext x; simp [edge, Set.mem_ofPred_eq]]
  apply glue_closed
  · intro j
    exact isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
  · intro j
    let s := Finset.univ.erase j
    by_cases h : s.Nonempty
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr h)
      let e := s.orderEmbOfFin hm
      let g : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk e.toOrderHom
      have hr : range g.toOrderHom = (s : Set _) := Finset.range_orderEmbOfFin s hm
      have hj : j ∉ range g.toOrderHom := by rw [hr]; simp [s]
      have hg : ¬ Function.Surjective g.toOrderHom := fun H => hj (H j)
      let f : D ⦋m⦌ → D ⦋n⦌ := stdSimplex.map g.toOrderHom
      have hfr : range f = Set.ofPred (fun x : D ⦋n⦌ => x j = 0) := by
        ext x
        constructor
        · rintro ⟨t, rfl⟩
          exact push_zero g.toOrderHom t j hj
        · intro hx
          apply pull_exists g.toOrderHom e.injective x
          intro k hk
          have he : k = j := by simpa [hr, s] using hk
          exact he.symm ▸ hx
      rw [← hfr]
      let E := ((stdSimplex.continuous_map g.toOrderHom).isClosedEmbedding
        (push_injective g e.injective)).isEmbedding.toHomeomorph
      rw [continuousOn_iff_continuous_restrict]
      have H : Continuous (fun t : D ⦋m⦌ => boundaryFun b y (f t)) := by
        exact (evalExit (atFace b g hg)).continuous.congr (fun t => (boundary_eq_inj b y g hg e.injective t).symm)
      exact (H.comp E.symm.continuous).congr (fun x => congrArg (boundaryFun b y)
        (congrArg Subtype.val (E.apply_symm_apply x)))
    · have he : Set.ofPred (fun x : D ⦋n⦌ => x j = 0) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hh (i : Fin (n+1)) : x i = 0 := by
          have hij : i = j := by
            by_contra hn
            exact h ⟨i, by simp [s, hn]⟩
          change x j = 0 at hx
          simpa [hij] using hx
        have hs := x.property.2
        change (∑ i, x i) = 1 at hs
        norm_num [hh] at hs
      simpa only [he] using (continuousOn_empty (boundaryFun b y))

end ExitProof

namespace ExitProof

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

lemma stratum_sub (s : Cell X) : stratum s ⊆ s.val := by
  rw [← s.property.choose_spec]
  exact CWComplex.openCell_subset_closedCell _ _

lemma eval_mem {m : SimplexCategory} (v : (exitSet X).obj (op m)) (x : D m) :
    evalExit v x ∈ (v.val.1.obj (Fin.last m.len)).val := by
  obtain ⟨l, g, t, _, ht, rfl⟩ := support_face x
  exact (leOfHom (v.val.1.map (homOfLE (Fin.le_last _))))
    (stratum_sub _ (v.property l g t ht))

lemma extend_cell {n : ℕ} (h : Regular X) (s : Cell X)
    (b : C(edge ⦋n⦌, X)) (hb : ∀ x, b x ∈ s.val) :
    ∃ f : C(D ⦋n⦌, X), (∀ x : edge ⦋n⦌, f x.val = b x) ∧
      (∀ x : D ⦋n⦌, (∀ i, 0 < x i) → f x ∈ stratum s) := by
  classical
  let i := s.property.choose
  let B := closedBall (0 : Fin i.1 → ℝ) 1
  let c : B → X := fun z => RelCWComplex.map i.1 i.2 z.val
  have hc : Continuous c := (RelCWComplex.continuousOn i.1 i.2).restrict
  have hi : Function.Injective c := fun x y hxy => Subtype.ext (h i x.property y.property hxy)
  let e := (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph
  have he : range c = s.val := by
    rw [← s.property.choose_spec]
    ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨z.val, z.property, hz⟩, fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, hx⟩⟩
  let b' : C(edge ⦋n⦌, B) :=
    ⟨fun x => e.symm ⟨b x, he.symm ▸ hb x⟩,
      e.symm.continuous.comp (b.continuous.subtype_mk _)⟩
  obtain ⟨v, hv⟩ := ContinuousMap.exists_extension (IsClosedEmbedding.subtypeVal (closed_edge ⦋n⦌)) b'
  let r : D ⦋n⦌ → ℝ := fun x => 1 / (1 + ∏ j, x j)
  have hn (x : D ⦋n⦌) : 0 ≤ ∏ j, x j := Finset.prod_nonneg (fun j _ => coord_nonneg x j)
  have rpos (x : D ⦋n⦌) : 0 < r x := by
    dsimp [r]
    exact div_pos zero_lt_one (by linarith [hn x])
  have rle (x : D ⦋n⦌) : r x ≤ 1 := by
    dsimp [r]
    exact (div_le_iff₀ (by linarith [hn x])).mpr (by linarith [hn x])
  have cr : Continuous r := by
    apply continuous_const.div (continuous_const.add (continuous_finset_prod _ (fun j _ =>
      (continuous_apply j).comp continuous_subtype_val)))
    intro x hx
    change 1 + (∏ j, x j) = 0 at hx
    linarith [hn x]
  have hvle (x : D ⦋n⦌) : ‖(v x).val‖ ≤ 1 := by
    have hh := (v x).property
    change dist (v x).val 0 ≤ 1 at hh
    rwa [dist_zero_right] at hh
  have hs (x : D ⦋n⦌) : r x • (v x).val ∈ B := by
    change _ ∈ closedBall (0 : Fin i.1 → ℝ) 1
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (rpos x).le]
    exact mul_le_one₀ (rle x) (norm_nonneg _) (hvle x)
  refine ⟨⟨fun x => c ⟨r x • (v x).val, hs x⟩,
    hc.comp ((cr.smul (continuous_subtype_val.comp v.continuous)).subtype_mk _)⟩, ?_, ?_⟩
  · intro x
    obtain ⟨j, hj⟩ := x.property
    have hz : (∏ k, x.val k) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
    have hr : r x.val = 1 := by simp [r, hz]
    have hvx : v x.val = b' x := ContinuousMap.congr_fun hv x
    change c ⟨r x.val • (v x.val).val, _⟩ = b x
    have hh : (⟨r x.val • (v x.val).val, hs x.val⟩ : B) = b' x := by
      apply Subtype.ext
      change r x.val • (v x.val).val = (b' x).val
      rw [hr, one_smul, hvx]
    rw [hh]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨b x, he.symm ▸ hb x⟩)
  · intro x hx
    refine ⟨r x • (v x).val, ?_, rfl⟩
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (rpos x).le]
    have hp : 0 < ∏ j, x j := Finset.prod_pos (fun j _ => hx j)
    have hlt : r x < 1 := by
      dsimp [r]
      exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left (hvle x) (rpos x).le) hlt

end ExitProof

namespace ExitProof

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

lemma from_yoneda {Y : SSet.{u}} {m n : SimplexCategory} (a : Y.obj (op n)) (g : m ⟶ n) :
    (SSet.yonedaEquiv.symm a).app (op m) (SSet.stdSimplex.objEquiv.symm g) =
      Y.map g.op a := by
  rfl

lemma face_chain {n : ℕ} (a : (nerve (Cell X)).obj (op ⦋n⦌))
    (b : (SSet.boundary n).toSSet ⟶ exitSet X)
    (w : b ≫ exitProjection X = (SSet.boundary n).ι ≫ SSet.yonedaEquiv.symm a)
    {m : SimplexCategory} (g : m ⟶ ⦋n⦌) (hg : ¬ Function.Surjective g.toOrderHom) :
    (atFace b g hg).val.1 = (nerve (Cell X)).map g.op a := by
  have hw := ConcreteCategory.congr_hom (NatTrans.congr_app w (op m))
    (⟨SSet.stdSimplex.objEquiv.symm g, hg⟩ : (SSet.boundary n).toSSet.obj (op m))
  exact hw.trans (from_yoneda a g)

set_option maxHeartbeats 1000000 in
lemma boundary_lift (h : Regular X) (n : ℕ) :
    HasLiftingProperty (SSet.boundary n).ι (exitProjection X) := by
  classical
  constructor
  intro b g sq
  let a := SSet.yonedaEquiv g
  have ga : SSet.yonedaEquiv.symm a = g := Equiv.symm_apply_apply _ _
  have w : b ≫ exitProjection X = (SSet.boundary n).ι ≫ SSet.yonedaEquiv.symm a := by
    rw [ga]
    exact sq.w
  let s : Cell X := a.obj (Fin.last n)
  let i := s.property.choose
  let y : X := RelCWComplex.map i.1 i.2 0
  let b' : C(edge ⦋n⦌, X) :=
    ⟨fun x => boundaryFun b y x.val, (continuousOn_iff_continuous_restrict.mp (continuous_boundary b y))⟩
  have hb (x : edge ⦋n⦌) : b' x ∈ s.val := by
    obtain ⟨m, k, t, _, ht, he⟩ := support_face x.val
    have hk := interior_surjective k t ht (he.symm ▸ x.property)
    change boundaryFun b y x.val ∈ s.val
    rw [← he, boundary_eq b y k hk]
    have hm := eval_mem (atFace b k hk) t
    rw [face_chain a b w k hk] at hm
    exact (leOfHom (a.map (homOfLE (Fin.le_last (k.toOrderHom (Fin.last m.len)))))) hm
  obtain ⟨f, hf, hi⟩ := extend_cell h s b' hb
  have hface {m : SimplexCategory} (k : m ⟶ ⦋n⦌) (hk : ¬ Function.Surjective k.toOrderHom)
      (t : D m) : f (stdSimplex.map k.toOrderHom t) = evalExit (atFace b k hk) t := by
    exact (hf ⟨_, push_edge k hk t⟩).trans (boundary_eq b y k hk t)
  let f' := (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) |>.symm f
  have hf' : (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) f' = f := Equiv.apply_symm_apply _ _
  have exit : ExitCondition a f' := by
    intro m k t ht
    rw [hf']
    by_cases hk : Function.Surjective k.toOrderHom
    · have hlast : k.toOrderHom (Fin.last m.len) = Fin.last n := by
        obtain ⟨j, hj⟩ := hk (Fin.last n)
        exact le_antisymm (Fin.le_last _) (hj ▸ k.toOrderHom.monotone (Fin.le_last j))
      rw [hlast]
      apply hi
      intro j
      obtain ⟨i, rfl⟩ := hk j
      exact push_pos k.toOrderHom t ht i
    · rw [hface k hk]
      have hv := (atFace b k hk).property m (𝟙 m) t ht
      rw [face_chain a b w k hk] at hv
      change evalExit (atFace b k hk) (stdSimplex.map id t) ∈
        stratum (a.obj (k.toOrderHom (Fin.last m.len))) at hv
      simpa using hv
  let v : (exitSet X).obj (op ⦋n⦌) := ⟨⟨a, f'⟩, exit⟩
  refine ⟨⟨SSet.yonedaEquiv.symm v, ?_, ?_⟩⟩
  · apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    rintro ⟨k, hk⟩
    let m := j.unop
    obtain ⟨l, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective k
    change (SSet.yonedaEquiv.symm v).app (op m) (SSet.stdSimplex.objEquiv.symm l) = atFace b l hk
    rw [from_yoneda]
    apply Subtype.ext
    apply Prod.ext
    · exact (face_chain a b w l hk).symm
    · apply ((TopCat.of X).toSSetObjEquiv (op m)).injective
      ext t
      change ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) f') (stdSimplex.map l.toOrderHom t) = _
      rw [hf']
      exact hface l hk t
  · rw [SSet.yonedaEquiv_symm_comp]
    exact ga

end ExitProof

namespace ExitProof

open HomotopicalAlgebra

lemma attach_lift {A B X Y : SSet.{u}} (p : X ⟶ Y) {f : A ⟶ B}
    {α : Type} {C D : α → SSet.{u}} {g : ∀ a, C a ⟶ D a}
    (d : AttachCells g f) (h : ∀ a, HasLiftingProperty (g a) p) : HasLiftingProperty f p := by
  letI : HasLiftingProperty d.m p := by
    constructor
    intro x y sq
    have ss (j : d.ι) : CommSq (d.cofan₁.inj j ≫ x) (g (d.π j)) p (d.cofan₂.inj j ≫ y) := by
      constructor
      rw [Category.assoc, sq.w, ← Category.assoc, d.hm, Category.assoc]
    letI (j : d.ι) : (ss j).HasLift := (h (d.π j)).sq_hasLift (ss j)
    let L := Cofan.mk X (fun j => (ss j).lift)
    have hL (j : d.ι) : d.cofan₂.inj j ≫ d.isColimit₂.desc L = (ss j).lift :=
      d.isColimit₂.fac L ⟨j⟩
    refine ⟨⟨d.isColimit₂.desc L, ?_, ?_⟩⟩
    · apply d.isColimit₁.hom_ext
      intro ⟨j⟩
      change d.cofan₁.inj j ≫ (d.m ≫ d.isColimit₂.desc L) = d.cofan₁.inj j ≫ x
      rw [← Category.assoc, d.hm, Category.assoc, hL]
      exact (ss j).fac_left
    · apply d.isColimit₂.hom_ext
      intro ⟨j⟩
      change d.cofan₂.inj j ≫ (d.isColimit₂.desc L ≫ p) = d.cofan₂.inj j ≫ y
      rw [← Category.assoc, hL]
      exact (ss j).fac_right
  exact d.isPushout.hasLiftingProperty p

lemma mono_lift {A B X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι p)
    (i : A ⟶ B) [Mono i] : HasLiftingProperty i p := by
  let W := (MorphismProperty.ofHoms (fun _ : Unit => p)).llp
  apply (MorphismProperty.llp_ofHoms_iff_hasLiftingProperty Unit i p).mp
  change W i
  apply MorphismProperty.transfiniteCompositionsOfShape_le W ℕ
  let c := SSet.relativeCellComplexOfMono i
  refine ⟨⟨c.toTransfiniteCompositionOfShape, ?_⟩⟩
  intro j hj
  apply (MorphismProperty.llp_ofHoms_iff_hasLiftingProperty Unit _ p).mpr
  exact attach_lift p (c.attachCells j hj) (fun _ => h j)

end ExitProof

namespace ExitProof

def double (A : SSet.{u}) : SSet.{u} where
  obj n := Sum (A.obj n) (A.obj n)
  map f := ↾Sum.map (A.map f) (A.map f)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x <;> simp [Functor.map_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    rw [Functor.map_comp]
    cases x <;> rfl

def addMaps {A B : SSet.{u}} (f g : A ⟶ B) : double A ⟶ B where
  app n := ↾Sum.elim (f.app n) (g.app n)
  naturality n m k := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | inl x => exact NatTrans.naturality_apply f k x
    | inr x => exact NatTrans.naturality_apply g k x

def injectLeft (A : SSet.{u}) : A ⟶ double A where
  app _ := ↾Sum.inl
  naturality _ _ _ := rfl

def injectRight (A : SSet.{u}) : A ⟶ double A where
  app _ := ↾Sum.inr
  naturality _ _ _ := rfl

def firstFactor (A I : SSet.{u}) : A ⊗ I ⟶ A where
  app _ := ↾Prod.fst
  naturality _ _ _ := rfl

lemma ends_distinct (n : SimplexCategoryᵒᵖ) :
    ((SSet.unitHomEquiv _).symm SSet.coherentIso.x₀.{u}).app n PUnit.unit ≠
    ((SSet.unitHomEquiv _).symm SSet.coherentIso.x₁.{u}).app n PUnit.unit := by
  intro h
  let k : ⦋0⦌ ⟶ n.unop := SimplexCategory.Hom.mk (OrderHom.const _ 0)
  have he := congrArg (fun z => SSet.coherentIso.map k.op z) h
  rw [← NatTrans.naturality_apply ((SSet.unitHomEquiv _).symm SSet.coherentIso.x₀) k.op,
    ← NatTrans.naturality_apply ((SSet.unitHomEquiv _).symm SSet.coherentIso.x₁) k.op] at he
  change SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm SSet.coherentIso.x₀) =
    SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm SSet.coherentIso.x₁) at he
  simp only [Equiv.apply_symm_apply] at he
  have hh := congrArg (fun x => x.obj (0 : Fin 1)) he
  change WalkingIso.zero = WalkingIso.one at hh
  contradiction

lemma mono_ends (A : SSet.{u}) : Mono (addMaps (endpoint A SSet.coherentIso.x₀)
    (endpoint A SSet.coherentIso.x₁)) := by
  letI : ∀ n, Mono ((addMaps (endpoint A SSet.coherentIso.x₀) (endpoint A SSet.coherentIso.x₁)).app n) := by
    intro n
    apply (mono_iff_injective _).mpr
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · exact (ends_distinct n (congrArg Prod.snd h)).elim
    · exact (ends_distinct n (congrArg Prod.snd h).symm).elim
    · exact congrArg Sum.inr (congrArg Prod.fst h)
  exact NatTrans.mono_of_mono_app _

lemma equivalence_of_lifts {A B : SSet.{u}} (p : A ⟶ B) [B.Quasicategory]
    (hp : ∀ {C D : SSet.{u}} (i : C ⟶ D) [Mono i], HasLiftingProperty i p) :
    CategoricalEquivalence p := by
  have ha : A.Quasicategory := by
    constructor
    intro n i f hi hj
    obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling (S := B) hi hj (f ≫ p)
    have sq : CommSq f (SSet.horn (n+2) i).ι p g := ⟨hg⟩
    letI := hp (SSet.horn (n+2) i).ι
    exact ⟨sq.lift, sq.fac_left.symm⟩
  let Z : B.Subcomplex := ⊥
  let f : Z.toSSet ⟶ A :=
    { app n := ↾fun x => False.elim x.property
      naturality n m k := by apply ConcreteCategory.hom_ext; intro x; exact False.elim x.property }
  have sq : CommSq f Z.ι p (𝟙 B) := by
    constructor
    apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim x.property
  letI := hp Z.ι
  let q := sq.lift
  have qp : q ≫ p = 𝟙 B := sq.fac_right
  let e := addMaps (endpoint A SSet.coherentIso.x₀) (endpoint A SSet.coherentIso.x₁)
  let d := addMaps (p ≫ q) (𝟙 A)
  have ss : CommSq d e p (firstFactor A SSet.coherentIso ≫ p) := by
    constructor
    apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | inl x =>
      change ((p ≫ q) ≫ p).app j x = p.app j x
      rw [Category.assoc, qp, Category.comp_id]
    | inr x => rfl
  letI : Mono e := mono_ends A
  letI := hp e
  have hl := ss.fac_left
  refine ⟨ha, inferInstance, q, ss.lift, firstFactor B SSet.coherentIso, ?_, ?_, ?_, rfl⟩
  · have hh := congrArg (fun f => injectLeft A ≫ f) hl
    rw [← Category.assoc] at hh
    exact hh
  · have hh := congrArg (fun f => injectRight A ≫ f) hl
    rw [← Category.assoc] at hh
    exact hh
  · exact qp.symm

end ExitProof

theorem OMA.solution : type_of% @OMA.S_mo_437679.main := by
  intro X _ _ _ _ h
  refine ⟨exitProjection X, ExitProof.equivalence_of_lifts (exitProjection X) ?_⟩
  intro C D i _
  exact ExitProof.mono_lift (exitProjection X) (ExitProof.boundary_lift h) i
