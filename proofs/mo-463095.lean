import OMAStatements.S_mo_463095
import Mathlib.Logic.Relation

namespace OMA.S_mo_463095.Proof

private abbrev meet {X : Type} [TopologicalSpace X] (A B : OpenSet X) : OpenSet X :=
  ⟨A.1 ∩ B.1, A.2.inter B.2⟩

private abbrev join {X : Type} [TopologicalSpace X] (A B : OpenSet X) : OpenSet X :=
  ⟨A.1 ∪ B.1, A.2.union B.2⟩

private lemma germEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (G : Presheaf Y) (U : OpenSet X) :
    Equivalence (invGermRel f G U) where
  refl a := ⟨a.V, a.hsub, Set.Subset.rfl, Set.Subset.rfl, rfl⟩
  symm := fun ⟨W, hW, h₁, h₂, h⟩ => ⟨W, hW, h₂, h₁, h.symm⟩
  trans := by
    rintro a b c ⟨W₁, hW₁, ha, hb₁, e₁⟩ ⟨W₂, hW₂, hb₂, hc, e₂⟩
    let W := meet W₁ W₂
    have l : W.1 ⊆ W₁.1 := Set.inter_subset_left
    have r : W.1 ⊆ W₂.1 := Set.inter_subset_right
    refine ⟨W, Set.subset_inter hW₁ hW₂, l.trans ha, r.trans hc, ?_⟩
    calc
      _ = G.res (U := W₁) (V := W) l (G.res ha a.sec) :=
        (G.res_comp (W := W) l ha a.sec).symm
      _ = G.res (U := W₁) (V := W) l (G.res hb₁ b.sec) := by rw [e₁]
      _ = G.res (U := W₂) (V := W) r (G.res hb₂ b.sec) := by
        rw [G.res_comp, G.res_comp]
      _ = G.res (U := W₂) (V := W) r (G.res hc c.sec) := by rw [e₂]
      _ = _ := G.res_comp (W := W) r hc c.sec

private lemma germExact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {G : Presheaf Y} {U : OpenSet X} {a b : InvGerm f G U}
    (h : Quot.mk (invGermRel f G U) a = Quot.mk (invGermRel f G U) b) :
    invGermRel f G U a b :=
  (germEquiv f G U).eqvGen_iff.mp (Quot.eqvGen_exact h)

private lemma evalBijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (G : Presheaf Y) (ho : IsOpenMap f) (U : OpenSet X) :
    Function.Bijective (openMapColimitEval f G ho U) := by
  refine ⟨fun x y hxy => ?_, fun s => ?_⟩
  · refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b h => ?_)) hxy
    exact Quot.sound ⟨⟨f '' U.1, ho U.1 U.2⟩, Set.Subset.rfl, a.hsub, b.hsub, h⟩
  · refine ⟨Quot.mk _ ⟨⟨f '' U.1, ho U.1 U.2⟩, Set.Subset.rfl, s⟩, ?_⟩
    exact G.res_id _ s

private lemma evalRes {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (G : Presheaf Y) (ho : IsOpenMap f) {U V : OpenSet X}
    (h : V.1 ⊆ U.1) (s : (inverseImagePresheaf f G).obj U) :
    openMapColimitEval f G ho V ((inverseImagePresheaf f G).res h s) =
      G.res (Set.image_mono h) (openMapColimitEval f G ho U s) := by
  refine Quot.inductionOn s fun a => ?_
  exact (G.res_comp (Set.image_mono h) a.hsub a.sec).symm

private lemma openEmbeddingSheaf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (G : Presheaf Y) (ho : IsOpenMap f) (hi : Function.Injective f)
    (hG : IsSheaf G) : IsSheaf (inverseImagePresheaf f G) := by
  intro U ι Us hcov
  let V : OpenSet Y := ⟨f '' U.1, ho U.1 U.2⟩
  let Vs : ι → OpenSet Y := fun i => ⟨f '' (Us i).1, ho (Us i).1 (Us i).2⟩
  have hc : V.1 = ⋃ i, (Vs i).1 := by
    change f '' U.1 = ⋃ i, f '' (Us i).1
    rw [hcov, Set.image_iUnion]
  obtain ⟨hloc, hglue⟩ := hG V ι Vs hc
  refine ⟨fun s t hst => ?_, fun fam hcompat => ?_⟩
  · apply (evalBijective f G ho U).1
    apply hloc
    intro i
    have e := congrArg (openMapColimitEval f G ho (Us i)) (hst i)
    rw [evalRes, evalRes] at e
    exact e
  · let gs : ∀ i, G.obj (Vs i) := fun i => openMapColimitEval f G ho (Us i) (fam i)
    have hcgs : ∀ i j,
        G.res (U := Vs i) (V := meet (Vs i) (Vs j)) Set.inter_subset_left (gs i) =
        G.res (U := Vs j) (V := meet (Vs i) (Vs j)) Set.inter_subset_right (gs j) := by
      intro i j
      let A := meet (Us i) (Us j)
      let B : OpenSet Y := ⟨f '' A.1, ho A.1 A.2⟩
      have hsub : (meet (Vs i) (Vs j)).1 ⊆ B.1 := (Set.image_inter hi).ge
      have e := congrArg (openMapColimitEval f G ho A) (hcompat i j)
      rw [evalRes f G ho (U := Us i) (V := A) Set.inter_subset_left (fam i),
        evalRes f G ho (U := Us j) (V := A) Set.inter_subset_right (fam j)] at e
      have e' := congrArg (G.res (U := B) (V := meet (Vs i) (Vs j)) hsub) e
      simpa only [G.res_comp] using e'
    obtain ⟨g, hg⟩ := hglue gs hcgs
    obtain ⟨s, hs⟩ := (evalBijective f G ho U).2 g
    refine ⟨s, fun i => ?_⟩
    apply (evalBijective f G ho (Us i)).1
    rw [evalRes, hs]
    exact hg i

private lemma binaryGlue {X : Type} [TopologicalSpace X] {G : Presheaf X}
    (hG : IsSheaf G) (A B : OpenSet X) (s : G.obj A) (t : G.obj B)
    (e : G.res (V := meet A B) Set.inter_subset_left s =
      G.res (V := meet A B) Set.inter_subset_right t) :
    ∃ u : G.obj (join A B),
      G.res (V := A) Set.subset_union_left u = s ∧
      G.res (V := B) Set.subset_union_right u = t := by
  let Vs : Bool → OpenSet X := Bool.rec A B
  let fam (b : Bool) : G.obj (Vs b) :=
    Bool.rec (motive := fun k => G.obj (Vs k)) s t b
  have hcov : (join A B).1 = ⋃ b, (Vs b).1 := by
    ext x
    simp [join, Vs, Bool.exists_bool]
  have hcompat : ∀ i j,
      G.res (V := meet (Vs i) (Vs j)) Set.inter_subset_left (fam i) =
      G.res (V := meet (Vs i) (Vs j)) Set.inter_subset_right (fam j) := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact e
    · have h : (meet B A).1 ⊆ (meet A B).1 := fun _ hx => ⟨hx.2, hx.1⟩
      have e' := congrArg (G.res (U := meet A B) (V := meet B A) h) e.symm
      simpa only [G.res_comp] using e'
    · rfl
  obtain ⟨u, hu⟩ := (hG (join A B) Bool Vs hcov).2 fam hcompat
  exact ⟨u, hu false, hu true⟩

private def functions (Y : Type) [TopologicalSpace Y] : Presheaf Y where
  obj V := V.1 → Bool
  res h s x := s ⟨x.1, h x.2⟩
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

private lemma functionsSheaf (Y : Type) [TopologicalSpace Y] : IsSheaf (functions Y) := by
  intro U ι Us hcov
  refine ⟨fun s t h => ?_, fun fam hcompat => ?_⟩
  · funext ⟨x, hx⟩
    have hxU : x ∈ ⋃ i, (Us i).1 := hcov ▸ hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxU
    exact congrArg (fun g => g ⟨x, hi⟩) (h i)
  · refine ⟨fun ⟨x, hx⟩ => ?_, fun i => ?_⟩
    · have hxU : x ∈ ⋃ i, (Us i).1 := hcov ▸ hx
      exact fam (Classical.choose (Set.mem_iUnion.mp hxU))
        ⟨x, Classical.choose_spec (Set.mem_iUnion.mp hxU)⟩
    · funext ⟨x, hi⟩
      have hxU : x ∈ ⋃ j, (Us j).1 := Set.mem_iUnion.mpr ⟨i, hi⟩
      have hex := Set.mem_iUnion.mp hxU
      exact congrArg (fun g => g ⟨x, ⟨Classical.choose_spec hex, hi⟩⟩)
        (hcompat (Classical.choose hex) i)

private lemma singletonObstruction {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (a b : X) (hne : a ≠ b) (ha : IsOpen ({a} : Set X))
    (hb : IsOpen ({b} : Set X)) (y : Y)
    (hya : ∀ W : OpenSet Y, f a ∈ W.1 → y ∈ W.1)
    (hyb : ∀ W : OpenSet Y, f b ∈ W.1 → y ∈ W.1) :
    ¬ IsSheaf (inverseImagePresheaf f (functions Y)) := by
  intro h
  let A : OpenSet X := ⟨{a}, ha⟩
  let B : OpenSet X := ⟨{b}, hb⟩
  let V : OpenSet Y := ⟨Set.univ, isOpen_univ⟩
  let p : InvGerm f (functions Y) A := ⟨V, Set.subset_univ _, fun _ => false⟩
  let q : InvGerm f (functions Y) B := ⟨V, Set.subset_univ _, fun _ => true⟩
  have e : (inverseImagePresheaf f (functions Y)).res (V := meet A B)
        Set.inter_subset_left (Quot.mk _ p) =
      (inverseImagePresheaf f (functions Y)).res (V := meet A B)
        Set.inter_subset_right (Quot.mk _ q) := by
    apply Quot.sound
    refine ⟨⟨∅, isOpen_empty⟩, ?_, Set.empty_subset _, Set.empty_subset _, ?_⟩
    · rintro _ ⟨x, hx, _⟩
      change x = a ∧ x = b at hx
      exact (hne (hx.1.symm.trans hx.2)).elim
    · funext ⟨_, hx⟩
      exact hx.elim
  obtain ⟨s, hs, ht⟩ := binaryGlue h A B (Quot.mk _ p) (Quot.mk _ q) e
  revert hs ht
  refine Quot.inductionOn s (fun g hs ht => ?_)
  obtain ⟨W₁, hW₁, h₁, _, e₁⟩ := germExact hs
  obtain ⟨W₂, hW₂, h₂, _, e₂⟩ := germExact ht
  have hy₁ := hya W₁ (hW₁ ⟨a, rfl, rfl⟩)
  have hy₂ := hyb W₂ (hW₂ ⟨b, rfl, rfl⟩)
  have c₁ : g.sec ⟨y, h₁ hy₁⟩ = false := congrArg (fun k => k ⟨y, hy₁⟩) e₁
  have c₂ : g.sec ⟨y, h₂ hy₂⟩ = true := congrArg (fun k => k ⟨y, hy₂⟩) e₂
  cases c₁.symm.trans c₂

private lemma discreteExample [TopologicalSpace Bool] [TopologicalSpace Unit]
    (hBool : ∀ s : Set Bool, IsOpen s) (hUnit : ∀ s : Set Unit, IsOpen s) :
    let f : Bool → Unit := fun _ => ()
    Continuous f ∧ IsOpenMap f ∧
      ∃ G : Presheaf Unit, IsSheaf G ∧ ¬ IsSheaf (inverseImagePresheaf f G) := by
  intro f
  exact ⟨continuous_def.mpr fun _ _ => hBool _, fun _ _ => hUnit _,
    functions Unit, functionsSheaf Unit,
    singletonObstruction f false true (by decide) (hBool _) (hBool _) ()
      (fun _ h => h) (fun _ h => h)⟩

private lemma closedExample :
    ∃ (t : TopologicalSpace (Fin 3)),
      (∀ s : Set (Fin 3), @IsOpen _ t s ↔ s = ∅ ∨ (0 : Fin 3) ∈ s) ∧
      @IsClosed _ t {x : Fin 3 | x ≠ 0} ∧
      letI : TopologicalSpace (Fin 3) := t
      ∃ G : Presheaf (Fin 3), IsSheaf G ∧
        ¬ IsSheaf (inverseImagePresheaf (Subtype.val : {x : Fin 3 // x ≠ 0} → Fin 3) G) := by
  let t : TopologicalSpace (Fin 3) :=
    { IsOpen := fun s => s = ∅ ∨ (0 : Fin 3) ∈ s
      isOpen_univ := Or.inr (Set.mem_univ 0)
      isOpen_inter := fun s u hs hu => by
        rcases hs with rfl | hs
        · exact Or.inl (Set.empty_inter u)
        · rcases hu with rfl | hu
          · exact Or.inl (Set.inter_empty s)
          · exact Or.inr ⟨hs, hu⟩
      isOpen_sUnion := fun S hS => by
        by_cases h : ⋃₀ S = ∅
        · exact Or.inl h
        · obtain ⟨x, s, hs, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
          rcases hS s hs with rfl | h₀
          · exact hx.elim
          · exact Or.inr ⟨s, hs, h₀⟩ }
  refine ⟨t, fun _ => Iff.rfl, ?_, ?_⟩
  · exact ⟨Or.inr (by simp)⟩
  · let _ : TopologicalSpace (Fin 3) := t
    let X := {x : Fin 3 // x ≠ 0}
    let a : X := ⟨1, by decide⟩
    let b : X := ⟨2, by decide⟩
    have hne : a ≠ b := fun e => (by decide : (1 : Fin 3) ≠ 2) (congrArg Subtype.val e)
    have hopen (p : X) : IsOpen ({p} : Set X) := by
      rw [isOpen_induced_iff]
      refine ⟨{0, p.val}, Or.inr (by simp), ?_⟩
      ext x
      change x.val ∈ ({0, p.val} : Set (Fin 3)) ↔ x ∈ ({p} : Set X)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_iff_right x.property]
      exact Subtype.ext_iff.symm
    have hzero (z : Fin 3) (W : OpenSet (Fin 3)) (hz : z ∈ W.1) :
        (0 : Fin 3) ∈ W.1 := by
      rcases (show W.1 = ∅ ∨ (0 : Fin 3) ∈ W.1 from W.2) with he | hm
      · rw [he] at hz
        exact hz.elim
      · exact hm
    exact ⟨functions (Fin 3), functionsSheaf (Fin 3),
      singletonObstruction (Subtype.val : X → Fin 3) a b hne (hopen a) (hopen b) 0
        (hzero a.val) (hzero b.val)⟩

private lemma separatingGlue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (G : Presheaf Y) (A B : OpenSet X) (hG : IsSheaf G)
    (hsep : ∀ W : OpenSet Y, f '' (meet A B).1 ⊆ W.1 →
      ∃ C D : OpenSet Y, f '' A.1 ⊆ C.1 ∧ f '' B.1 ⊆ D.1 ∧ (meet C D).1 ⊆ W.1)
    (s : (inverseImagePresheaf f G).obj A) (t : (inverseImagePresheaf f G).obj B)
    (e : (inverseImagePresheaf f G).res (V := meet A B) Set.inter_subset_left s =
      (inverseImagePresheaf f G).res (V := meet A B) Set.inter_subset_right t) :
    ∃ u : (inverseImagePresheaf f G).obj (join A B),
      (inverseImagePresheaf f G).res (V := A) Set.subset_union_left u = s ∧
      (inverseImagePresheaf f G).res (V := B) Set.subset_union_right u = t := by
  refine Quot.inductionOn s (fun a => Quot.inductionOn t (fun b h => ?_)) e
  obtain ⟨W, hW, h₁, h₂, hw⟩ := germExact h
  obtain ⟨C, D, hC, hD, hCD⟩ := hsep W hW
  let C' := meet a.V C
  let D' := meet b.V D
  have hsub : (meet C' D').1 ⊆ W.1 := fun _ hx => hCD ⟨hx.1.2, hx.2.2⟩
  let c : G.obj C' := G.res Set.inter_subset_left a.sec
  let d : G.obj D' := G.res Set.inter_subset_left b.sec
  have hcompat : G.res (V := meet C' D') Set.inter_subset_left c =
      G.res (V := meet C' D') Set.inter_subset_right d := by
    have e' := congrArg (G.res (U := W) (V := meet C' D') hsub) hw
    dsimp [c, d]
    rw [G.res_comp, G.res_comp]
    simpa only [G.res_comp] using e'
  obtain ⟨v, hvc, hvd⟩ := binaryGlue hG C' D' c d hcompat
  have hA : f '' A.1 ⊆ C'.1 := Set.subset_inter a.hsub hC
  have hB : f '' B.1 ⊆ D'.1 := Set.subset_inter b.hsub hD
  have hv : f '' (join A B).1 ⊆ (join C' D').1 := by
    change f '' (A.1 ∪ B.1) ⊆ C'.1 ∪ D'.1
    rw [Set.image_union]
    exact Set.union_subset (hA.trans Set.subset_union_left) (hB.trans Set.subset_union_right)
  refine ⟨Quot.mk _ ⟨join C' D', hv, v⟩, ?_, ?_⟩
  · exact Quot.sound ⟨C', hA, Set.subset_union_left, Set.inter_subset_left, hvc⟩
  · exact Quot.sound ⟨D', hB, Set.subset_union_right, Set.inter_subset_left, hvd⟩

end OMA.S_mo_463095.Proof

theorem OMA.solution : type_of% @OMA.S_mo_463095.main := by
  open OMA.S_mo_463095.Proof in
  exact ⟨fun f G _ ho hi hG => ⟨evalBijective f G ho, openEmbeddingSheaf f G ho hi hG⟩,
    fun hBool hUnit => discreteExample hBool hUnit,
    closedExample,
    fun f G A B hG hsep s t e => separatingGlue f G A B hG hsep s t e⟩
