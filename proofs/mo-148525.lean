import OMAStatements.S_mo_148525
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open OMA.S_mo_148525

namespace OMA.Mo148525

noncomputable section

variable {C : Type} [SmallCategory C] {F G : C ⥤ C}

-- Representatives at a common stage compose there, and shifting preserves the resulting class.
private theorem shiftBy_id (d a : ℕ) (x : C) :
    shiftBy F (a := a) (b := a) d (𝟙 (iterObj F a x)) = 𝟙 _ := by
  induction d with
  | zero => rfl
  | succ d ih => dsimp [shiftBy]; rw [ih, F.map_id]; rfl

private theorem shiftBy_comp (d : ℕ) {a b c : ℕ} {x y z : C}
    (f : iterObj F a x ⟶ iterObj F b y) (g : iterObj F b y ⟶ iterObj F c z) :
    shiftBy F d (f ≫ g) = shiftBy F d f ≫ shiftBy F d g := by
  induction d with
  | zero => rfl
  | succ d ih => dsimp [shiftBy]; rw [ih, F.map_comp]; rfl

private theorem shiftBy_eqToHom (d : ℕ) {a b : ℕ} (h : a = b) (x : C) :
    shiftBy F d (eqToHom (congrArg (fun t => iterObj F t x) h)) =
      eqToHom (congrArg (fun t => iterObj F t x) (congrArg (· + d) h)) := by
  subst h
  exact shiftBy_id _ _ _

private theorem shiftBy_cast {a b d e : ℕ} (h : d = e) {x y : C}
    (f : iterObj F a x ⟶ iterObj F b y) :
    shiftBy F d f = eqToHom (congrArg (fun t => iterObj F t x) (congrArg (a + ·) h)) ≫
      shiftBy F e f ≫ eqToHom (congrArg (fun t => iterObj F t y) (congrArg (b + ·) h.symm)) := by
  subst h
  simp

private theorem shiftBy_add (d e : ℕ) {a b : ℕ} {x y : C}
    (f : iterObj F a x ⟶ iterObj F b y) :
    shiftBy F e (shiftBy F d f) =
      eqToHom (congrArg (fun t => iterObj F t x) (Nat.add_assoc a d e)) ≫
        shiftBy F (d + e) f ≫
        eqToHom (congrArg (fun t => iterObj F t y) (Nat.add_assoc b d e).symm) := by
  induction e with
  | zero => simp [shiftBy]
  | succ e ih =>
    dsimp [shiftBy]
    rw [ih, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
    rfl

private theorem shift_refl {n m k : ℕ} (hn : n ≤ k) (hm : m ≤ k) {x y : C}
    (f : iterObj F (k - n) x ⟶ iterObj F (k - m) y) :
    shiftHom F hn hm le_rfl f = f := by
  dsimp [shiftHom]
  rw [shiftBy_cast (Nat.sub_self k)]
  simp [shiftBy]

private theorem shift_trans {n m i j k : ℕ} (hn : n ≤ i) (hm : m ≤ i)
    (hij : i ≤ j) (hjk : j ≤ k) {x y : C}
    (f : iterObj F (i - n) x ⟶ iterObj F (i - m) y) :
    shiftHom F (hn.trans hij) (hm.trans hij) hjk (shiftHom F hn hm hij f) =
      shiftHom F hn hm (hij.trans hjk) f := by
  dsimp [shiftHom]
  rw [shiftBy_comp, shiftBy_comp, shiftBy_eqToHom, shiftBy_eqToHom, shiftBy_add,
    shiftBy_cast (show (j - i) + (k - j) = k - i by omega)]
  all_goals first | omega | simp only [eqToHom_trans_assoc, Category.assoc, eqToHom_trans]

private theorem shift_id {n i j : ℕ} (hn : n ≤ i) (hij : i ≤ j) (x : C) :
    shiftHom F hn hn hij (𝟙 (iterObj F (i - n) x)) = 𝟙 _ := by
  dsimp [shiftHom]
  rw [shiftBy_id]
  simp

private theorem shift_comp {n m l i j : ℕ} (hn : n ≤ i) (hm : m ≤ i) (hl : l ≤ i)
    (hij : i ≤ j) {x y z : C} (f : iterObj F (i - n) x ⟶ iterObj F (i - m) y)
    (g : iterObj F (i - m) y ⟶ iterObj F (i - l) z) :
    shiftHom F hn hl hij (f ≫ g) = shiftHom F hn hm hij f ≫ shiftHom F hm hl hij g := by
  dsimp [shiftHom]
  rw [shiftBy_comp]
  simp

private abbrev stage (F : C ⥤ C) (n : ℕ) (x : C) : Telescope C F := ⟨n, x⟩

private abbrev atLevel (a : Telescope C F) (k : ℕ) : C := iterObj F (k - a.level) a.obj

private def atHom {a b : Telescope C F} {k : ℕ} (ha : a.level ≤ k) (hb : b.level ≤ k)
    (f : atLevel a k ⟶ atLevel b k) : a ⟶ b :=
  Quotient.mk _ ⟨k, ha, hb, f⟩

private theorem atHom_shift {a b : Telescope C F} {k l : ℕ}
    (ha : a.level ≤ k) (hb : b.level ≤ k) (h : k ≤ l) (f : atLevel a k ⟶ atLevel b k) :
    atHom (ha.trans h) (hb.trans h) (shiftHom F ha hb h f) = atHom ha hb f := by
  apply Quotient.sound
  exact ⟨l, le_rfl, h, shift_refl _ _ _⟩

private theorem atHom_eq {a b : Telescope C F} {k : ℕ} {ha : a.level ≤ k} {hb : b.level ≤ k}
    {f g : atLevel a k ⟶ atLevel b k} (h : atHom ha hb f = atHom ha hb g) :
    ∃ (l : ℕ) (hl : k ≤ l), shiftHom F ha hb hl f = shiftHom F ha hb hl g := by
  obtain ⟨l, h₁, _, he⟩ := Quotient.exact h
  exact ⟨l, h₁, he⟩

private theorem atHom_comp {a b c : Telescope C F} {k : ℕ}
    (ha : a.level ≤ k) (hb : b.level ≤ k) (hc : c.level ≤ k)
    (f : atLevel a k ⟶ atLevel b k) (g : atLevel b k ⟶ atLevel c k) :
    atHom ha hb f ≫ atHom hb hc g = atHom ha hc (f ≫ g) := by
  apply Quotient.sound
  have h : k ≤ max k k := le_max_left _ _
  refine ⟨max k k, le_rfl, h, ?_⟩
  change shiftHom F _ _ le_rfl (shiftHom F ha hb h f ≫ shiftHom F hb hc h g) =
    shiftHom F ha hc h (f ≫ g)
  rw [shift_refl, shift_comp]

private theorem atHom_id {a : Telescope C F} {k : ℕ} (ha : a.level ≤ k) :
    atHom ha ha (𝟙 (atLevel a k)) = 𝟙 a := by
  rw [← shift_id (F := F) le_rfl ha, atHom_shift]
  rfl

private theorem atLevel_self (n : ℕ) (x : C) : atLevel (stage F n x) n = x := by
  change iterObj F (n - n) x = x
  rw [Nat.sub_self]
  rfl

private theorem atLevel_succ {a : Telescope C F} {k : ℕ} (h : a.level ≤ k) :
    atLevel a (k + 1) = F.obj (atLevel a k) := by
  change iterObj F (k + 1 - a.level) a.obj = F.obj (iterObj F (k - a.level) a.obj)
  rw [show k + 1 - a.level = (k - a.level) + 1 by omega]
  rfl

private theorem shift_succ {a b : Telescope C F} {k : ℕ}
    (ha : a.level ≤ k) (hb : b.level ≤ k) (f : atLevel a k ⟶ atLevel b k) :
    shiftHom F ha hb (Nat.le_succ k) f =
      eqToHom (atLevel_succ ha) ≫ F.map f ≫ eqToHom (atLevel_succ hb).symm := by
  dsimp [shiftHom]
  rw [shiftBy_cast (show k + 1 - k = 1 by omega)]
  simp only [shiftBy, Category.assoc, eqToHom_trans_assoc]
  erw [Category.assoc (F.map f), eqToHom_trans]
  rfl

private abbrev incl (F : C ⥤ C) (n : ℕ) : C ⥤ Telescope C F where
  obj := stage F n
  map {x y} f := atHom le_rfl le_rfl
    (eqToHom (atLevel_self n x) ≫ f ≫ eqToHom (atLevel_self n y).symm)
  map_id x := by rw [← atHom_id (k := n) le_rfl]; congr 1; simp
  map_comp f g := by rw [atHom_comp]; congr 1; simp

private def move {a : Telescope C F} {k : ℕ} (ha : a.level ≤ k) :
    a ≅ stage F k (atLevel a k) where
  hom := atHom ha le_rfl (eqToHom (atLevel_self k _).symm)
  inv := atHom le_rfl ha (eqToHom (atLevel_self k _))
  hom_inv_id := by rw [atHom_comp, eqToHom_trans, eqToHom_refl, atHom_id]
  inv_hom_id := by rw [atHom_comp, eqToHom_trans, eqToHom_refl, atHom_id]

private theorem atHom_factor {a b : Telescope C F} {k : ℕ}
    (ha : a.level ≤ k) (hb : b.level ≤ k) (f : atLevel a k ⟶ atLevel b k) :
    atHom ha hb f = (move ha).hom ≫ (incl F k).map f ≫ (move hb).inv := by
  dsimp [move, incl]
  rw [atHom_comp, atHom_comp]
  simp

private theorem atLevel_next (n : ℕ) (x : C) :
    atLevel (stage F n x) (n + 1) = F.obj x :=
  (atLevel_succ (a := stage F n x) le_rfl).trans (congrArg F.obj (atLevel_self n x))

private theorem incl_shift {n : ℕ} {x y : C} (f : x ⟶ y) :
    (incl F n).map f =
      atHom (Nat.le_succ n) (Nat.le_succ n)
        (eqToHom (atLevel_next n x) ≫ F.map f ≫ eqToHom (atLevel_next n y).symm) := by
  dsimp [incl]
  rw [← atHom_shift _ _ (Nat.le_succ n), shift_succ]
  simp [F.map_comp, eqToHom_map, Category.assoc]

private def stepIso (F : C ⥤ C) (n : ℕ) (x : C) :
    stage F n x ≅ stage F (n + 1) (F.obj x) where
  hom := atHom (Nat.le_succ n) le_rfl
    (eqToHom ((atLevel_next n x).trans (atLevel_self (n + 1) _).symm))
  inv := atHom le_rfl (Nat.le_succ n)
    (eqToHom ((atLevel_self (n + 1) _).trans (atLevel_next n x).symm))
  hom_inv_id := by rw [atHom_comp, eqToHom_trans, eqToHom_refl, atHom_id]
  inv_hom_id := by rw [atHom_comp, eqToHom_trans, eqToHom_refl, atHom_id]

private def step (F : C ⥤ C) (n : ℕ) : incl F n ≅ F ⋙ incl F (n + 1) :=
  NatIso.ofComponents (stepIso F n) (by
    intro x y f
    change (incl F n).map f ≫ (stepIso F n y).hom =
      (stepIso F n x).hom ≫ (incl F (n + 1)).map (F.map f)
    rw [incl_shift]
    dsimp [incl, stepIso]
    rw [atHom_comp, atHom_comp]
    simp)

private theorem move_self (n : ℕ) (x : C) :
    (move (a := stage F n x) le_rfl).hom =
      (incl F n).map (eqToHom (atLevel_self n x).symm) := by
  dsimp [move, incl]
  simp

private theorem move_succ {a : Telescope C F} {k : ℕ} (ha : a.level ≤ k) :
    (move ha).hom ≫ (stepIso F k (atLevel a k)).hom ≫
      (incl F (k + 1)).map (eqToHom (atLevel_succ ha).symm) =
        (move (ha.trans (Nat.le_succ k))).hom := by
  dsimp [move, stepIso, incl]
  rw [← atHom_shift ha le_rfl (Nat.le_succ k), shift_succ, atHom_comp, atHom_comp]
  simp [eqToHom_map]

private abbrev Presheaf (C : Type) [SmallCategory C] := Cᵒᵖ ⥤ Type

private abbrev restrict (F : C ⥤ C) (n : ℕ) : Presheaf (Telescope C F) ⥤ Presheaf C :=
  (whiskeringLeft _ _ _).obj (incl F n).op

private abbrev precomp (F : C ⥤ C) : Presheaf C ⥤ Presheaf C :=
  (whiskeringLeft _ _ _).obj F.op

private def restrIso (P : Presheaf (Telescope C F)) (n : ℕ) :
    (precomp F).obj ((restrict F (n + 1)).obj P) ≅ (restrict F n).obj P :=
  isoWhiskerRight (NatIso.op (step F n)) P

private theorem restrIso_naturality {P Q : Presheaf (Telescope C F)} (f : P ⟶ Q) (n : ℕ) :
    (precomp F).map ((restrict F (n + 1)).map f) ≫ (restrIso Q n).hom =
      (restrIso P n).hom ≫ (restrict F n).map f := by
  apply NatTrans.ext
  funext x
  exact (f.naturality ((stepIso F n x.unop).hom.op)).symm

-- Precomposition along the opposite left adjoint is the left Kan extension along the
-- opposite right adjoint.
private def lanIso (adj : F ⊣ G) : G.op.lan (H := Type) ≅ precomp F :=
  (G.op.lanAdjunction Type).leftAdjointUniq (adj.op.whiskerLeft Type)

private def indMapIso (adj : F ⊣ G) :
    indMap G ⋙ Ind.inclusion C ≅ Ind.inclusion C ⋙ precomp F := by
  unfold indMap
  exact (isoWhiskerLeft (ObjectProperty.lift _ (Ind.inclusion C ⋙ G.op.lan) _)
    (isoWhiskerRight (Ind.equivalence C).counitIso (ObjectProperty.ι _))) ≪≫
    isoWhiskerLeft (Ind.inclusion C) (lanIso adj)

-- The three filteredness conditions written in terms of sections of a presheaf.
private structure Flat {D : Type} [SmallCategory D] (P : Presheaf D) : Prop where
  inhabited : ∃ a : D, Nonempty (P.obj (op a))
  join : ∀ {a b : D} (x : P.obj (op a)) (y : P.obj (op b)),
    ∃ (c : D) (z : P.obj (op c)) (f : a ⟶ c) (g : b ⟶ c),
      P.map f.op z = x ∧ P.map g.op z = y
  equalize : ∀ {a b : D} (f g : a ⟶ b) (y : P.obj (op b)),
    P.map f.op y = P.map g.op y →
    ∃ (c : D) (z : P.obj (op c)) (h : b ⟶ c), P.map h.op z = y ∧ f ≫ h = g ≫ h

private theorem flat_iff {D : Type} [SmallCategory D] (P : Presheaf D) :
    Flat P ↔ IsIndObject P := by
  let e := CategoryOfElements.costructuredArrowYonedaEquivalence P
  have he : IsFiltered P.Elementsᵒᵖ ↔ IsIndObject P :=
    ⟨fun h => (isIndObject_iff P).mpr ⟨IsFiltered.of_equivalence e, FinallySmall.mk' e.functor⟩,
      fun h => by
        let := h.isFiltered
        exact IsFiltered.of_equivalence e.symm⟩
  rw [← he]
  constructor
  · intro h
    refine { cocone_objs := ?_, cocone_maps := ?_, nonempty := ?_ }
    · rintro ⟨a, x⟩ ⟨b, y⟩
      obtain ⟨c, z, f, g, hf, hg⟩ := h.join x y
      exact ⟨op ⟨op c, z⟩, ⟨f.op, hf⟩, ⟨g.op, hg⟩, trivial⟩
    · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨f, hf⟩ ⟨g, hg⟩
      obtain ⟨c, z, j, hj, hj'⟩ := h.equalize f.unop g.unop y (hf.trans hg.symm)
      refine ⟨op ⟨op c, z⟩, ⟨j.op, hj⟩, Quiver.Hom.unop_inj (Subtype.ext ?_)⟩
      exact Quiver.Hom.unop_inj hj'
    · obtain ⟨a, ⟨x⟩⟩ := h.inhabited
      exact ⟨op ⟨op a, x⟩⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨⟨a, x⟩⟩ := IsFiltered.nonempty (C := P.Elementsᵒᵖ)
      exact ⟨a.unop, ⟨x⟩⟩
    · intro a b x y
      obtain ⟨⟨c, z⟩, ⟨f, hf⟩, ⟨g, hg⟩, -⟩ :=
        IsFilteredOrEmpty.cocone_objs (op (P.elementsMk (op a) x)) (op (P.elementsMk (op b) y))
      exact ⟨c.unop, z, f.unop, g.unop, hf, hg⟩
    · intro a b f g y heq
      let x : P.Elements := ⟨op a, P.map f.op y⟩
      let yy : P.Elements := ⟨op b, y⟩
      let ff : op x ⟶ op yy := ⟨f.op, rfl⟩
      let gg : op x ⟶ op yy := ⟨g.op, heq.symm⟩
      obtain ⟨⟨c, z⟩, ⟨j, hj⟩, hj'⟩ := IsFilteredOrEmpty.cocone_maps ff gg
      exact ⟨c.unop, z, j.unop, hj, congrArg (fun u => u.unop.val.unop) hj'⟩

private def power (F : C ⥤ C) : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | d + 1 => power F d ⋙ F

private def reversePower (G : C ⥤ C) : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | d + 1 => G ⋙ reversePower G d

private def powerAdj (adj : F ⊣ G) : ∀ d, power F d ⊣ reversePower G d
  | 0 => Adjunction.id
  | d + 1 => (powerAdj adj d).comp adj

private abbrev stageAt (F : C ⥤ C) (n k : ℕ) (h : n ≤ k) : C ⥤ C where
  obj x := atLevel (stage F n x) k
  map {x y} f := shiftHom F le_rfl le_rfl h
    (eqToHom (atLevel_self n x) ≫ f ≫ eqToHom (atLevel_self n y).symm)
  map_id x := by rw [Category.id_comp, eqToHom_trans, eqToHom_refl, shift_id]
  map_comp f g := by rw [← shift_comp _ le_rfl]; simp

private theorem stageAt_map {n k : ℕ} (h : n ≤ k) {x y : C} (f : x ⟶ y) :
    atHom h h ((stageAt F n k h).map f) = (incl F n).map f :=
  atHom_shift _ _ h _

private def stageAtSelf (F : C ⥤ C) (n : ℕ) : stageAt F n n le_rfl ≅ 𝟭 C :=
  NatIso.ofComponents (fun x => eqToIso (atLevel_self n x)) (by
    intro x y f
    dsimp [stageAt]
    rw [shift_refl]
    simp)

private def stageAtSucc {n k : ℕ} (h : n ≤ k) :
    stageAt F n (k + 1) (Nat.le_succ_of_le h) ≅ stageAt F n k h ⋙ F :=
  NatIso.ofComponents (fun _ => eqToIso (atLevel_succ h)) (by
    intro x y f
    dsimp [stageAt]
    rw [← shift_trans le_rfl le_rfl h (Nat.le_succ k),
      shift_succ (a := stage F n x) (b := stage F n y) h h]
    simp)

private def stageAtPower (F : C ⥤ C) {n k : ℕ} (h : n ≤ k) :
    stageAt F n k h ≅ power F (k - n) :=
  Nat.leRec (motive := fun k h => stageAt F n k h ≅ power F (k - n))
    (by simpa only [Nat.sub_self, power] using stageAtSelf F n)
    (fun {k} h ih => by
      rw [show k + 1 - n = (k - n) + 1 by omega]
      exact stageAtSucc h ≪≫ isoWhiskerRight ih F) h

private def stageAtAdj (adj : F ⊣ G) {n k : ℕ} (h : n ≤ k) :
    stageAt F n k h ⊣ reversePower G (k - n) :=
  (powerAdj adj (k - n)).ofNatIsoLeft (stageAtPower F h).symm

private theorem stageAt_shift {n k l : ℕ} (h : n ≤ k) (hkl : k ≤ l) {x y : C} (f : x ⟶ y) :
    shiftHom F h h hkl ((stageAt F n k h).map f) =
      (stageAt F n l (h.trans hkl)).map f := by
  dsimp [stageAt]
  rw [shift_trans]

private theorem commonStage {a b c : Telescope C F} (f : a ⟶ c) (g : b ⟶ c) (i : ℕ) :
    ∃ (k : ℕ) (_ : i ≤ k) (ha : a.level ≤ k) (hb : b.level ≤ k) (hc : c.level ≤ k)
      (u : atLevel a k ⟶ atLevel c k) (v : atLevel b k ⟶ atLevel c k),
      f = atHom ha hc u ∧ g = atHom hb hc v := by
  obtain ⟨p⟩ := f
  obtain ⟨q⟩ := g
  let k := max i (max p.k q.k)
  have hp : p.k ≤ k := by dsimp [k]; omega
  have hq : q.k ≤ k := by dsimp [k]; omega
  refine ⟨k, le_max_left _ _, p.ha.trans hp, q.ha.trans hq, p.hb.trans hp,
    shiftHom F p.ha p.hb hp p.hom, shiftHom F q.ha q.hb hq q.hom, ?_, ?_⟩
  · exact (atHom_shift _ _ _ _).symm
  · exact (atHom_shift _ _ _ _).symm

private theorem pb_comp {D : Type} [SmallCategory D] (P : Presheaf D) {a b c : D}
    (f : a ⟶ b) (g : b ⟶ c) (z : P.obj (op c)) :
    P.map (f ≫ g).op z = P.map f.op (P.map g.op z) := by
  change P.map (g.op ≫ f.op) z = _
  rw [P.map_comp]
  rfl

private theorem pb_iso {D : Type} [SmallCategory D] (P : Presheaf D) {a b : D}
    (e : a ≅ b) (z : P.obj (op a)) :
    P.map e.hom.op (P.map e.inv.op z) = z := by
  rw [← pb_comp, Iso.hom_inv_id]
  simp

private def counitHom (adj : F ⊣ G) {n k : ℕ} {c : Telescope C F} (h : n ≤ k)
    (hc : c.level ≤ k) :
    stage F n ((reversePower G (k - n)).obj (atLevel c k)) ⟶ c :=
  atHom h hc ((stageAtAdj adj h).counit.app _)

private theorem transpose (adj : F ⊣ G) {n k : ℕ} {c : Telescope C F} (h : n ≤ k)
    (hc : c.level ≤ k) {x : C} (u : atLevel (stage F n x) k ⟶ atLevel c k) :
    (incl F n).map ((stageAtAdj adj h).homEquiv x (atLevel c k) u) ≫ counitHom adj h hc =
      atHom h hc u := by
  rw [← stageAt_map h, counitHom, atHom_comp,
    ← Adjunction.homEquiv_counit, Equiv.symm_apply_apply]

-- The iterated counit lets a cone with vertex in a later stage be transposed back to a fixed stage.
private theorem flat_restrict (adj : F ⊣ G) {P : Presheaf (Telescope C F)}
    (hp : Flat P) (n : ℕ) : Flat ((restrict F n).obj P) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, ⟨z⟩⟩ := hp.inhabited
    let j := counitHom adj (le_max_left n c.level) (le_max_right n c.level)
    exact ⟨_, ⟨P.map j.op z⟩⟩
  · intro a b x y
    obtain ⟨c, z, f, g, hf, hg⟩ := hp.join x y
    obtain ⟨k, h, ha, hb, hc, u, v, rfl, rfl⟩ := commonStage f g n
    let j := counitHom adj h hc
    let uu := (stageAtAdj adj h).homEquiv a (atLevel c k) u
    let vv := (stageAtAdj adj h).homEquiv b (atLevel c k) v
    refine ⟨_, P.map j.op z, uu, vv, ?_, ?_⟩
    · change P.map ((incl F n).map uu).op (P.map j.op z) = _
      rwa [← pb_comp, transpose adj h hc u]
    · change P.map ((incl F n).map vv).op (P.map j.op z) = _
      rwa [← pb_comp, transpose adj h hc v]
  · intro a b f g y e
    obtain ⟨c, z, j, hj, hj'⟩ := hp.equalize ((incl F n).map f) ((incl F n).map g) y e
    obtain ⟨k, h, _, _, hc, u, _, rfl, _⟩ := commonStage j j n
    rw [← stageAt_map h f, ← stageAt_map h g, atHom_comp, atHom_comp] at hj'
    obtain ⟨l, hkl, hl⟩ := atHom_eq hj'
    rw [shift_comp h h hc hkl, shift_comp h h hc hkl, stageAt_shift, stageAt_shift] at hl
    let h' := h.trans hkl
    let hc' := hc.trans hkl
    let u' := shiftHom F h hc hkl u
    let v := (stageAtAdj adj h').homEquiv b (atLevel c l) u'
    let j' := counitHom adj h' hc'
    refine ⟨_, P.map j'.op z, v, ?_, ?_⟩
    · change P.map ((incl F n).map v).op (P.map j'.op z) = _
      rwa [← pb_comp, transpose adj h' hc' u', atHom_shift]
    · change (stageAt F n l h').map f ≫ u' = (stageAt F n l h').map g ≫ u' at hl
      exact ((stageAtAdj adj h').homEquiv_naturality_left f u').symm.trans
        ((congrArg ((stageAtAdj adj h').homEquiv a (atLevel c l)) hl).trans
          ((stageAtAdj adj h').homEquiv_naturality_left g u'))

private theorem flat_of_restrict {P : Presheaf (Telescope C F)}
    (hp : ∀ n, Flat ((restrict F n).obj P)) : Flat P := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, ⟨s⟩⟩ := (hp 0).inhabited
    exact ⟨stage F 0 x, ⟨s⟩⟩
  · intro a b x y
    let k := max a.level b.level
    let ha : a.level ≤ k := le_max_left _ _
    let hb : b.level ≤ k := le_max_right _ _
    let x' := P.map (move ha).inv.op x
    let y' := P.map (move hb).inv.op y
    obtain ⟨c, z, f, g, hf, hg⟩ := (hp k).join x' y'
    refine ⟨stage F k c, z, (move ha).hom ≫ (incl F k).map f,
      (move hb).hom ≫ (incl F k).map g, ?_, ?_⟩
    · rw [pb_comp]
      change P.map (move ha).hom.op (((restrict F k).obj P).map f.op z) = x
      rw [hf, pb_iso]
    · rw [pb_comp]
      change P.map (move hb).hom.op (((restrict F k).obj P).map g.op z) = y
      rw [hg, pb_iso]
  · intro a b f g y e
    obtain ⟨k, _, ha, _, hb, u, v, rfl, rfl⟩ := commonStage f g 0
    rw [atHom_factor ha hb u, atHom_factor ha hb v] at e ⊢
    let y' := P.map (move hb).inv.op y
    have e' : ((restrict F k).obj P).map u.op y' = ((restrict F k).obj P).map v.op y' := by
      simp only [pb_comp] at e
      change P.map ((incl F k).map u).op y' = P.map ((incl F k).map v).op y'
      calc
        _ = P.map (move ha).inv.op (P.map (move ha).hom.op
            (P.map ((incl F k).map u).op y')) := (pb_iso P (move ha).symm _).symm
        _ = P.map (move ha).inv.op (P.map (move ha).hom.op
            (P.map ((incl F k).map v).op y')) := congrArg (P.map (move ha).inv.op) e
        _ = _ := pb_iso P (move ha).symm _
    obtain ⟨c, z, h, hh, he⟩ := (hp k).equalize u v y' e'
    refine ⟨stage F k c, z, (move hb).hom ≫ (incl F k).map h, ?_, ?_⟩
    · rw [pb_comp]
      change P.map (move hb).hom.op (((restrict F k).obj P).map h.op z) = y
      rw [hh, pb_iso]
    · simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← (incl F k).map_comp u h, ← (incl F k).map_comp v h, he]

-- A section at a stage is transported to each later stage by the transition isomorphisms.
private structure System (F : C ⥤ C) where
  P : ℕ → Presheaf C
  iso : ∀ n, (precomp F).obj (P (n + 1)) ≅ P n

private def advance (S : System F) {a : Telescope C F} {k : ℕ} (h : a.level ≤ k) :
    (S.P (k + 1)).obj (op (atLevel a (k + 1))) ≅ (S.P k).obj (op (atLevel a k)) :=
  (S.P (k + 1)).mapIso (eqToIso (congrArg op (atLevel_succ h))) ≪≫
    (S.iso k).app (op (atLevel a k))

private theorem advance_natural (S : System F) {a b : Telescope C F} {k : ℕ}
    (ha : a.level ≤ k) (hb : b.level ≤ k) (f : atLevel a k ⟶ atLevel b k) :
    (advance S hb).hom ≫ (S.P k).map f.op =
      (S.P (k + 1)).map (shiftHom F ha hb (Nat.le_succ k) f).op ≫ (advance S ha).hom := by
  change (S.P (k + 1)).map (eqToHom (congrArg op (atLevel_succ hb))) ≫
    (S.iso k).hom.app _ ≫ (S.P k).map f.op =
      (S.P (k + 1)).map _ ≫ ((S.P (k + 1)).map (eqToHom (congrArg op (atLevel_succ ha))) ≫
        (S.iso k).hom.app _)
  have e : (shiftHom F ha hb (Nat.le_succ k) f).op ≫
      eqToHom (congrArg op (atLevel_succ ha)) =
        eqToHom (congrArg op (atLevel_succ hb)) ≫ F.op.map f.op := by
    rw [shift_succ ha hb]
    simp [op_comp, eqToHom_op, Category.assoc]
  rw [← (S.iso k).hom.naturality f.op]
  change _ ≫ (S.P (k + 1)).map (F.op.map f.op) ≫ _ = _
  rw [← (S.P (k + 1)).map_comp_assoc, ← (S.P (k + 1)).map_comp_assoc, e]

private def sectionMove (S : System F) {a : Telescope C F} {k : ℕ} (h : a.level ≤ k) :
    (S.P k).obj (op (atLevel a k)) ≅ (S.P a.level).obj (op a.obj) :=
  Nat.leRec (motive := fun k _ => (S.P k).obj (op (atLevel a k)) ≅
    (S.P a.level).obj (op a.obj))
    ((S.P a.level).mapIso (eqToIso (congrArg op (atLevel_self a.level a.obj))))
    (fun {_} h ih => advance S h ≪≫ ih) h

private theorem sectionMove_self (S : System F) (n : ℕ) (x : C) :
    sectionMove S (a := stage F n x) le_rfl =
      (S.P n).mapIso (eqToIso (congrArg op (atLevel_self n x))) := by
  unfold sectionMove
  rw [Nat.leRec_self]

private theorem sectionMove_succ (S : System F) {a : Telescope C F} {k : ℕ}
    (h : a.level ≤ k) :
    sectionMove S (h.trans (Nat.le_succ k)) = advance S h ≪≫ sectionMove S h := by
  unfold sectionMove
  rw [Nat.leRec_succ _ _ h]

private def descend (S : System F) {a b : Telescope C F} {k : ℕ}
    (ha : a.level ≤ k) (hb : b.level ≤ k) (f : atLevel a k ⟶ atLevel b k) :
    (S.P b.level).obj (op b.obj) ⟶ (S.P a.level).obj (op a.obj) :=
  (sectionMove S hb).inv ≫ (S.P k).map f.op ≫ (sectionMove S ha).hom

private theorem descend_succ (S : System F) {a b : Telescope C F} {k : ℕ}
    (ha : a.level ≤ k) (hb : b.level ≤ k) (f : atLevel a k ⟶ atLevel b k) :
    descend S (ha.trans (Nat.le_succ k)) (hb.trans (Nat.le_succ k))
      (shiftHom F ha hb (Nat.le_succ k) f) = descend S ha hb f := by
  unfold descend
  rw [sectionMove_succ S ha, sectionMove_succ S hb]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
  rw [← reassoc_of% (advance_natural S ha hb f), Iso.inv_hom_id_assoc]

private theorem descend_shift (S : System F) {a b : Telescope C F} {k l : ℕ}
    (ha : a.level ≤ k) (hb : b.level ≤ k) (hkl : k ≤ l) (f : atLevel a k ⟶ atLevel b k) :
    descend S (ha.trans hkl) (hb.trans hkl) (shiftHom F ha hb hkl f) = descend S ha hb f := by
  induction l, hkl using Nat.le_induction with
  | base => rw [shift_refl]
  | succ l hl ih =>
    rw [← shift_trans ha hb hl (Nat.le_succ l), descend_succ S (ha.trans hl) (hb.trans hl), ih]

private theorem descend_id (S : System F) {a : Telescope C F} {k : ℕ} (h : a.level ≤ k) :
    descend S h h (𝟙 (atLevel a k)) = 𝟙 _ := by
  simp [descend]

private theorem descend_comp (S : System F) {a b c : Telescope C F} {k : ℕ}
    (ha : a.level ≤ k) (hb : b.level ≤ k) (hc : c.level ≤ k)
    (f : atLevel a k ⟶ atLevel b k) (g : atLevel b k ⟶ atLevel c k) :
    descend S ha hc (f ≫ g) = descend S hb hc g ≫ descend S ha hb f := by
  simp [descend, op_comp, Category.assoc]

private def glued (S : System F) : Presheaf (Telescope C F) where
  obj a := (S.P a.unop.level).obj (op a.unop.obj)
  map {a b} f := Quotient.lift (s := telescopeSetoid F b.unop a.unop) (fun p =>
    descend S p.ha p.hb p.hom) (fun p q ⟨k, hp, hq, e⟩ => by
      rw [← descend_shift S p.ha p.hb hp, e, descend_shift S q.ha q.hb hq]) f.unop
  map_id a := by
    change descend S _ _ (𝟙 (atLevel a.unop a.unop.level)) = _
    apply descend_id
  map_comp {a b c} f g := by
    obtain ⟨⟨p⟩⟩ := f
    obtain ⟨⟨q⟩⟩ := g
    change descend S (q.ha.trans (le_max_left q.k p.k)) (p.hb.trans (le_max_right q.k p.k))
      (shiftHom F q.ha q.hb (le_max_left q.k p.k) q.hom ≫
        shiftHom F p.ha p.hb (le_max_right q.k p.k) p.hom) =
      descend S p.ha p.hb p.hom ≫ descend S q.ha q.hb q.hom
    rw [descend_comp S _ (q.hb.trans (le_max_left q.k p.k)), descend_shift, descend_shift]

private theorem glued_map_incl (S : System F) (n : ℕ) {x y : C} (f : x ⟶ y) :
    (glued S).map ((incl F n).map f).op = (S.P n).map f.op := by
  change descend S (a := stage F n x) (b := stage F n y) le_rfl le_rfl
    (eqToHom (atLevel_self n x) ≫ f ≫ eqToHom (atLevel_self n y).symm) = _
  unfold descend
  rw [sectionMove_self, sectionMove_self]
  simp only [Functor.mapIso_inv, Functor.mapIso_hom, eqToIso.inv, eqToIso.hom, op_comp, eqToHom_op]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp]
  congr 1
  simp [Category.assoc]

private def gluedRestrict (S : System F) (n : ℕ) : (restrict F n).obj (glued S) ≅ S.P n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    change (glued S).map ((incl F n).map f.unop).op ≫ 𝟙 ((S.P n).obj y) =
      𝟙 ((S.P n).obj x) ≫ (S.P n).map f
    erw [Category.comp_id, Category.id_comp]
    exact glued_map_incl S n f.unop)

private theorem glued_map_step (S : System F) (n : ℕ) (x : C) :
    (glued S).map (stepIso F n x).hom.op = (S.iso n).hom.app (op x) := by
  change descend S (a := stage F n x) (b := stage F (n + 1) (F.obj x))
    (Nat.le_succ n) le_rfl (eqToHom ((atLevel_next n x).trans (atLevel_self (n + 1) _).symm)) = _
  unfold descend
  rw [sectionMove_succ S (a := stage F n x) (k := n) le_rfl,
    sectionMove_self, sectionMove_self]
  let e := atLevel_self (F := F) n x
  let i := eqToHom (congrArg op e)
  simp only [advance, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv, eqToIso.hom,
    eqToIso.inv, eqToHom_op, Category.assoc]
  erw [← (S.iso n).hom.naturality i]
  change _ ≫ _ ≫ _ ≫ (S.P (n + 1)).map (F.op.map i) ≫ _ = _
  simp only [← Functor.map_comp_assoc]
  have hi : F.op.map i = eqToHom (congrArg op (congrArg F.obj e)) := by
    exact eqToHom_map F.op _
  rw [hi]
  simp only [eqToHom_trans, eqToHom_refl]
  erw [(S.P (n + 1)).map_id, Category.id_comp]

private abbrev stageApp {P Q : Presheaf (Telescope C F)}
    (t : ∀ n, (restrict F n).obj P ⟶ (restrict F n).obj Q) (a : (Telescope C F)ᵒᵖ) :
    P.obj a ⟶ Q.obj a :=
  (t a.unop.level).app (op a.unop.obj)

-- A compatible family of natural transformations commutes with the stage inclusions and
-- the transition isomorphisms, which generate all telescope arrows.
private def assemble {P Q : Presheaf (Telescope C F)}
    (t : ∀ n, (restrict F n).obj P ⟶ (restrict F n).obj Q)
    (ht : ∀ n, (precomp F).map (t (n + 1)) ≫ (restrIso Q n).hom =
      (restrIso P n).hom ≫ t n) : P ⟶ Q where
  app := stageApp t
  naturality {X Y} f := by
    let Square := fun {a b : Telescope C F} (g : a ⟶ b) =>
      CommSq (P.map g.op) (stageApp t (op b)) (stageApp t (op a)) (Q.map g.op)
    have link : ∀ {a b c : Telescope C F} {f : a ⟶ b} {g : b ⟶ c},
        Square f → Square g → Square (f ≫ g) := by
      intro a b c f g hf hg
      exact (by simpa only [Square, op_comp, Functor.map_comp] using hg.horiz_comp hf)
    have invert : ∀ {a b : Telescope C F} (e : a ≅ b), Square e.hom → Square e.inv := by
      intro a b e h
      exact @CommSq.horiz_inv _ _ _ _ _ _ _ _ (P.mapIso (Iso.op e)) (Q.mapIso (Iso.op e)) h
    have inclSquare (n : ℕ) {a b : C} (g : a ⟶ b) : Square ((incl F n).map g) :=
      ⟨(t n).naturality g.op⟩
    have stepSquare (n : ℕ) (a : C) : Square (stepIso F n a).hom :=
      ⟨(congrArg (fun z => z.app (op a)) (ht n)).symm⟩
    have moveSquare (a : Telescope C F) (k : ℕ) (h : a.level ≤ k) : Square (move h).hom := by
      induction k, h using Nat.le_induction with
      | base =>
        cases a with
        | mk n x =>
          rw [move_self]
          exact inclSquare _ _
      | succ k h ih =>
        rw [← move_succ h]
        exact link ih (link (stepSquare k _) (inclSquare _ _))
    obtain ⟨⟨p⟩⟩ := f
    have h : Square (atHom p.ha p.hb p.hom) := by
      rw [atHom_factor p.ha p.hb p.hom]
      exact link (moveSquare _ _ p.ha) (link (inclSquare _ _) (invert (move p.hb) (moveSquare _ _ p.hb)))
    exact h.w

private abbrev indOf {D : Type} [SmallCategory D] (P : Presheaf D) (h : IsIndObject P) : Ind D :=
  (Ind.equivalence D).inverse.obj ⟨P, h⟩

private theorem map_preimageIso_hom {D : Type} [SmallCategory D] {X Y : Ind D}
    (e : (Ind.inclusion D).obj X ≅ (Ind.inclusion D).obj Y) :
    (Ind.inclusion D).map ((Ind.inclusion.fullyFaithful (C := D)).preimageIso e).hom = e.hom :=
  (Ind.inclusion.fullyFaithful (C := D)).map_preimage e.hom

private abbrev indRestrict (adj : F ⊣ G) (X : Ind (Telescope C F)) (n : ℕ) : Ind C :=
  indOf ((restrict F n).obj ((Ind.inclusion _).obj X))
    ((flat_iff _).1 (flat_restrict adj ((flat_iff _).2 X.isIndObject_inclusion_obj) n))

private abbrev kappa (adj : F ⊣ G) (X : Ind C) :=
  (indMapIso adj).app X

private theorem kappa_natural (adj : F ⊣ G) {X Y : Ind C} (f : X ⟶ Y) :
    (Ind.inclusion C).map ((indMap G).map f) ≫ (kappa adj Y).hom =
      (kappa adj X).hom ≫ (precomp F).map ((Ind.inclusion C).map f) :=
  (indMapIso adj).hom.naturality f

private def limitSystem (adj : F ⊣ G) (X : LimInd C G) : System F where
  P n := (Ind.inclusion C).obj (X.obj n)
  iso n := (kappa adj (X.obj (n + 1))).symm ≪≫ (Ind.inclusion C).mapIso (X.iso n)

private abbrev psCompat (P Q : System F) (a : ∀ n, P.P n ⟶ Q.P n) (n : ℕ) : Prop :=
  (precomp F).map (a (n + 1)) ≫ (Q.iso n).hom = (P.iso n).hom ≫ a n

private theorem compat_iff (adj : F ⊣ G) {X Y : LimInd C G}
    (a : ∀ n, X.obj n ⟶ Y.obj n) (n : ℕ) :
    (indMap G).map (a (n + 1)) ≫ (Y.iso n).hom = (X.iso n).hom ≫ a n ↔
      psCompat (limitSystem adj X) (limitSystem adj Y) (fun n => (Ind.inclusion C).map (a n)) n := by
  let J := Ind.inclusion C
  have h := kappa_natural adj (a (n + 1))
  apply Iff.trans (J.map_injective_iff (f := (indMap G).map (a (n + 1)) ≫ (Y.iso n).hom)
    (g := (X.iso n).hom ≫ a n)).symm
  rw [J.map_comp, J.map_comp]
  change _ ↔ (precomp F).map (J.map (a (n + 1))) ≫
    ((kappa adj (Y.obj (n + 1))).inv ≫ J.map (Y.iso n).hom) =
      ((kappa adj (X.obj (n + 1))).inv ≫ J.map (X.iso n).hom) ≫ J.map (a n)
  rw [← cancel_epi (kappa adj (X.obj (n + 1))).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% h, Iso.hom_inv_id_assoc]

private def comparisonObj (adj : F ⊣ G) (X : Ind (Telescope C F)) : LimInd C G where
  obj := indRestrict adj X
  iso n := (Ind.inclusion.fullyFaithful (C := C)).preimageIso
    (kappa adj (indRestrict adj X (n + 1)) ≪≫ restrIso ((Ind.inclusion _).obj X) n)

private theorem comparison_iso (adj : F ⊣ G) (X : Ind (Telescope C F)) (n : ℕ) :
    (limitSystem adj (comparisonObj adj X)).iso n =
      restrIso ((Ind.inclusion _).obj X) n := by
  apply Iso.ext
  change (kappa adj (indRestrict adj X (n + 1))).inv ≫
    (Ind.inclusion C).map ((comparisonObj adj X).iso n).hom = _
  have h := map_preimageIso_hom
    (X := (indMap G).obj (indRestrict adj X (n + 1))) (Y := indRestrict adj X n)
    (kappa adj (indRestrict adj X (n + 1)) ≪≫ restrIso ((Ind.inclusion _).obj X) n)
  change (Ind.inclusion C).map ((comparisonObj adj X).iso n).hom = _ at h
  erw [h]
  exact Iso.inv_hom_id_assoc _ _

private theorem comparison_compat (adj : F ⊣ G) {X Y : Ind (Telescope C F)}
    (a : ∀ n, (comparisonObj adj X).obj n ⟶ (comparisonObj adj Y).obj n) (n : ℕ) :
    (indMap G).map (a (n + 1)) ≫ ((comparisonObj adj Y).iso n).hom =
      ((comparisonObj adj X).iso n).hom ≫ a n ↔
    (precomp F).map ((Ind.inclusion C).map (a (n + 1))) ≫ (restrIso ((Ind.inclusion _).obj Y) n).hom =
      (restrIso ((Ind.inclusion _).obj X) n).hom ≫ (Ind.inclusion C).map (a n) := by
  rw [compat_iff adj]
  unfold psCompat
  rw [comparison_iso, comparison_iso]
  rfl

private theorem limitHom_ext {X Y : LimInd C G} {f g : X ⟶ Y} (h : ∀ n, f.app n = g.app n) :
    f = g := by
  change LimIndHom G X Y at f g
  cases f
  cases g
  congr
  exact funext h

private def comparisonApp (adj : F ⊣ G) {X Y : Ind (Telescope C F)}
    (f : X ⟶ Y) (n : ℕ) : indRestrict adj X n ⟶ indRestrict adj Y n :=
  (Ind.inclusion C).preimage ((restrict F n).map ((Ind.inclusion _).map f))

private theorem comparisonApp_map (adj : F ⊣ G) {X Y : Ind (Telescope C F)}
    (f : X ⟶ Y) (n : ℕ) :
    (Ind.inclusion C).map (comparisonApp adj f n) =
      (restrict F n).map ((Ind.inclusion _).map f) :=
  (Ind.inclusion C).map_preimage (X := indRestrict adj X n) (Y := indRestrict adj Y n) _

set_option maxHeartbeats 800000 in
private def comparison (adj : F ⊣ G) : Ind (Telescope C F) ⥤ LimInd C G where
  obj := comparisonObj adj
  map {X Y} f :=
    { app := comparisonApp adj f
      naturality := fun n => by
        apply (comparison_compat adj (X := X) (Y := Y) (comparisonApp adj f) n).2
        erw [comparisonApp_map adj f (n + 1), comparisonApp_map adj f n]
        exact restrIso_naturality _ n }
  map_id X := by
    apply limitHom_ext
    intro n
    change comparisonApp adj (𝟙 X) n = 𝟙 (indRestrict adj X n)
    apply (Ind.inclusion C).map_injective
    erw [comparisonApp_map adj (𝟙 X) n, (Ind.inclusion _).map_id,
      (restrict F n).map_id, (Ind.inclusion C).map_id]
    rfl
  map_comp {X Y Z} f g := by
    apply limitHom_ext
    intro n
    change comparisonApp adj (f ≫ g) n = comparisonApp adj f n ≫ comparisonApp adj g n
    apply (Ind.inclusion C).map_injective
    rw [(Ind.inclusion C).map_comp, comparisonApp_map, comparisonApp_map, comparisonApp_map,
      (Ind.inclusion _).map_comp, (restrict F n).map_comp]
    rfl

private theorem comparison_map (adj : F ⊣ G) {X Y : Ind (Telescope C F)} (f : X ⟶ Y) (n : ℕ) :
    (Ind.inclusion C).map (((comparison adj).map f).app n) =
      (restrict F n).map ((Ind.inclusion _).map f) :=
  comparisonApp_map adj f n

private theorem comparison_faithful (adj : F ⊣ G) : (comparison adj).Faithful where
  map_injective {X Y f g} e := by
    apply (Ind.inclusion (Telescope C F)).map_injective
    apply NatTrans.ext
    funext a
    obtain ⟨⟨n, x⟩⟩ := a
    have e' := congrArg (fun z : (comparison adj).obj X ⟶ (comparison adj).obj Y =>
      (Ind.inclusion C).map (z.app n)) e
    rw [comparison_map, comparison_map] at e'
    exact congrArg (fun z => z.app (op x)) e'

private theorem comparison_full (adj : F ⊣ G) : (comparison adj).Full where
  map_surjective {X Y} g := by
    let a (n : ℕ) := (Ind.inclusion C).map (g.app n)
    have h (n : ℕ) := (comparison_compat adj g.app n).1 (g.naturality n)
    let f := (Ind.inclusion (Telescope C F)).preimage (assemble a h)
    refine ⟨f, limitHom_ext fun n => (Ind.inclusion C).map_injective ?_⟩
    rw [comparison_map, (Ind.inclusion (Telescope C F)).map_preimage]
    rfl

private def limitIso {X Y : LimInd C G} (e : ∀ n, X.obj n ≅ Y.obj n)
    (h : ∀ n, (indMap G).map (e (n + 1)).hom ≫ (Y.iso n).hom = (X.iso n).hom ≫ (e n).hom) :
    X ≅ Y where
  hom := { app := fun n => (e n).hom, naturality := h }
  inv :=
    { app := fun n => (e n).inv
      naturality := fun n => by
        have sq : CommSq (X.iso n).hom ((indMap G).mapIso (e (n + 1))).hom
            (e n).hom (Y.iso n).hom := ⟨(h n).symm⟩
        exact sq.vert_inv.w.symm }
  hom_inv_id := limitHom_ext (fun n => (e n).hom_inv_id)
  inv_hom_id := limitHom_ext (fun n => (e n).inv_hom_id)

private theorem glued_compat (S : System F) (n : ℕ) :
    (precomp F).map (gluedRestrict S (n + 1)).hom ≫ (S.iso n).hom =
      (restrIso (glued S) n).hom ≫ (gluedRestrict S n).hom := by
  apply NatTrans.ext
  funext x
  change 𝟙 _ ≫ (S.iso n).hom.app x =
    (glued S).map (stepIso F n x.unop).hom.op ≫ 𝟙 ((S.P n).obj x)
  erw [Category.id_comp, Category.comp_id]
  exact (glued_map_step S n x.unop).symm

set_option maxHeartbeats 800000 in
private theorem comparison_essSurj (adj : F ⊣ G) : (comparison adj).EssSurj where
  mem_essImage Y := by
    let S := limitSystem adj Y
    have hr (n : ℕ) : IsIndObject ((restrict F n).obj (glued S)) :=
      IsIndObject.map (gluedRestrict S n).inv ((Y.obj n).isIndObject_inclusion_obj)
    let X := indOf (glued S) ((flat_iff _).1 (flat_of_restrict fun n => (flat_iff _).2 (hr n)))
    let e (n : ℕ) : (comparisonObj adj X).obj n ≅ Y.obj n :=
      (Ind.inclusion.fullyFaithful (C := C)).preimageIso (gluedRestrict S n)
    refine ⟨X, ⟨limitIso e ?_⟩⟩
    intro n
    apply (compat_iff adj (fun n => (e n).hom) n).2
    unfold psCompat
    rw [comparison_iso]
    change (precomp F).map ((Ind.inclusion C).map ((e (n + 1)).hom)) ≫ (S.iso n).hom =
      (restrIso (glued S) n).hom ≫ (Ind.inclusion C).map ((e n).hom)
    have he (k : ℕ) : (Ind.inclusion C).map ((e k).hom) = (gluedRestrict S k).hom :=
      map_preimageIso_hom (X := (comparisonObj adj X).obj k) (Y := Y.obj k) _
    erw [he (n + 1), he n]
    exact glued_compat S n

private theorem equivalence_exists (adj : F ⊣ G) :
    Nonempty (Ind (Telescope C F) ≌ LimInd C G) := by
  let : (comparison adj).IsEquivalence :=
    ⟨comparison_faithful adj, comparison_full adj, comparison_essSurj adj⟩
  exact ⟨(comparison adj).asEquivalence⟩

end
end OMA.Mo148525

theorem OMA.solution : type_of% @OMA.S_mo_148525.main := by
  intro C _ F G h
  obtain ⟨adj⟩ := h
  exact OMA.Mo148525.equivalence_exists adj
