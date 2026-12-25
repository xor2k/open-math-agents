import OMAStatements.S_mo_41508

open OMA.S_mo_41508

/-! ### Part 1: Pillar 1 — Cartesian Comonoids/Comodules & Total-Category Monoids/Modules -/

private theorem cartComonoid_uniq (B : CartCat) (X : B.Obj) (C : CartComonoid B X) :
    C.comul = B.diag X ∧ C.counit = B.termMap X :=
  ⟨B.pair_uniq (B.id X) (B.id X) C.comul C.right_counit C.left_counit,
   B.term_uniq C.counit⟩

private def cartComodToBase {B : CartCat} {X Y : B.Obj} (M : CartLeftComod B X Y) : B.Hom Y X :=
  B.comp (B.fst X Y) M.coact

private theorem fst_pair_comp {B : CartCat} {W Z X Y : B.Obj}
    (f : B.Hom Z X) (g : B.Hom Z Y) (k : B.Hom W Z) :
    B.comp (B.fst X Y) (B.comp (B.pair f g) k) = B.comp f k := by
  rw [B.comp_assoc, B.fst_pair]

private theorem snd_pair_comp {B : CartCat} {W Z X Y : B.Obj}
    (f : B.Hom Z X) (g : B.Hom Z Y) (k : B.Hom W Z) :
    B.comp (B.snd X Y) (B.comp (B.pair f g) k) = B.comp g k := by
  rw [B.comp_assoc, B.snd_pair]

private def baseToCartComod {B : CartCat} {X Y : B.Obj} (a : B.Hom Y X) : CartLeftComod B X Y where
  coact := B.pair a (B.id Y)
  counit_act := B.snd_pair a (B.id Y)
  coassoc_act := by
    let lhs := B.comp (B.pair (B.comp (B.diag X) (B.fst X Y)) (B.snd X Y)) (B.pair a (B.id Y))
    let rhs :=
      B.comp (B.pair (B.pair (B.fst X (B.prodObj X Y))
        (B.comp (B.fst X Y) (B.snd X (B.prodObj X Y))))
        (B.comp (B.snd X Y) (B.snd X (B.prodObj X Y))))
        (B.comp (B.pair (B.fst X Y) (B.comp (B.pair a (B.id Y)) (B.snd X Y))) (B.pair a (B.id Y)))
    have h1 : B.comp (B.fst (B.prodObj X X) Y) lhs = B.pair a a := by
      apply B.pair_uniq a a
      · dsimp only [lhs, CartCat.diag]
        rw [fst_pair_comp, ← B.comp_assoc, fst_pair_comp, B.id_comp, B.fst_pair]
      · dsimp only [lhs, CartCat.diag]
        rw [fst_pair_comp, ← B.comp_assoc, snd_pair_comp, B.id_comp, B.fst_pair]
    have h2 : B.comp (B.snd (B.prodObj X X) Y) lhs = B.id Y := by
      dsimp only [lhs]
      rw [snd_pair_comp, B.snd_pair]
    have h3 : B.comp (B.fst (B.prodObj X X) Y) rhs = B.pair a a := by
      apply B.pair_uniq a a
      · dsimp only [rhs]
        rw [fst_pair_comp, fst_pair_comp, fst_pair_comp, B.fst_pair]
      · dsimp only [rhs]
        rw [fst_pair_comp, snd_pair_comp, ← B.comp_assoc, snd_pair_comp, ← B.comp_assoc,
          fst_pair_comp, B.snd_pair, B.comp_id]
    have h4 : B.comp (B.snd (B.prodObj X X) Y) rhs = B.id Y := by
      dsimp only [rhs]
      rw [snd_pair_comp, ← B.comp_assoc, snd_pair_comp, ← B.comp_assoc, snd_pair_comp,
        B.id_comp, B.snd_pair]
    have hl := B.pair_uniq (B.pair a a) (B.id Y) lhs h1 h2
    have hr := B.pair_uniq (B.pair a a) (B.id Y) rhs h3 h4
    exact hl.trans hr.symm

private theorem cartLeftComod_ext {B : CartCat} {X Y : B.Obj}
    {M1 M2 : CartLeftComod B X Y} (h : M1.coact = M2.coact) : M1 = M2 := by
  cases M1; cases M2; dsimp only at h; subst h; rfl

private theorem baseToCartComod_toBase {B : CartCat} {X Y : B.Obj} (M : CartLeftComod B X Y) :
    baseToCartComod (cartComodToBase M) = M := by
  apply cartLeftComod_ext
  dsimp only [baseToCartComod, cartComodToBase]
  exact (B.pair_uniq (B.comp (B.fst X Y) M.coact) (B.id Y) M.coact rfl M.counit_act).symm

private theorem cartComodToBase_fromBase {B : CartCat} {X Y : B.Obj} (a : B.Hom Y X) :
    cartComodToBase (baseToCartComod a) = a :=
  B.fst_pair a (B.id Y)

/-- Unique continuous map to the one-point space. -/
private def termTop (X : TopSp) : ContMap X ptTop where
  fn := fun _ => PUnit.unit
  continuous := fun U _ => by
    have hEq : (fun _ : X.Carrier => U PUnit.unit) =
        (fun x : X.Carrier => ∃ V : X.Carrier → Prop, (V = (fun _ => True) ∧ U PUnit.unit) ∧ V x) := by
      funext x
      apply propext
      exact ⟨fun hu => ⟨fun _ => True, ⟨rfl, hu⟩, trivial⟩,
        fun ⟨_, ⟨_, hu⟩, _⟩ => hu⟩
    rw [hEq]
    exact X.isOpen_sUnion _ (fun V hV => by rw [hV.1]; exact X.isOpen_univ)

/-- Pairing of continuous maps `⟨f, g⟩ : Z → X × Y`. -/
private def pairTop {Z X Y : TopSp} (f : ContMap Z X) (g : ContMap Z Y) : ContMap Z (prodTop X Y) where
  fn := fun z => (f.fn z, g.fn z)
  continuous := fun W hW => by
    have hEq : (fun z => W (f.fn z, g.fn z)) =
        (fun z => ∃ T, (∃ U V, X.IsOpen U ∧ Y.IsOpen V ∧
          (∀ q, U q.1 → V q.2 → W q) ∧ T = (fun w => U (f.fn w) ∧ V (g.fn w))) ∧ T z) := by
      funext z
      apply propext
      constructor
      · intro hz
        rcases hW (f.fn z, g.fn z) hz with ⟨U, V, hU, hV, hUz, hVz, hsub⟩
        exact ⟨fun w => U (f.fn w) ∧ V (g.fn w), ⟨U, V, hU, hV, hsub, rfl⟩, ⟨hUz, hVz⟩⟩
      · rintro ⟨T, ⟨U, V, _, _, hsub, rfl⟩, hUz, hVz⟩
        exact hsub (f.fn z, g.fn z) hUz hVz
    rw [hEq]
    apply Z.isOpen_sUnion
    rintro T ⟨U, V, hU, hV, _, rfl⟩
    exact Z.isOpen_inter _ _ (f.continuous U hU) (g.continuous V hV)

/-- Diagonal continuous map `Δ_X : X → X × X`. -/
private def diagTop (X : TopSp) : ContMap X (prodTop X X) :=
  pairTop (idCont X) (idCont X)

private theorem contMap_ext {X Y : TopSp} {f g : ContMap X Y} (h : f.fn = g.fn) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

private theorem totMonoid_comul_eq (T : TotMonoid) : T.comul = diagTop T.space := by
  apply contMap_ext
  funext x
  have h1 : (T.comul.fn x).1 = x := congrFun (congrArg ContMap.fn T.right_counit) x
  have h2 : (T.comul.fn x).2 = x := congrFun (congrArg ContMap.fn T.left_counit) x
  exact Prod.ext h1 h2

private theorem totMonoid_counit_eq (T : TotMonoid) : T.counit = termTop T.space := by
  apply contMap_ext
  funext x
  cases T.counit.fn x
  rfl

private def totMonoidToRinged (T : TotMonoid) : RingedTopSp where
  space := T.space
  ring := fun x =>
    have h1 : x = (T.comul.fn x).1 := (congrFun (congrArg ContMap.fn T.right_counit) x).symm
    have h2 : x = (T.comul.fn x).2 := (congrFun (congrArg ContMap.fn T.left_counit) x).symm
    { toAbGrp := T.fiber x
      one := T.one x
      mul := fun a b => T.mul x (h1 ▸ a) (h2 ▸ b)
      mul_assoc := fun a b c => T.mul_assoc x a b c h1 h2
      one_mul := fun a => T.one_mul x a h1 h2
      mul_one := fun a => T.mul_one x a h1 h2
      mul_add := fun a b c => by
        have htr : ∀ {y : T.space.Carrier} (hy : x = y) (u v : (T.fiber x).Carrier),
            (hy ▸ (T.fiber x).add u v) = (T.fiber y).add (hy ▸ u) (hy ▸ v) := by
          intro y hy u v; subst hy; rfl
        rw [htr h2 b c]
        exact T.mul_add x (h1 ▸ a) (h2 ▸ b) (h2 ▸ c)
      add_mul := fun a b c => by
        have htr : ∀ {y : T.space.Carrier} (hy : x = y) (u v : (T.fiber x).Carrier),
            (hy ▸ (T.fiber x).add u v) = (T.fiber y).add (hy ▸ u) (hy ▸ v) := by
          intro y hy u v; subst hy; rfl
        rw [htr h1 a b]
        exact T.add_mul x (h1 ▸ a) (h1 ▸ b) (h2 ▸ c) }

private def ringedToTotMonoid (R : RingedTopSp) : TotMonoid where
  space := R.space
  fiber := fun x => (R.ring x).toAbGrp
  comul := diagTop R.space
  counit := termTop R.space
  left_counit := rfl
  right_counit := rfl
  mul := fun x a b => (R.ring x).mul a b
  one := fun x => (R.ring x).one
  mul_assoc := fun x a b c _ _ => (R.ring x).mul_assoc a b c
  one_mul := fun x a _ _ => (R.ring x).one_mul a
  mul_one := fun x a _ _ => (R.ring x).mul_one a
  mul_add := fun x a b c => (R.ring x).mul_add a b c
  add_mul := fun x a b c => (R.ring x).add_mul a b c

private theorem ringedToTotMonoid_toRinged (T : TotMonoid) :
    ringedToTotMonoid (totMonoidToRinged T) = T := by
  have hc := totMonoid_comul_eq T
  have he := totMonoid_counit_eq T
  cases T with
  | mk sp fib com cou lc rc mul one ma om mo mda am =>
    dsimp only at hc he
    subst hc
    subst he
    rfl

private theorem totMonoidToRinged_fromRinged (R : RingedTopSp) :
    totMonoidToRinged (ringedToTotMonoid R) = R := by
  cases R
  rfl

private def totLeftModToVar {R : RingedTopSp} (T : TotLeftMod R) : VarMod R where
  space := T.space
  baseMap := compCont (fstTop R.space T.space) T.coact
  mod := fun y =>
    have hy : y = (T.coact.fn y).2 := (congrFun (congrArg ContMap.fn T.counit_act) y).symm
    { toAbGrp := T.fiber y
      smul := fun r m => T.act y r (hy ▸ m)
      one_smul := fun m => T.one_act y m hy
      mul_smul := fun r s m => T.mul_act y r s m hy
      smul_add := fun r m n => by
        have htr : ∀ {z : T.space.Carrier} (hz : y = z) (u v : (T.fiber y).Carrier),
            (hz ▸ (T.fiber y).add u v) = (T.fiber z).add (hz ▸ u) (hz ▸ v) := by
          intro z hz u v; subst hz; rfl
        rw [htr hy m n]
        exact T.act_add y r (hy ▸ m) (hy ▸ n)
      add_smul := fun r s m => T.add_act y r s (hy ▸ m) }

private def varToTotLeftMod {R : RingedTopSp} (M : VarMod R) : TotLeftMod R where
  space := M.space
  fiber := fun y => (M.mod y).toAbGrp
  coact := pairTop M.baseMap (idCont M.space)
  counit_act := rfl
  act := fun y r m => (M.mod y).smul r m
  one_act := fun y m _ => (M.mod y).one_smul m
  mul_act := fun y r s m _ => (M.mod y).mul_smul r s m
  act_add := fun y r m n => (M.mod y).smul_add r m n
  add_act := fun y r s m => (M.mod y).add_smul r s m

private theorem totLeftMod_coact_eq {R : RingedTopSp} (T : TotLeftMod R) :
    T.coact = pairTop (compCont (fstTop R.space T.space) T.coact) (idCont T.space) := by
  apply contMap_ext
  funext y
  have h2 : (T.coact.fn y).2 = y := congrFun (congrArg ContMap.fn T.counit_act) y
  exact Prod.ext rfl h2

private theorem varToTotLeftMod_toVar_aux {R : RingedTopSp}
    (sp : TopSp) (fib : sp.Carrier → AbGrp) (a : ContMap sp R.space)
    (coa : ContMap sp (prodTop R.space sp)) (hca : coa = pairTop a (idCont sp))
    (ca : compCont (sndTop R.space sp) coa = idCont sp)
    (act : ∀ y, (R.ring (coa.fn y).1).Carrier → (fib (coa.fn y).2).Carrier → (fib y).Carrier)
    (oa : ∀ (y : sp.Carrier) (m : (fib y).Carrier) (hy : y = (coa.fn y).2),
      act y (R.ring (coa.fn y).1).one (hy ▸ m) = m)
    (ma : ∀ (y : sp.Carrier) (r s : (R.ring (coa.fn y).1).Carrier)
      (m : (fib y).Carrier) (hy : y = (coa.fn y).2),
      act y ((R.ring (coa.fn y).1).mul r s) (hy ▸ m) = act y r (hy ▸ act y s (hy ▸ m)))
    (aa : ∀ (y : sp.Carrier) (r : (R.ring (coa.fn y).1).Carrier)
      (m n : (fib (coa.fn y).2).Carrier),
      act y r ((fib (coa.fn y).2).add m n) = (fib y).add (act y r m) (act y r n))
    (ada : ∀ (y : sp.Carrier) (r s : (R.ring (coa.fn y).1).Carrier)
      (m : (fib (coa.fn y).2).Carrier),
      act y ((R.ring (coa.fn y).1).add r s) m = (fib y).add (act y r m) (act y s m)) :
    varToTotLeftMod (totLeftModToVar ⟨sp, fib, coa, ca, act, oa, ma, aa, ada⟩) =
      ⟨sp, fib, coa, ca, act, oa, ma, aa, ada⟩ := by
  subst hca
  rfl

private theorem varToTotLeftMod_toVar {R : RingedTopSp} (T : TotLeftMod R) :
    varToTotLeftMod (totLeftModToVar T) = T := by
  have hc := totLeftMod_coact_eq T
  cases T with
  | mk sp fib coa ca act oa ma aa ada =>
    exact varToTotLeftMod_toVar_aux sp fib (compCont (fstTop R.space sp) coa) coa hc
      ca act oa ma aa ada

private theorem totLeftModToVar_fromVar {R : RingedTopSp} (M : VarMod R) :
    totLeftModToVar (varToTotLeftMod M) = M := by
  cases M with
  | mk sp bm md =>
    cases bm with
    | mk fn cont =>
      rfl

/-! ### Part 2: Pillar 2 — Obstructions to Preadditivity and Zero Objects in `VarMod R` -/

private theorem varMod_empty_obstruction (R : RingedTopSp) (C : CatOn (VarMod R) VarModHom)
    (M N : VarMod R)
    (hno : ¬ ∃ f : ContMap M.space N.space, compCont N.baseMap f = M.baseMap) :
    (VarModHom M N → False) ∧ (PreadditiveCat C → False) := by
  have hempty : VarModHom M N → False := fun m => hno ⟨m.map, m.overBase⟩
  exact ⟨hempty, fun P => hempty (P.zero M N)⟩

private theorem leftModHom_ext {R : AssocRing} {M N : LeftMod R}
    {f g : LeftModHom M N} (h : f.fn = g.fn) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

private theorem varModHom_ext_same {R : RingedTopSp} {M N : VarMod R}
    {map : ContMap M.space N.space}
    {ob1 ob2 : compCont N.baseMap map = M.baseMap}
    {fh1 : ∀ y, LeftModHom (M.mod y) ((congrArg (fun k => R.ring (k.fn y)) ob1) ▸ N.mod (map.fn y))}
    {fh2 : ∀ y, LeftModHom (M.mod y) ((congrArg (fun k => R.ring (k.fn y)) ob2) ▸ N.mod (map.fn y))}
    (hfib : ∀ y, fh1 y = fh2 y) :
    (⟨map, ob1, fh1⟩ : VarModHom M N) = ⟨map, ob2, fh2⟩ := by
  congr 1
  funext y
  exact hfib y

private def compModHom {R1 R2 R3 : AssocRing} (h1 : R2 = R1) (h2 : R3 = R2)
    {M : LeftMod R1} {N : LeftMod R2} {P : LeftMod R3}
    (g : LeftModHom N (h2 ▸ P)) (f : LeftModHom M (h1 ▸ N)) :
    LeftModHom M ((h2.trans h1) ▸ P) := by
  subst h1; subst h2
  exact
    { fn := fun x => g.fn (f.fn x)
      map_add := fun m1 m2 => by rw [f.map_add, g.map_add]
      map_smul := fun r m => by rw [f.map_smul, g.map_smul] }

private theorem compModHom_id_left {R1 R2 : AssocRing} (h1 : R2 = R1)
    {M : LeftMod R1} {N : LeftMod R2} (f : LeftModHom M (h1 ▸ N)) :
    compModHom h1 rfl (⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩ : LeftModHom N N) f = f := by
  subst h1; cases f; rfl

private theorem compModHom_id_right {R1 R2 : AssocRing} (h2 : R2 = R1)
    {M : LeftMod R1} {N : LeftMod R2} (g : LeftModHom M (h2 ▸ N)) :
    compModHom rfl h2 g (⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩ : LeftModHom M M) = g := by
  subst h2; cases g; rfl

private theorem compModHom_assoc {R1 R2 R3 R4 : AssocRing}
    (h1 : R2 = R1) (h2 : R3 = R2) (h3 : R4 = R3)
    {M : LeftMod R1} {N : LeftMod R2} {P : LeftMod R3} {Q : LeftMod R4}
    (h : LeftModHom P (h3 ▸ Q)) (g : LeftModHom N (h2 ▸ P)) (f : LeftModHom M (h1 ▸ N)) :
    compModHom h1 (h3.trans h2) (compModHom h2 h3 h g) f =
      compModHom (h2.trans h1) h3 h (compModHom h1 h2 g f) := by
  subst h1; subst h2; subst h3; rfl

private def catVarMod (R : RingedTopSp) : CatOn (VarMod R) VarModHom where
  id := fun M =>
    { map := idCont M.space
      overBase := rfl
      fiberHom := fun _ =>
        { fn := fun x => x
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl } }
  comp := fun {M N P} g f =>
    { map := compCont g.map f.map
      overBase := by
        show compCont P.baseMap (compCont g.map f.map) = M.baseMap
        have h1 : compCont P.baseMap (compCont g.map f.map) =
            compCont (compCont P.baseMap g.map) f.map := contMap_ext rfl
        rw [h1, g.overBase, f.overBase]
      fiberHom := fun y =>
        compModHom
          (congrArg (fun h => R.ring (h.fn y)) f.overBase)
          (congrArg (fun h => R.ring (h.fn (f.map.fn y))) g.overBase)
          (g.fiberHom (f.map.fn y))
          (f.fiberHom y) }
  id_comp := fun {M N} f => by
    cases f with
    | mk fm ob fh =>
      cases fm with
      | mk fn cont =>
        apply varModHom_ext_same
        intro y
        exact compModHom_id_left (congrArg (fun h => R.ring (h.fn y)) ob) (fh y)
  comp_id := fun {M N} f => by
    cases f with
    | mk fm ob fh =>
      cases fm with
      | mk fn cont =>
        apply varModHom_ext_same
        intro y
        exact compModHom_id_right (congrArg (fun h => R.ring (h.fn y)) ob) (fh y)
  comp_assoc := fun {M N P Q} h g f => by
    apply varModHom_ext_same
    intro y
    exact (compModHom_assoc
      (congrArg (fun k => R.ring (k.fn y)) f.overBase)
      (congrArg (fun k => R.ring (k.fn (f.map.fn y))) g.overBase)
      (congrArg (fun k => R.ring (k.fn (g.map.fn (f.map.fn y)))) h.overBase)
      (h.fiberHom (g.map.fn (f.map.fn y))) (g.fiberHom (f.map.fn y)) (f.fiberHom y)).symm

private def zeroLeftMod (R : AssocRing) : LeftMod R where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_neg := fun _ => rfl
  smul := fun _ _ => PUnit.unit
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

private def emptyTop : TopSp where
  Carrier := PEmpty
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

private theorem varMod_pt_obstruction :
    ∃ (C : CatOn (VarMod ptIntRingedSp) VarModHom),
      (∃ M N : VarMod ptIntRingedSp, VarModHom M N → False) ∧
      (PreadditiveCat C → False) ∧
      (¬ ∃ Z : VarMod ptIntRingedSp, IsZeroObj C Z) := by
  let C := catVarMod ptIntRingedSp
  let Mpt : VarMod ptIntRingedSp := ⟨ptTop, idCont ptTop, fun _ => zeroLeftMod intRing⟩
  let Mempty : VarMod ptIntRingedSp := ⟨emptyTop, termTop emptyTop, fun y => PEmpty.elim y⟩
  have hempty : VarModHom Mpt Mempty → False := fun m => PEmpty.elim (m.map.fn PUnit.unit)
  refine ⟨C, ⟨Mpt, Mempty, hempty⟩, fun P => hempty (P.zero Mpt Mempty), ?_⟩
  rintro ⟨Z, hInit, hTerm⟩
  rcases hInit Mempty with ⟨f1, _⟩
  rcases hTerm Mpt with ⟨f2, _⟩
  exact PEmpty.elim (f1.map.fn (f2.map.fn PUnit.unit))

/-! ### Part 3: Pillar 3 — Fixed-Base Fibers Are Preadditive with Zero Objects -/

private theorem ab_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_neg_add_cancel (G : AbGrp) (a : G.Carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_neg_unique (G : AbGrp) (a b : G.Carrier) (h : G.add a b = G.zero) :
    b = G.neg a := by
  calc
    b = G.add G.zero b := (G.zero_add b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [ab_neg_add_cancel]
    _ = G.add (G.neg a) (G.add a b) := G.add_assoc _ _ _
    _ = G.add (G.neg a) G.zero := by rw [h]
    _ = G.neg a := ab_add_zero G _

private theorem ab_neg_add (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm
  apply ab_neg_unique G (G.add a b)
  calc
    G.add (G.add a b) (G.add (G.neg a) (G.neg b))
        = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc _ _ _
    _   = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
          rw [← G.add_assoc b (G.neg a), G.add_comm b (G.neg a), G.add_assoc]
    _   = G.zero := by rw [G.add_neg, ab_add_zero, G.add_neg]

private theorem leftMod_smul_zero {R : AssocRing} (M : LeftMod R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
    rw [← M.smul_add, M.zero_add]
  calc
    M.smul r M.zero = M.add (M.smul r M.zero) M.zero := (ab_add_zero M.toAbGrp _).symm
    _ = M.add (M.smul r M.zero) (M.add (M.smul r M.zero) (M.neg (M.smul r M.zero))) := by
          rw [M.add_neg]
    _ = M.add (M.add (M.smul r M.zero) (M.smul r M.zero)) (M.neg (M.smul r M.zero)) :=
          (M.add_assoc _ _ _).symm
    _ = M.add (M.smul r M.zero) (M.neg (M.smul r M.zero)) := by rw [h]
    _ = M.zero := M.add_neg _

private theorem leftMod_smul_neg {R : AssocRing} (M : LeftMod R) (r : R.Carrier) (m : M.Carrier) :
    M.smul r (M.neg m) = M.neg (M.smul r m) := by
  apply ab_neg_unique M.toAbGrp (M.smul r m)
  rw [← M.smul_add, M.add_neg, leftMod_smul_zero]

private theorem leftModHom_map_zero {R : AssocRing} {M N : LeftMod R} (f : LeftModHom M N) :
    f.fn M.zero = N.zero := by
  have h : N.add (f.fn M.zero) (f.fn M.zero) = f.fn M.zero := by
    rw [← f.map_add, M.zero_add]
  calc
    f.fn M.zero = N.add (f.fn M.zero) N.zero := (ab_add_zero N.toAbGrp _).symm
    _ = N.add (f.fn M.zero) (N.add (f.fn M.zero) (N.neg (f.fn M.zero))) := by rw [N.add_neg]
    _ = N.add (N.add (f.fn M.zero) (f.fn M.zero)) (N.neg (f.fn M.zero)) := (N.add_assoc _ _ _).symm
    _ = N.add (f.fn M.zero) (N.neg (f.fn M.zero)) := by rw [h]
    _ = N.zero := N.add_neg _

private theorem fiberModHom_ext {R : RingedTopSp} {Y : TopSp} {a : ContMap Y R.space}
    {M N : FiberModObj R a} {f g : FiberModHom M N}
    (h : ∀ y m, (f.fiberHom y).fn m = (g.fiberHom y).fn m) : f = g := by
  cases f; cases g
  congr 1
  funext y
  apply leftModHom_ext
  funext m
  exact h y m

private def catFiberMod (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) :
    CatOn (FiberModObj R a) FiberModHom where
  id := fun _ =>
    ⟨fun _ => ⟨fun m => m, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  comp := fun g f =>
    ⟨fun y =>
      ⟨fun m => (g.fiberHom y).fn ((f.fiberHom y).fn m),
       fun m1 m2 => by rw [(f.fiberHom y).map_add, (g.fiberHom y).map_add],
       fun r m => by rw [(f.fiberHom y).map_smul, (g.fiberHom y).map_smul]⟩⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private def preaddFiberMod (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) :
    PreadditiveCat (catFiberMod R a) where
  zero := fun _ N =>
    ⟨fun y =>
      ⟨fun _ => (N.mod y).zero,
       fun _ _ => ((N.mod y).zero_add (N.mod y).zero).symm,
       fun r _ => (leftMod_smul_zero (N.mod y) r).symm⟩⟩
  add := fun {M N} f g =>
    ⟨fun y =>
      ⟨fun m => (N.mod y).add ((f.fiberHom y).fn m) ((g.fiberHom y).fn m),
       fun m1 m2 => by
         let Ny := N.mod y
         rw [(f.fiberHom y).map_add, (g.fiberHom y).map_add]
         calc
           Ny.add (Ny.add ((f.fiberHom y).fn m1) ((f.fiberHom y).fn m2))
               (Ny.add ((g.fiberHom y).fn m1) ((g.fiberHom y).fn m2))
               = Ny.add ((f.fiberHom y).fn m1)
                   (Ny.add ((f.fiberHom y).fn m2)
                     (Ny.add ((g.fiberHom y).fn m1) ((g.fiberHom y).fn m2))) := Ny.add_assoc _ _ _
           _   = Ny.add ((f.fiberHom y).fn m1)
                   (Ny.add ((g.fiberHom y).fn m1)
                     (Ny.add ((f.fiberHom y).fn m2) ((g.fiberHom y).fn m2))) := by
                 rw [← Ny.add_assoc ((f.fiberHom y).fn m2), Ny.add_comm ((f.fiberHom y).fn m2),
                   Ny.add_assoc]
           _   = Ny.add (Ny.add ((f.fiberHom y).fn m1) ((g.fiberHom y).fn m1))
                   (Ny.add ((f.fiberHom y).fn m2) ((g.fiberHom y).fn m2)) := (Ny.add_assoc _ _ _).symm,
       fun r m => by
         rw [(f.fiberHom y).map_smul, (g.fiberHom y).map_smul, (N.mod y).smul_add]⟩⟩
  neg := fun {M N} f =>
    ⟨fun y =>
      ⟨fun m => (N.mod y).neg ((f.fiberHom y).fn m),
       fun m1 m2 => by
         rw [(f.fiberHom y).map_add, ab_neg_add (N.mod y).toAbGrp],
       fun r m => by
         rw [(f.fiberHom y).map_smul, leftMod_smul_neg (N.mod y)]⟩⟩
  add_assoc := fun {_ N} _ _ _ => fiberModHom_ext (fun y _ => (N.mod y).add_assoc _ _ _)
  add_comm := fun {_ N} _ _ => fiberModHom_ext (fun y _ => (N.mod y).add_comm _ _)
  zero_add := fun {_ N} _ => fiberModHom_ext (fun y _ => (N.mod y).zero_add _)
  add_neg := fun {_ N} _ => fiberModHom_ext (fun y _ => (N.mod y).add_neg _)
  comp_zero := fun g => fiberModHom_ext (fun y _ => leftModHom_map_zero (g.fiberHom y))
  zero_comp := fun _ => fiberModHom_ext (fun _ _ => rfl)
  comp_add := fun g f1 f2 => fiberModHom_ext (fun y m => (g.fiberHom y).map_add _ _)
  add_comp := fun _ _ _ => fiberModHom_ext (fun _ _ => rfl)

private theorem fiberMod_zero_obj (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) :
    ∃ Z : FiberModObj R a, IsZeroObj (catFiberMod R a) Z := by
  let Z : FiberModObj R a := ⟨fun y => zeroLeftMod (R.ring (a.fn y))⟩
  refine ⟨Z, ?_, ?_⟩
  · intro X
    refine ⟨(preaddFiberMod R a).zero Z X, fun g => ?_⟩
    apply fiberModHom_ext
    intro y m
    cases m
    exact leftModHom_map_zero (g.fiberHom y)
  · intro X
    refine ⟨(preaddFiberMod R a).zero X Z, fun g => ?_⟩
    apply fiberModHom_ext
    intro y m
    cases (g.fiberHom y).fn m
    rfl

/-! ### Part 4: Pillar 4 — Classical Rings/Bimodules Over `pt` & Fiber-Product Universal Property -/

private def ptRingedToRing (R : { R : RingedTopSp // R.space = ptTop }) : AssocRing :=
  R.1.ring (R.2.symm ▸ PUnit.unit)

private def ringToPtRinged (A : AssocRing) : { R : RingedTopSp // R.space = ptTop } :=
  ⟨⟨ptTop, fun _ => A⟩, rfl⟩

private theorem ringToPtRinged_toRing (R : { R : RingedTopSp // R.space = ptTop }) :
    ringToPtRinged (ptRingedToRing R) = R := by
  rcases R with ⟨⟨sp, rng⟩, hsp⟩
  dsimp only at hsp
  subst hsp
  apply Subtype.ext
  dsimp only [ringToPtRinged, ptRingedToRing]
  have hfn : (fun _ : ptTop.Carrier => rng PUnit.unit) = rng := funext fun u => by cases u; rfl
  rw [hfn]

private def ptBimodToClassical {A B : AssocRing}
    (M : { M : SpaceBimodule ⟨ptTop, fun _ => A⟩ ⟨ptTop, fun _ => B⟩ // M.space = ptTop }) :
    ClassicalBimodule A B :=
  M.1.bimod (M.2.symm ▸ PUnit.unit)

private def classicalToPtBimod {A B : AssocRing} (N : ClassicalBimodule A B) :
    { M : SpaceBimodule ⟨ptTop, fun _ => A⟩ ⟨ptTop, fun _ => B⟩ // M.space = ptTop } :=
  ⟨⟨ptTop, idCont ptTop, idCont ptTop, fun _ => N⟩, rfl⟩

private theorem classicalToPtBimod_toClassical {A B : AssocRing}
    (M : { M : SpaceBimodule ⟨ptTop, fun _ => A⟩ ⟨ptTop, fun _ => B⟩ // M.space = ptTop }) :
    classicalToPtBimod (ptBimodToClassical M) = M := by
  rcases M with ⟨⟨sp, tl, tr, bm⟩, hsp⟩
  dsimp only at hsp
  subst hsp
  have htl : tl = idCont ptTop := contMap_ext (funext fun u => by cases u; cases tl.fn PUnit.unit; rfl)
  have htr : tr = idCont ptTop := contMap_ext (funext fun u => by cases u; cases tr.fn PUnit.unit; rfl)
  subst htl
  subst htr
  apply Subtype.ext
  dsimp only [classicalToPtBimod, ptBimodToClassical]
  have hfn : (fun _ : ptTop.Carrier => bm PUnit.unit) = bm := funext fun u => by cases u; rfl
  rw [hfn]

private theorem fiberProd_univ {W Z X T : TopSp} (a : ContMap W X) (pX : ContMap Z X)
    (g1 : ContMap T W) (g2 : ContMap T Z) (hcomm : compCont a g1 = compCont pX g2) :
    ∃ h : ContMap T (fiberProdTop a pX),
      compCont (fiberProdFst a pX) h = g1 ∧
      compCont (fiberProdSnd a pX) h = g2 ∧
      ∀ h' : ContMap T (fiberProdTop a pX),
        compCont (fiberProdFst a pX) h' = g1 →
        compCont (fiberProdSnd a pX) h' = g2 → h' = h := by
  let h : ContMap T (fiberProdTop a pX) :=
    { fn := fun t => ⟨(g1.fn t, g2.fn t), congrFun (congrArg ContMap.fn hcomm) t⟩
      continuous := fun U hU => by
        rcases hU with ⟨V, hV, hEq⟩
        have hSet : (fun t => U ⟨(g1.fn t, g2.fn t), congrFun (congrArg ContMap.fn hcomm) t⟩) =
            (fun t => V ((pairTop g1 g2).fn t)) := by
          funext t
          apply propext
          exact hEq ⟨(g1.fn t, g2.fn t), congrFun (congrArg ContMap.fn hcomm) t⟩
        rw [hSet]
        exact (pairTop g1 g2).continuous V hV }
  refine ⟨h, contMap_ext rfl, contMap_ext rfl, fun h' h1 h2 => ?_⟩
  apply contMap_ext
  funext t
  apply Subtype.ext
  exact Prod.ext (congrFun (congrArg ContMap.fn h1) t) (congrFun (congrArg ContMap.fn h2) t)

private theorem fiberProd_pt_homeo :
    ∃ (toPt : ContMap (fiberProdTop (idCont ptTop) (idCont ptTop)) ptTop)
      (fromPt : ContMap ptTop (fiberProdTop (idCont ptTop) (idCont ptTop))),
      compCont fromPt toPt = idCont (fiberProdTop (idCont ptTop) (idCont ptTop)) ∧
      compCont toPt fromPt = idCont ptTop := by
  let toPt : ContMap (fiberProdTop (idCont ptTop) (idCont ptTop)) ptTop :=
    termTop (fiberProdTop (idCont ptTop) (idCont ptTop))
  let fromPt : ContMap ptTop (fiberProdTop (idCont ptTop) (idCont ptTop)) :=
    { fn := fun _ => ⟨(PUnit.unit, PUnit.unit), rfl⟩
      continuous := fun _ _ => trivial }
  refine ⟨toPt, fromPt, ?_, ?_⟩
  · apply contMap_ext
    funext p
    rcases p with ⟨⟨u1, u2⟩, hp⟩
    cases u1; cases u2
    rfl
  · apply contMap_ext
    funext u
    cases u
    rfl

/-! ### Final Proof of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_41508.main :=
  ⟨⟨cartComonoid_uniq,
    fun _ _ _ => ⟨cartComodToBase, baseToCartComod, baseToCartComod_toBase, cartComodToBase_fromBase⟩,
    ⟨totMonoidToRinged, ringedToTotMonoid, ringedToTotMonoid_toRinged, totMonoidToRinged_fromRinged⟩,
    fun _ => ⟨totLeftModToVar, varToTotLeftMod, varToTotLeftMod_toVar, totLeftModToVar_fromVar⟩⟩,
   ⟨varMod_empty_obstruction, varMod_pt_obstruction⟩,
   fun R _ a => ⟨catFiberMod R a, ⟨preaddFiberMod R a⟩, fiberMod_zero_obj R a⟩,
   ⟨⟨ptRingedToRing, ringToPtRinged, ringToPtRinged_toRing, fun _ => rfl⟩,
    fun _ _ => ⟨ptBimodToClassical, classicalToPtBimod, classicalToPtBimod_toClassical, fun _ => rfl⟩,
    fun a pX g1 g2 hcomm => fiberProd_univ a pX g1 g2 hcomm,
    fiberProd_pt_homeo⟩⟩
