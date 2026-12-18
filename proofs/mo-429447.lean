import OMAStatements.S_mo_429447

open OMA.S_mo_429447

namespace CubeProof

variable {R : CommRing} {M N P T : RMod R}

private theorem az (M : RMod R) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem an (M : RMod R) (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem cancel (M : RMod R) (x : M.Carrier) {y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have e := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at e
  exact e

private theorem nz (M : RMod R) : M.neg M.zero = M.zero :=
  (az M _).symm.trans (M.add_left_neg _)

private theorem nn (M : RMod R) (x : M.Carrier) : M.neg (M.neg x) = x := by
  apply cancel M (M.neg x)
  rw [an, M.add_left_neg]

private theorem shuffle (M : RMod R) (x y z w : M.Carrier) :
    M.add (M.add x y) (M.add z w) = M.add (M.add x z) (M.add y w) := by
  rw [M.add_assoc, ← M.add_assoc y, M.add_comm y z, M.add_assoc z, ← M.add_assoc]

private theorem na (M : RMod R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply cancel M (M.add x y)
  rw [an, shuffle, an, an, M.zero_add]

private theorem sz (M : RMod R) (r : R.Carrier) : M.smul r M.zero = M.zero := by
  apply cancel M (M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, az]

private theorem sn (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply cancel M (M.smul r x)
  rw [← M.smul_add, an, sz, an]

private theorem mz (f : RLinearMap M N) : f.toFun M.zero = N.zero := by
  apply cancel N (f.toFun M.zero)
  rw [← f.map_add, M.zero_add, az]

private theorem mn (f : RLinearMap M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply cancel N (f.toFun x)
  rw [← f.map_add, an, mz, an]

private def ker (f : RLinearMap M N) : RMod R where
  Carrier := { x : M.Carrier // f.toFun x = N.zero }
  zero := ⟨M.zero, mz f⟩
  add x y := ⟨M.add x.val y.val, by rw [f.map_add, x.property, y.property, N.zero_add]⟩
  neg x := ⟨M.neg x.val, by rw [mn, x.property, nz]⟩
  smul r x := ⟨M.smul r x.val, by rw [f.map_smul, x.property, sz]⟩
  add_assoc x y z := Subtype.ext (M.add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (M.zero_add x.val)
  add_comm x y := Subtype.ext (M.add_comm x.val y.val)
  add_left_neg x := Subtype.ext (M.add_left_neg x.val)
  one_smul x := Subtype.ext (M.one_smul x.val)
  mul_smul r s x := Subtype.ext (M.mul_smul r s x.val)
  smul_add r x y := Subtype.ext (M.smul_add r x.val y.val)
  add_smul r s x := Subtype.ext (M.add_smul r s x.val)

private def restrict {f : RLinearMap M N} {g : RLinearMap P T}
    (u : RLinearMap M P) (v : RLinearMap N T)
    (h : ∀ a, g.toFun (u.toFun a) = v.toFun (f.toFun a)) :
    RLinearMap (ker f) (ker g) where
  toFun x := ⟨u.toFun x.1, by rw [h, x.2, mz]⟩
  map_add x y := Subtype.ext (u.map_add x.1 y.1)
  map_smul r x := Subtype.ext (u.map_smul r x.1)

private def rel (f : RLinearMap M N) : Setoid N.Carrier where
  r x y := ∃ a, f.toFun a = N.add x (N.neg y)
  iseqv := by
    constructor
    · exact fun x => ⟨M.zero, by rw [mz, an]⟩
    · rintro x y ⟨a, ha⟩
      exact ⟨M.neg a, by rw [mn, ha, na, nn, N.add_comm]⟩
    · rintro x y z ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨M.add a b, by
        rw [f.map_add, ha, hb, N.add_assoc, ← N.add_assoc (N.neg y),
          N.add_left_neg, N.zero_add]⟩

private def proj (f : RLinearMap M N) := Quotient.mk (rel f)

private def coker (f : RLinearMap M N) : RMod R where
  Carrier := Quotient (rel f)
  zero := proj f N.zero
  add := Quotient.lift₂ (fun x y => proj f (N.add x y)) (by
    rintro x y z w ⟨a, ha⟩ ⟨b, hb⟩
    exact Quotient.sound (s := rel f) ⟨M.add a b, by rw [f.map_add, ha, hb, na, shuffle]⟩)
  neg := Quotient.lift (fun x => proj f (N.neg x)) (by
    rintro x y ⟨a, ha⟩
    exact Quotient.sound (s := rel f) ⟨M.neg a, by rw [mn, ha, na]⟩)
  smul r := Quotient.lift (fun x => proj f (N.smul r x)) (by
    rintro x y ⟨a, ha⟩
    exact Quotient.sound (s := rel f) ⟨M.smul r a, by rw [f.map_smul, ha, N.smul_add, sn]⟩)
  add_assoc x y z := Quotient.inductionOn₃ x y z fun a b c =>
    congrArg (proj f) (N.add_assoc a b c)
  zero_add x := Quotient.inductionOn x fun a => congrArg (proj f) (N.zero_add a)
  add_comm x y := Quotient.inductionOn₂ x y fun a b => congrArg (proj f) (N.add_comm a b)
  add_left_neg x := Quotient.inductionOn x fun a => congrArg (proj f) (N.add_left_neg a)
  one_smul x := Quotient.inductionOn x fun a => congrArg (proj f) (N.one_smul a)
  mul_smul r s x := Quotient.inductionOn x fun a => congrArg (proj f) (N.mul_smul r s a)
  smul_add r x y := Quotient.inductionOn₂ x y fun a b => congrArg (proj f) (N.smul_add r a b)
  add_smul r s x := Quotient.inductionOn x fun a => congrArg (proj f) (N.add_smul r s a)

private def descend {f : RLinearMap M N} {g : RLinearMap P T}
    (u : RLinearMap M P) (v : RLinearMap N T)
    (h : ∀ a, g.toFun (u.toFun a) = v.toFun (f.toFun a)) :
    RLinearMap (coker f) (coker g) where
  toFun := Quotient.lift (fun x => proj g (v.toFun x)) (by
    rintro x y ⟨a, ha⟩
    exact Quotient.sound (s := rel g) ⟨u.toFun a, by rw [h, ha, v.map_add, mn]⟩)
  map_add x y := Quotient.inductionOn₂ x y fun a b => congrArg (proj g) (v.map_add a b)
  map_smul r x := Quotient.inductionOn x fun a => congrArg (proj g) (v.map_smul r a)

variable {n : Nat} {A B : PervGGM R n} (f : PervGGMMor A B)

private theorem inv0 (I : CubeIdx n) (i : Fin n)
    (x : (A.stalk (cubeSet I i false)).Carrier) :
    (f.comp (cubeSet I i false)).toFun ((A.invMon0 I i).toFun x) =
      (B.invMon0 I i).toFun ((f.comp (cubeSet I i false)).toFun x) := by
  have h := congrArg (f.comp (cubeSet I i false)).toFun (A.mon0_right I i x)
  rw [(f.comp _).map_add, f.comm_var, f.comm_can] at h
  have e := congrArg (B.invMon0 I i).toFun h
  rw [B.mon0_left] at e
  exact e

private theorem inv1 (I : CubeIdx n) (i : Fin n)
    (x : (A.stalk (cubeSet I i true)).Carrier) :
    (f.comp (cubeSet I i true)).toFun ((A.invMon1 I i).toFun x) =
      (B.invMon1 I i).toFun ((f.comp (cubeSet I i true)).toFun x) := by
  have h := congrArg (f.comp (cubeSet I i true)).toFun (A.mon1_right I i x)
  rw [(f.comp _).map_add, f.comm_can, f.comm_var] at h
  have e := congrArg (B.invMon1 I i).toFun h
  rw [B.mon1_left] at e
  exact e

private theorem valCast {I J : CubeIdx n} (h : I = J) (x : (ker (f.comp I)).Carrier) :
    (h ▸ x : (ker (f.comp J)).Carrier).1 = (h ▸ x.1 : (A.stalk J).Carrier) := by
  cases h
  rfl

private theorem restrictVal {p : RLinearMap M N} {q : RLinearMap P T}
    (u : RLinearMap M P) (v : RLinearMap N T)
    (h : ∀ a, q.toFun (u.toFun a) = v.toFun (p.toFun a)) (x : (ker p).Carrier) :
    ((restrict u v h).toFun x).1 = u.toFun x.1 := rfl

private def kernel : PervGGM R n where
  stalk I := ker (f.comp I)
  can I i := restrict (A.can I i) (B.can I i) (f.comm_can I i)
  var I i := restrict (A.var I i) (B.var I i) (f.comm_var I i)
  can_congr I J i h0 h1 x := Subtype.ext <| by
    simp only [restrictVal, valCast f]
    exact A.can_congr I J i h0 h1 x.1
  var_congr I J i h1 h0 x := Subtype.ext <| by
    simp only [restrictVal, valCast f]
    exact A.var_congr I J i h1 h0 x.1
  invMon0 I i := restrict (A.invMon0 I i) (B.invMon0 I i) (inv0 f I i)
  invMon1 I i := restrict (A.invMon1 I i) (B.invMon1 I i) (inv1 f I i)
  mon0_left I i x := Subtype.ext (A.mon0_left I i x.1)
  mon0_right I i x := Subtype.ext (A.mon0_right I i x.1)
  mon1_left I i x := Subtype.ext (A.mon1_left I i x.1)
  mon1_right I i x := Subtype.ext (A.mon1_right I i x.1)
  can_can_comm I i j hij a b c d x := Subtype.ext <| by
    simp only [restrictVal, valCast f]
    exact A.can_can_comm I i j hij a b c d x.1
  var_var_comm I i j hij a b c d x := Subtype.ext <| by
    simp only [restrictVal, valCast f]
    exact A.var_var_comm I i j hij a b c d x.1
  can_var_comm I i j hij a b c d x := Subtype.ext <| by
    simp only [restrictVal, valCast f]
    exact A.can_var_comm I i j hij a b c d x.1

private theorem hasKer :
    ∃ (K : PervGGM R n) (ι : PervGGMMor K A), IsKernelGGM f K ι := by
  let ι : PervGGMMor (kernel f) A :=
    ⟨fun _ => ⟨fun x => x.1, fun _ _ => rfl, fun _ _ => rfl⟩,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨kernel f, ι, fun I => ⟨fun _ _ h => Subtype.ext h, fun x => ?_⟩⟩
  constructor
  · exact fun h => ⟨⟨x, h⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact k.2

private def mk (p : RLinearMap M N) (y : N.Carrier) : (coker p).Carrier := proj p y

private theorem projCast {I J : CubeIdx n} (h : I = J) (x : (B.stalk I).Carrier) :
    (h ▸ mk (f.comp I) x : (coker (f.comp J)).Carrier) = mk (f.comp J) (h ▸ x) := by
  cases h
  rfl

private theorem descendProj {p : RLinearMap M N} {q : RLinearMap P T}
    (u : RLinearMap M P) (v : RLinearMap N T)
    (h : ∀ a, q.toFun (u.toFun a) = v.toFun (p.toFun a)) (x : N.Carrier) :
    (descend u v h).toFun (mk p x) = mk q (v.toFun x) := rfl

private theorem byProj {p : RLinearMap M N} {C : (coker p).Carrier → Prop}
    (x : (coker p).Carrier) (h : ∀ a, C (mk p a)) : C x :=
  Quotient.inductionOn x h

private def cokernel : PervGGM R n where
  stalk I := coker (f.comp I)
  can I i := descend (A.can I i) (B.can I i) (f.comm_can I i)
  var I i := descend (A.var I i) (B.var I i) (f.comm_var I i)
  can_congr I J i h0 h1 x := by
    induction x using byProj with | _ y =>
    simp only [descendProj, projCast f]
    exact congrArg (mk (f.comp _)) (B.can_congr I J i h0 h1 y)
  var_congr I J i h1 h0 x := by
    induction x using byProj with | _ y =>
    simp only [descendProj, projCast f]
    exact congrArg (mk (f.comp _)) (B.var_congr I J i h1 h0 y)
  invMon0 I i := descend (A.invMon0 I i) (B.invMon0 I i) (inv0 f I i)
  invMon1 I i := descend (A.invMon1 I i) (B.invMon1 I i) (inv1 f I i)
  mon0_left I i x := by
    induction x using byProj with | _ y => exact congrArg (mk (f.comp _)) (B.mon0_left I i y)
  mon0_right I i x := by
    induction x using byProj with | _ y => exact congrArg (mk (f.comp _)) (B.mon0_right I i y)
  mon1_left I i x := by
    induction x using byProj with | _ y => exact congrArg (mk (f.comp _)) (B.mon1_left I i y)
  mon1_right I i x := by
    induction x using byProj with | _ y => exact congrArg (mk (f.comp _)) (B.mon1_right I i y)
  can_can_comm I i j hij a b c d x := by
    induction x using byProj with | _ y =>
    simp only [descendProj, projCast f]
    exact congrArg (mk (f.comp _)) (B.can_can_comm I i j hij a b c d y)
  var_var_comm I i j hij a b c d x := by
    induction x using byProj with | _ y =>
    simp only [descendProj, projCast f]
    exact congrArg (mk (f.comp _)) (B.var_var_comm I i j hij a b c d y)
  can_var_comm I i j hij a b c d x := by
    induction x using byProj with | _ y =>
    simp only [descendProj, projCast f]
    exact congrArg (mk (f.comp _)) (B.can_var_comm I i j hij a b c d y)

private theorem hasCoker :
    ∃ (Q : PervGGM R n) (π : PervGGMMor B Q), IsCokernelGGM f Q π := by
  let π : PervGGMMor B (cokernel f) :=
    ⟨fun I => ⟨proj (f.comp I), fun _ _ => rfl, fun _ _ => rfl⟩,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨cokernel f, π, fun I => ⟨fun q => Quotient.exists_rep q, fun x => ?_⟩⟩
  change proj (f.comp I) x = proj (f.comp I) (B.stalk I).zero ↔ _
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Quotient.exact (s := rel (f.comp I)) h
    rw [nz, az] at ha
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact Quotient.sound (s := rel (f.comp I)) ⟨a, by rw [nz, az]⟩

private theorem subLoc (h : IsLocalSystemGGM B)
    (inj : ∀ I x y, (f.comp I).toFun x = (f.comp I).toFun y → x = y) :
    IsLocalSystemGGM A := by
  intro I hi x
  apply inj I
  rw [h I hi ((f.comp I).toFun x), mz]

private theorem quotLoc (h : IsLocalSystemGGM A)
    (surj : ∀ I y, ∃ x, (f.comp I).toFun x = y) : IsLocalSystemGGM B := by
  intro I hi y
  obtain ⟨x, rfl⟩ := surj I y
  rw [h I hi x, mz]

private theorem hartogs (K : KSContext) {S L U : K.ShObj}
    {α : K.ShHom S L} {β : K.ShHom L U} (hk : K.IsKerOf α β)
    (hl : K.IsLocSys L) (hu : K.IsMono (K.eta U)) : K.IsLocSys S := by
  obtain ⟨i, il, ir⟩ := K.hartogs_iso L hl
  have hm := K.ker_mono hk
  apply K.hartogs_sub_loc α hl hm
  have hz : K.sComp β (K.sComp i (K.jPushMor α)) = K.sZero (K.jPush S) U := by
    apply K.mono_cancel hu
    rw [K.sComp_zero, ← K.sComp_assoc, ← K.eta_nat β, K.sComp_assoc,
      ← K.sComp_assoc (K.eta L), ir, K.sId_comp, ← K.jPush_comp,
      K.ker_comp_zero hk, K.jPush_zero]
  obtain ⟨j, hj⟩ := K.ker_lift _ hk hz
  refine ⟨j, ?_, ?_⟩
  · apply K.mono_cancel hm
    rw [K.sComp_id, ← K.sComp_assoc, hj, K.sComp_assoc, K.eta_nat,
      ← K.sComp_assoc, il, K.sId_comp]
  · apply K.mono_cancel (K.jPush_mono hm)
    rw [K.sComp_id, ← K.sComp_assoc, K.eta_nat, K.sComp_assoc, hj,
      ← K.sComp_assoc, ir, K.sId_comp]

private theorem triangles (K : KSContext) (A B : K.DObj) (L : K.ShObj)
    (f : K.DHom A (K.locObj L)) (g : K.DHom (K.locObj L) B)
    (h : K.DHom B (K.shift A)) (ht : K.DistTri f g h)
    (ha : K.InPerv A) (hb : K.InPerv B) (hl : K.IsLocSys L) :
    K.IsInLoc A ∧ K.IsInLoc B := by
  have hs := hartogs K (K.les_perv_bot ht ha.1 hb.1) hl (K.cosupport_eta_mono B hb.2)
  obtain ⟨C, D, u, q, r, v, w, hd, t₁, t₂, hc, hz⟩ :=
    K.trunc_and_purity f ha.1 ha.2 hl hs
  obtain ⟨a, b, c, t⟩ := K.octahedral t₁ t₂ ht
  rw [hz a] at t
  obtain ⟨⟨s, he⟩, splitIso⟩ := K.split_zero t
  have zero := K.perv_ortho C (K.perv_shift_le C (K.perv_retract_le c s he hb.1)) hc
  obtain ⟨bi, hbi, hib⟩ := splitIso zero
  obtain ⟨ui, hui, hiu⟩ := K.iso_of_zero_cone t₁ zero
  exact ⟨⟨_, hs, ui, u, hiu, hui⟩, ⟨D, hd, bi, b, hib, hbi⟩⟩

private def ev (k : Nat) : freeInfZMod.Carrier → Int :=
  Quotient.lift (fun a : FinSuppZ => a.val k)
    (fun _ _ (h : finSuppZRel _ _) => h k)

private theorem evStep (k : Nat) (r : intRing.Carrier) (x y : freeInfZMod.Carrier) :
    ev k (freeInfZMod.add (freeInfZMod.smul r x) y) = (r : Int) * ev k x + ev k y := by
  induction x using Quotient.inductionOn with | _ a =>
  induction y using Quotient.inductionOn with | _ b =>
  rfl

private theorem bounded (xs : List freeInfZMod.Carrier) :
    ∃ b : Nat, ∀ k, b ≤ k → ∀ rs : List intRing.Carrier,
      ev k ((List.zipWith freeInfZMod.smul rs xs).foldr freeInfZMod.add freeInfZMod.zero) = 0 := by
  induction xs with
  | nil => exact ⟨0, fun _ _ rs => by cases rs <;> rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := ih
    induction x using Quotient.inductionOn with | _ a =>
    refine ⟨max a.bound b, fun k hk rs => ?_⟩
    cases rs with
    | nil => rfl
    | cons r rs =>
      have hx : ev k (Quotient.mk finSuppZSetoid a) = 0 :=
        a.vanish k (Nat.le_trans (Nat.le_max_left _ _) hk)
      have ht := hb k (Nat.le_trans (Nat.le_max_right _ _) hk) rs
      refine (evStep k r (Quotient.mk finSuppZSetoid a)
        ((List.zipWith freeInfZMod.smul rs xs).foldr freeInfZMod.add freeInfZMod.zero)).trans ?_
      rw [hx, ht, Int.mul_zero, Int.zero_add]

private theorem infiniteRank : ¬ freeInfZMod.IsFinitelyGenerated := by
  rintro ⟨xs, hs⟩
  obtain ⟨b, hb⟩ := bounded xs
  let e : FinSuppZ := ⟨fun k => if k = b then 1 else 0, b + 1,
    fun k hk => if_neg (by omega)⟩
  obtain ⟨rs, _, he⟩ := hs (Quotient.mk finSuppZSetoid e)
  have bad := (congrArg (ev b) he).trans (hb b (Nat.le_refl _) rs)
  change (if b = b then (1 : Int) else 0) = 0 at bad
  rw [if_pos rfl] at bad
  exact (by decide : (1 : Int) ≠ 0) bad

private def top : CubeIdx 1 := fun _ => true

private theorem vertices (I : CubeIdx 1) : I = cubeEmpty 1 ∨ I = top := by
  have he (j : Fin 1) : I j = I 0 := congrArg I (Fin.ext (by omega))
  cases h : I 0 with
  | false => exact Or.inl (funext fun j => (he j).trans h)
  | true => exact Or.inr (funext fun j => (he j).trans h)

private theorem localOne (X : PervGGM intRing 1) (h : (X.stalk top).IsZero) :
    IsLocalSystemGGM X := by
  intro I hi
  rw [(vertices I).resolve_left hi]
  exact h

private theorem nonlocalOne (X : PervGGM intRing 1) (x : (X.stalk top).Carrier)
    (h : x ≠ (X.stalk top).zero) : ¬ IsLocalSystemGGM X :=
  fun l => h (l top (fun e => Bool.noConfusion (congrFun e 0)) x)

private def chooseMap {X Y X' Y' : RMod R} (a : RLinearMap X X') (b : RLinearMap Y Y') :
    ∀ t : Bool, RLinearMap (if t then Y else X) (if t then Y' else X')
  | false => a
  | true => b

private def morph {X Y X' Y' : RMod R}
    {u : RLinearMap X Y} {v : RLinearMap Y X}
    {s : RLinearMap X X} {t : RLinearMap Y Y} {p q r w}
    {u' : RLinearMap X' Y'} {v' : RLinearMap Y' X'}
    {s' : RLinearMap X' X'} {t' : RLinearMap Y' Y'} {p' q' r' w'}
    (a : RLinearMap X X') (b : RLinearMap Y Y')
    (hu : ∀ x, b.toFun (u.toFun x) = u'.toFun (a.toFun x))
    (hv : ∀ y, a.toFun (v.toFun y) = v'.toFun (b.toFun y)) :
    PervGGMMor (mkPerv1 X Y u v s t p q r w) (mkPerv1 X' Y' u' v' s' t' p' q' r' w') where
  comp I := chooseMap a b (I 0)
  comm_can I i := by
    have e : i = 0 := Fin.ext (by omega)
    subst i
    exact hu
  comm_var I i := by
    have e : i = 0 := Fin.ext (by omega)
    subst i
    exact hv

private def intoZ : RLinearMap (zeroRMod intRing) intMod :=
  ⟨fun _ => 0, fun _ _ => rfl, fun r _ => (Int.mul_zero r).symm⟩

private def outZ : RLinearMap intMod (zeroRMod intRing) :=
  ⟨fun _ => PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩

private def first : RLinearMap intMod int2Mod :=
  ⟨fun x => (x, 0), fun _ _ => rfl, fun r _ => Prod.ext rfl (Int.mul_zero r).symm⟩

private def second : RLinearMap int2Mod intMod :=
  ⟨fun x => x.2, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem leftExact : IsShortExactMod intoZ (RLinearMap.id intMod) :=
  ⟨fun _ _ _ => rfl, fun z => ⟨z, rfl⟩,
    fun _ => ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩⟩

private theorem rightExact : IsShortExactMod (RLinearMap.id intMod) outZ :=
  ⟨fun _ _ h => h, fun _ => ⟨(0 : Int), rfl⟩,
    fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩⟩

private theorem pairExact : IsShortExactMod first second :=
  ⟨fun _ _ h => congrArg (@Prod.fst Int Int) h, fun z => ⟨(0, z), rfl⟩,
    fun p => ⟨fun h => ⟨p.1, Prod.ext rfl h.symm⟩,
      fun ⟨_, h⟩ => (congrArg (@Prod.snd Int Int) h).symm⟩⟩

private theorem skySequence :
    ∃ (i : PervGGMMor skyZPerv jShriekZPerv) (p : PervGGMMor jShriekZPerv constZLoc),
      IsShortExactGGM i p := by
  let i : PervGGMMor skyZPerv jShriekZPerv :=
    morph intoZ (RLinearMap.id intMod) (fun _ => rfl) (fun _ => rfl)
  let p : PervGGMMor jShriekZPerv constZLoc :=
    morph (RLinearMap.id intMod) outZ (fun _ => rfl) (fun _ => rfl)
  refine ⟨i, p, fun I => ?_⟩
  rcases vertices I with rfl | rfl
  · exact leftExact
  · exact rightExact

private theorem unipSequence :
    ∃ (i : PervGGMMor constZLoc unipICPerv) (p : PervGGMMor unipICPerv jShriekZPerv),
      IsShortExactGGM i p := by
  let i : PervGGMMor constZLoc unipICPerv :=
    morph first intoZ (fun _ => rfl) (fun _ => rfl)
  let p : PervGGMMor unipICPerv jShriekZPerv :=
    morph second (RLinearMap.id intMod) (fun _ => rfl) (fun _ => rfl)
  refine ⟨i, p, fun I => ?_⟩
  rcases vertices I with rfl | rfl
  · exact pairExact
  · exact leftExact

end CubeProof

open CubeProof

theorem OMA.solution : type_of% @OMA.S_mo_429447.main := by
  refine ⟨?_, ?_, localOne infRankLoc (fun _ => rfl), infiniteRank, ?_⟩
  · intro R n
    refine ⟨fun _ _ f => ⟨hasKer f, hasCoker f⟩, ?_, ?_, ?_⟩
    · intro A B C f g h
      constructor
      · exact fun hb => ⟨subLoc f hb (fun I => (h I).1), quotLoc g hb (fun I => (h I).2.1)⟩
      · rintro ⟨ha, hc⟩ I hi y
        obtain ⟨x, rfl⟩ := ((h I).2.2 y).mp (hc I hi _)
        rw [ha I hi x, mz]
    · intro A B f K i Q p ha hb hk hq
      exact ⟨subLoc i ha (fun I => (hk I).1), quotLoc p hb (fun I => (hq I).1)⟩
    · intro M hm i x
      have ne : cubeSet (cubeEmpty n) i true ≠ cubeEmpty n := by
        intro e
        have h := congrFun e i
        simp [cubeSet, cubeEmpty] at h
      rw [hm _ ne ((M.can (cubeEmpty n) i).toFun x), mz, az]
  · intro K
    refine ⟨?_, triangles K⟩
    intro L D E f g h t hl hd
    obtain ⟨hz, he⟩ := K.les_ext_loc t hl hd
    have hs := K.isLocSys_ext _ _ hl hd he
    exact ⟨_, hs, K.iso_locObj_of_concentrated E hs hz⟩
  · have hc := localOne constZLoc (fun _ => rfl)
    have hj := nonlocalOne jShriekZPerv (1 : Int) (by decide : (1 : Int) ≠ 0)
    have hu := nonlocalOne unipICPerv (1 : Int) (by decide : (1 : Int) ≠ 0)
    obtain ⟨i, p, h⟩ := skySequence
    obtain ⟨j, q, e⟩ := unipSequence
    exact ⟨⟨i, p, h, hj, hc⟩, ⟨j, q, e, hc, hu, hj⟩⟩
