import OMAStatements.S_mo_508874

namespace OMA.P_mo_508874

open OMA.S_mo_508874

private theorem add_zero {K : CRing} (M : KMod K) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem add_neg {K : CRing} (M : KMod K) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem neg_zero {K : CRing} (M : KMod K) : M.neg M.zero = M.zero := by
  simpa only [add_zero] using M.add_left_neg M.zero

private theorem sub_zero_iff {K : CRing} (M : KMod K) (x y : M.carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun z => M.add z y) h
    change M.add (M.add x (M.neg y)) y = M.add M.zero y at e
    simpa only [M.add_assoc, M.add_left_neg, add_zero, M.zero_add] using e
  · rintro rfl
    exact add_neg M x

private theorem map_zero {K : CRing} {M N : KMod K} (f : M.carrier → N.carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) : f M.zero = N.zero := by
  have h := hf M.zero M.zero
  rw [M.zero_add] at h
  have e := congrArg (N.add (N.neg (f M.zero))) h
  simpa only [← N.add_assoc, N.add_left_neg, N.zero_add] using e.symm

private theorem map_neg {K : CRing} {M N : KMod K} (f : M.carrier → N.carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (x : M.carrier) :
    f (M.neg x) = N.neg (f x) := by
  have h : N.add (f (M.neg x)) (f x) = N.zero := by
    rw [← hf, M.add_left_neg, map_zero f hf]
  have e := congrArg (fun z => N.add z (N.neg (f x))) h
  change N.add (N.add (f (M.neg x)) (f x)) (N.neg (f x)) =
    N.add N.zero (N.neg (f x)) at e
  simpa only [N.add_assoc, add_neg, add_zero, N.zero_add] using e

private theorem map_sub_zero_iff {K : CRing} {M N : KMod K} (f : M.carrier → N.carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (x y : M.carrier) :
    f (M.add x (M.neg y)) = N.zero ↔ f x = f y := by
  rw [hf, map_neg f hf]
  exact sub_zero_iff N _ _

private def scalarMod (K : CRing) : KMod K where
  carrier := K.carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  add_left_neg := K.add_left_neg
  one_smul := K.one_mul
  mul_smul := K.mul_assoc
  smul_add := K.left_distrib
  add_smul := by
    intro r s x
    rw [K.mul_comm (K.add r s) x, K.left_distrib, K.mul_comm x r, K.mul_comm x s]

private theorem mul_zero {K : CRing} (a : K.carrier) : K.mul a K.zero = K.zero :=
  map_zero (M := scalarMod K) (N := scalarMod K) (K.mul a) (K.left_distrib a)

private theorem stackRel {K : CRing} (D : DMCoarseChowData K) (a b : D.A_stack_k.carrier) :
    StackNumRel D a b ↔ ∀ c, D.interDeg a c = D.interDeg b c := by
  constructor <;> intro h c
  · exact (map_sub_zero_iff (N := scalarMod K) (fun x => D.interDeg x c)
      (fun x y => D.interDeg_add_left x y c) a b).mp (h c)
  · exact (map_sub_zero_iff (N := scalarMod K) (fun x => D.interDeg x c)
      (fun x y => D.interDeg_add_left x y c) a b).mpr (h c)

private theorem compRel {K : CRing} (D : DMCoarseChowData K) (b c : D.A_stack_c.carrier) :
    CompNumRel D b c ↔ ∀ a, D.interDeg a b = D.interDeg a c := by
  constructor <;> intro h a
  · exact (map_sub_zero_iff (N := scalarMod K) (D.interDeg a)
      (D.interDeg_add_right a) b c).mp (h a)
  · exact (map_sub_zero_iff (N := scalarMod K) (D.interDeg a)
      (D.interDeg_add_right a) b c).mpr (h a)

private theorem coarseRel_push {K : CRing} (D : DMCoarseChowData K) (a b : D.A_stack_k.carrier) :
    CoarseNumRel D (D.piPush.toHom.fn a) (D.piPush.toHom.fn b) ↔
      IsCoarseNumTriv D (D.piPush.toHom.fn (D.A_stack_k.add a (D.A_stack_k.neg b))) := by
  unfold CoarseNumRel
  rw [D.piPush.toHom.map_add, map_neg D.piPush.toHom.fn D.piPush.toHom.map_add]

private theorem coarse_iff_pull {K : CRing} (D : DMCoarseChowData K) (a : D.A_stack_k.carrier) :
    IsCoarseNumTriv D (D.piPush.toHom.fn a) ↔
      ∀ c, D.interDeg a (D.piPull.fn c) = K.zero := by
  constructor
  · intro h c
    have e := h c
    rw [D.proj_formula] at e
    have he := congrArg (K.mul D.degFactorInv) e
    simpa only [← K.mul_assoc, D.degFactor_inv, K.one_mul, mul_zero] using he
  · intro h c
    rw [D.proj_formula, h c, mul_zero]

private theorem stack_imp_coarse {K : CRing} (D : DMCoarseChowData K)
    (a : D.A_stack_k.carrier) (h : IsStackNumTriv D a) :
    IsCoarseNumTriv D (D.piPush.toHom.fn a) :=
  (coarse_iff_pull D a).mpr (fun c => h (D.piPull.fn c))

private theorem coarse_imp_stack {K : CRing} (D : DMCoarseChowData K)
    (hs : ∀ b : D.A_stack_c.carrier, ∃ c : D.Op_coarse_k.carrier, D.piPull.fn c = b)
    (a : D.A_stack_k.carrier) (h : IsCoarseNumTriv D (D.piPush.toHom.fn a)) :
    IsStackNumTriv D a := by
  intro b
  obtain ⟨c, rfl⟩ := hs b
  exact (coarse_iff_pull D a).mp h c

private def quotientMap {K : CRing} (D : DMCoarseChowData K) : NInt D → NOp D :=
  Quot.lift (fun a => Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn a))
    (fun a b h => Quot.sound ((coarseRel_push D a b).mpr (stack_imp_coarse D _ h)))

private def row {K : CRing} (D : DMCoarseChowData K) (a : D.A_stack_k.carrier) :
    NIntComp D → K.carrier :=
  Quot.lift (D.interDeg a) (fun b c h => (compRel D b c).mp h a)

private theorem row_eq {K : CRing} (D : DMCoarseChowData K)
    {a b : D.A_stack_k.carrier} (h : StackNumRel D a b) : row D a = row D b :=
  funext (Quot.ind (fun c => (stackRel D a b).mp h c))

private def intPair {K : CRing} (D : DMCoarseChowData K) : NInt D → NIntComp D → K.carrier :=
  Quot.lift (row D) (fun _ _ h => row_eq D h)

private def opPair {K : CRing} (D : DMCoarseChowData K)
    (h : ∀ a, IsCoarseNumTriv D (D.piPush.toHom.fn a) → IsStackNumTriv D a) :
    NOp D → NIntComp D → K.carrier :=
  Quot.lift (fun x => row D (D.piPush.invHom.fn x)) (by
    intro x y he
    apply row_eq
    apply h
    apply (coarseRel_push D _ _).mp
    simpa only [D.piPush.right_inv] using he)

private theorem opPair_mk {K : CRing} (D : DMCoarseChowData K)
    (h : ∀ a, IsCoarseNumTriv D (D.piPush.toHom.fn a) → IsStackNumTriv D a)
    (a : D.A_stack_k.carrier) (b : D.A_stack_c.carrier) :
    opPair D h (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn a))
      (Quot.mk (CompNumRel D) b) = D.interDeg a b := by
  change D.interDeg (D.piPush.invHom.fn (D.piPush.toHom.fn a)) b = _
  rw [D.piPush.left_inv]

private theorem opPair_converse {K : CRing} (D : DMCoarseChowData K)
    (p : NOp D → NIntComp D → K.carrier)
    (hp : ∀ a b, p (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn a))
      (Quot.mk (CompNumRel D) b) = D.interDeg a b)
    (a : D.A_stack_k.carrier) (h : IsCoarseNumTriv D (D.piPush.toHom.fn a)) :
    IsStackNumTriv D a := by
  intro b
  have he : Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn a) =
      Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn D.A_stack_k.zero) := by
    apply Quot.sound
    apply (coarseRel_push D _ _).mpr
    simpa only [neg_zero, add_zero] using h
  have hv := hp a b
  rw [he, hp] at hv
  exact hv.symm.trans (map_zero (N := scalarMod K) (fun x => D.interDeg x b)
    (fun x y => D.interDeg_add_left x y b))

private theorem opPair_separates {K : CRing} (D : DMCoarseChowData K)
    (h : ∀ a, IsCoarseNumTriv D (D.piPush.toHom.fn a) → IsStackNumTriv D a) :
    ∀ x y : NOp D, (∀ z : NIntComp D, opPair D h x z = opPair D h y z) → x = y := by
  intro x y
  induction x using Quot.ind
  rename_i u
  induction y using Quot.ind
  rename_i v
  intro he
  apply Quot.sound
  have hr : StackNumRel D (D.piPush.invHom.fn u) (D.piPush.invHom.fn v) :=
    (stackRel D _ _).mpr (fun b => he (Quot.mk (CompNumRel D) b))
  have hc := (coarseRel_push D _ _).mpr (stack_imp_coarse D _ hr)
  simpa only [D.piPush.right_inv] using hc

private def scalarId (K : CRing) : KModHom (scalarMod K) (scalarMod K) where
  fn := id
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def scalarZero (K : CRing) : KModHom (scalarMod K) (scalarMod K) where
  fn := fun _ => K.zero
  map_add := fun _ _ => (K.zero_add K.zero).symm
  map_smul := fun r _ => (mul_zero r).symm

private def f3Two : f3Ring.carrier := ⟨2, by decide⟩

private def f3Datum (p : KModHom (scalarMod f3Ring) (scalarMod f3Ring)) :
    DMCoarseChowData f3Ring where
  A_stack_k := scalarMod f3Ring
  A_stack_c := scalarMod f3Ring
  A_coarse_k := scalarMod f3Ring
  Op_coarse_k := scalarMod f3Ring
  piPush := ⟨scalarId f3Ring, scalarId f3Ring, fun _ => rfl, fun _ => rfl⟩
  piPull := p
  interDeg := f3Ring.mul
  interDeg_add_left := (scalarMod f3Ring).add_smul
  interDeg_add_right := f3Ring.left_distrib
  interDeg_smul_left := f3Ring.mul_assoc
  interDeg_smul_right := by
    intro r a b
    exact (f3Ring.mul_assoc a r b).symm.trans
      ((congrArg (fun x => f3Ring.mul x b) (f3Ring.mul_comm a r)).trans
        (f3Ring.mul_assoc r a b))
  opDeg := fun c a => f3Ring.mul f3Two (f3Ring.mul a (p.fn c))
  opDeg_add_right := by
    intro c a b
    exact (congrArg (f3Ring.mul f3Two) ((scalarMod f3Ring).add_smul a b (p.fn c))).trans
      (f3Ring.left_distrib f3Two _ _)
  degFactor := f3Two
  degFactorInv := f3Two
  degFactor_inv := rfl
  proj_formula := fun _ _ => rfl

end OMA.P_mo_508874

open OMA.S_mo_508874 OMA.P_mo_508874 in
theorem OMA.solution : type_of% @OMA.S_mo_508874.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K D
    refine ⟨stack_imp_coarse D, ⟨quotientMap D, fun _ => rfl, ?_⟩,
      ⟨intPair D, fun _ _ => rfl, ?_, ?_⟩⟩
    · intro y
      induction y using Quot.ind
      rename_i z
      refine ⟨Quot.mk (StackNumRel D) (D.piPush.invHom.fn z), ?_⟩
      exact congrArg (Quot.mk (CoarseNumRel D)) (D.piPush.right_inv z)
    · intro x y
      induction x using Quot.ind
      rename_i a
      induction y using Quot.ind
      rename_i b
      intro h
      exact Quot.sound ((stackRel D a b).mpr (fun c => h (Quot.mk (CompNumRel D) c)))
    · intro x y
      induction x using Quot.ind
      rename_i b
      induction y using Quot.ind
      rename_i c
      intro h
      exact Quot.sound ((compRel D b c).mpr (fun a => h (Quot.mk (StackNumRel D) a)))
  · intro K D
    refine ⟨⟨fun h => ⟨opPair D h, opPair_mk D h⟩, ?_⟩, ⟨?_, ?_⟩, coarse_imp_stack D⟩
    · rintro ⟨p, hp⟩
      exact opPair_converse D p hp
    · exact fun h a ha => h a ((coarse_iff_pull D a).mpr ha)
    · exact fun h a ha => h a ((coarse_iff_pull D a).mp ha)
  · let D := f3Datum (scalarId f3Ring)
    have h := coarse_imp_stack D (fun b => ⟨b, rfl⟩)
    refine ⟨D, fun a => ⟨h a, stack_imp_coarse D a⟩,
      opPair D h, opPair_mk D h, opPair_separates D h, ?_⟩
    refine ⟨Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn f3Ring.one),
      Quot.mk (CompNumRel D) f3Ring.one, ?_⟩
    change (1 : Fin 3) ≠ 0
    decide
  · let D := f3Datum (scalarZero f3Ring)
    have hc : IsCoarseNumTriv D (D.piPush.toHom.fn f3Ring.one) := fun _ => rfl
    have hn : ¬ IsStackNumTriv D f3Ring.one := by
      intro h
      have he := h f3Ring.one
      change (1 : Fin 3) = 0 at he
      exact (by decide : (1 : Fin 3) ≠ 0) he
    refine ⟨D, ⟨f3Ring.one, hc, hn⟩, ?_⟩
    rintro ⟨p, hp⟩
    exact hn (opPair_converse D p hp f3Ring.one hc)
