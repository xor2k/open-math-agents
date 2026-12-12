import OMAStatements.S_mo_310736
import Mathlib.Data.Fin.Basic

open OMA.S_mo_310736
namespace Comparison
variable {G : Type} [Group G] {A B D T M : GMod G} {m : Nat}
  {C P Q : AugChainComplex G}

def comp (f : GModHom B D) (g : GModHom A B) : GModHom A D where
  toFun x := f.toFun (g.toFun x)
  map_zero := by rw [g.map_zero, f.map_zero]
  map_add x y := by rw [g.map_add, f.map_add]
  map_neg x := by rw [g.map_neg, f.map_neg]
  map_act a x := by rw [g.map_act, f.map_act]

lemma az (x : A.carrier) : A.add x A.zero = x := by rw [A.add_comm, A.zero_add]

lemma cancel {x y : A.carrier} : A.add x (A.neg y) = A.zero ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun z => A.add z y) h
    rwa [A.add_assoc, A.neg_add_cancel, az, A.zero_add] at e
  · rintro rfl
    rw [A.add_comm, A.neg_add_cancel]

lemma negEq {x y : A.carrier} (h : A.add x y = A.zero) : x = A.neg y := by
  have e := congrArg (fun z => A.add z (A.neg y)) h
  rw [A.add_assoc, cancel.mpr rfl, az, A.zero_add] at e
  exact e

lemma swap (x y z w : A.carrier) :
    A.add (A.add x y) (A.add z w) = A.add (A.add x z) (A.add y w) := by
  rw [A.add_assoc, ← A.add_assoc y, A.add_comm y z, A.add_assoc z, A.add_assoc]

lemma na (x y : A.carrier) : A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  symm
  apply negEq
  rw [swap, A.neg_add_cancel, A.neg_add_cancel, A.zero_add]

lemma actNeg (g : G) (x : A.carrier) : A.act g (A.neg x) = A.neg (A.act g x) := by
  apply negEq
  rw [← A.act_add, A.neg_add_cancel]
  have h := A.act_add g A.zero A.zero
  rw [A.zero_add] at h
  have e := congrArg (A.add (A.neg (A.act g A.zero))) h
  rw [A.neg_add_cancel, ← A.add_assoc, A.neg_add_cancel, A.zero_add] at e
  exact e.symm

def diff (f g : GModHom A B) : GModHom A B where
  toFun x := B.add (f.toFun x) (B.neg (g.toFun x))
  map_zero := by rw [f.map_zero, g.map_zero, cancel.mpr rfl]
  map_add x y := by rw [f.map_add, g.map_add, na, swap]
  map_neg x := by rw [f.map_neg, g.map_neg, na]
  map_act a x := by rw [f.map_act, g.map_act, B.act_add, actNeg]

def restrict (S : GModSub B) (f : GModHom A B) (h : ∀ x, S.mem (f.toFun x)) :
    GModHom A S.toGMod where
  toFun x := ⟨_, h x⟩
  map_zero := Subtype.ext f.map_zero
  map_add x y := Subtype.ext (f.map_add x y)
  map_neg x := Subtype.ext (f.map_neg x)
  map_act a x := Subtype.ext (f.map_act a x)

lemma liftKer (hp : IsProjective A) (d : GModHom B D) (p : GModHom T B)
    (ex : ∀ x, d.toFun x = D.zero ↔ ∃ y, p.toFun y = x)
    (f : GModHom A B) (h : ∀ x, d.toFun (f.toFun x) = D.zero) :
    ∃ g : GModHom A T, ∀ x, p.toFun (g.toFun x) = f.toFun x := by
  obtain ⟨g,hg⟩ := hp _ _ (restrict d.ker p (fun y => (ex _).mpr ⟨y,rfl⟩))
    (fun b => by
      obtain ⟨y,hy⟩ := (ex b.val).mp b.property
      exact ⟨y,Subtype.ext hy⟩) (restrict d.ker f h)
  exact ⟨g, fun x => congrArg Subtype.val (hg x)⟩

variable (E : YonedaExt G M m)

def closed : (q : Nat) → (h : q ≤ m) → (E.low ⟨q,Nat.lt_succ_of_le h⟩).carrier → Prop
  | 0, _ => fun x => E.aug.toFun x = (trivZMod G).zero
  | q+1, h => fun x => (E.dLow ⟨q,h⟩).toFun x = (E.low ⟨q,Nat.lt_succ_of_lt h⟩).zero

lemma up (hp : IsProjective A) (q : Nat) (h : q < m)
    (f : GModHom A (E.low ⟨q,Nat.lt_succ_of_lt h⟩))
    (hf : ∀ x, closed E q (Nat.le_of_lt h) (f.toFun x)) :
    ∃ g : GModHom A (E.low ⟨q+1,Nat.succ_lt_succ h⟩), ∀ x, (E.dLow ⟨q,h⟩).toFun (g.toFun x) = f.toFun x := by
  cases q with
  | zero => exact liftKer hp _ _ (E.exact_zero_succ h) f hf
  | succ q => exact liftKer hp _ _ (E.exact_low q h) f hf

lemma lastUp (hp : IsProjective A) (f : GModHom A (E.low (Fin.last m)))
    (hf : ∀ x, closed E m (Nat.le_refl _) (f.toFun x)) :
    ∃ g : GModHom A E.top, ∀ x, E.dTop.toFun (g.toFun x) = f.toFun x := by
  cases m with
  | zero => exact liftKer hp E.aug E.dTop (E.exact_zero_base rfl) f hf
  | succ q => exact liftKer hp (E.dLow ⟨q,Nat.lt_succ_self _⟩) E.dTop (E.exact_mid_top (Nat.zero_lt_succ _)) f hf

lemma nz (A : GMod G) : A.neg A.zero = A.zero := by
  have e := A.neg_add_cancel A.zero
  rwa [az] at e

def Good (P : AugChainComplex G) (q : Nat) (h : q ≤ m) :=
  { f : GModHom (P.obj q) (E.low ⟨q,Nat.lt_succ_of_le h⟩) //
    ∀ x, closed E q h (f.toFun ((P.d q).toFun x)) }

lemma existsLift (hp : IsProjectiveResolution P) : Nonempty (ExtLift P E) := by
  obtain ⟨a,ha⟩ := hp.1 0 _ _ E.aug E.aug_surj P.aug
  let base : ∀ h, Good E P 0 h := fun _ => ⟨a, fun x => (ha _).trans (P.aug_comp_d x)⟩
  have step : ∀ q (h : q < m) (f : Good E P q (Nat.le_of_lt h)),
      ∃ g : Good E P (q+1) h, ∀ x, (E.dLow ⟨q,h⟩).toFun (g.val.toFun x) =
        f.val.toFun ((P.d q).toFun x) := by
    intro q h f
    obtain ⟨g,hg⟩ := up E (hp.1 _) q h (comp f.val (P.d q)) f.property
    refine ⟨⟨g, ?_⟩, hg⟩
    intro x
    exact (hg _).trans ((congrArg f.val.toFun (P.d_comp_d q x)).trans f.val.map_zero)
  let F : ∀ q h, Good E P q h := Nat.rec (motive := fun q => ∀ h, Good E P q h)
    base (fun q prev h => Classical.choose (step q h (prev (Nat.le_of_lt h))))
  let b := F m (Nat.le_refl _)
  obtain ⟨t,ht⟩ := lastUp E (hp.1 _) (comp b.val (P.d m)) b.property
  obtain ⟨c,hc⟩ := liftKer (hp.1 _) E.dTop E.incl E.exact_top (comp t (P.d (m+1)))
    (fun x => (ht _).trans ((congrArg b.val.toFun (P.d_comp_d m x)).trans b.val.map_zero))
  refine ⟨⟨fun i => (F i.val (Nat.le_of_lt_succ i.isLt)).val, t, ha, ?_, ht, ⟨c,?_⟩, hc⟩⟩
  · intro i
    exact Classical.choose_spec (step i.val i.isLt (F _ (Nat.le_of_lt i.isLt)))
  · intro x
    apply E.incl_inj
    rw [hc, E.incl.map_zero]
    change t.toFun ((P.d (m+1)).toFun ((P.d (m+2)).toFun x)) = _
    rw [P.d_comp_d, t.map_zero]

variable {E} (L R : ExtLift P E)

lemma residual (hp : IsProjectiveResolution P) (q : Nat) (h : q ≤ m) :
    ∃ r : GModHom (P.obj q) (E.low ⟨q,Nat.lt_succ_of_le h⟩),
      (∀ x, closed E q h (r.toFun x)) ∧
      ∀ x, r.toFun ((P.d q).toFun x) =
        (diff (L.mapLow ⟨q,Nat.lt_succ_of_le h⟩) (R.mapLow ⟨q,Nat.lt_succ_of_le h⟩)).toFun
          ((P.d q).toFun x) := by
  induction q with
  | zero =>
    refine ⟨diff (L.mapLow 0) (R.mapLow 0), ?_, fun _ => rfl⟩
    intro x
    simp only [closed, diff, E.aug.map_add, E.aug.map_neg, cancel]
    exact (L.aug_comm x).trans (R.aug_comm x).symm
  | succ q ih =>
    obtain ⟨r,hr,he⟩ := ih (Nat.le_of_lt h)
    obtain ⟨s,hs⟩ := up E (hp.1 _) q h r hr
    let i : Fin m := ⟨q,h⟩
    let f := diff (L.mapLow i.succ) (R.mapLow i.succ)
    refine ⟨diff f (comp s (P.d q)), ?_, ?_⟩
    · intro x
      change (E.dLow i).toFun ((E.low i.succ).add (f.toFun x)
        ((E.low i.succ).neg (s.toFun ((P.d q).toFun x)))) = _
      rw [(E.dLow i).map_add, (E.dLow i).map_neg]
      apply cancel.mpr
      refine Eq.trans ?_ ((hs _).trans (he x)).symm
      unfold f
      simp only [diff, (E.dLow i).map_add, (E.dLow i).map_neg, L.low_comm, R.low_comm]
      rfl
    · intro x
      simp only [diff, comp, P.d_comp_d, s.map_zero, nz, az]
      rfl

lemma uniqueClass (hp : IsProjectiveResolution P) :
    cohomClass L.cocycle = cohomClass R.cocycle := by
  obtain ⟨r, hr, he⟩ := residual L R hp m (Nat.le_refl _)
  obtain ⟨s,hs⟩ := lastUp E (hp.1 _) r hr
  let f := diff (diff L.mapTop R.mapTop) (comp s (P.d m))
  have hf : ∀ x, E.dTop.toFun (f.toFun x) = (E.low (Fin.last m)).zero := by
    intro x
    simp only [f, diff, comp, E.dTop.map_add, E.dTop.map_neg, cancel, L.top_comm, R.top_comm, hs, he]
    rfl
  obtain ⟨a,ha⟩ := liftKer (hp.1 _) E.dTop E.incl E.exact_top f hf
  apply Quot.sound
  refine ⟨a, fun x => E.incl_inj _ _ ?_⟩
  rw [E.incl.map_add, E.incl.map_neg, L.incl_cocycle, R.incl_cocycle, ha]
  simp only [f, diff, comp, P.d_comp_d, s.map_zero, nz, az]

lemma effective {X : Type} {r : X → X → Prop} (re : ∀ a, r a a)
    (sub : ∀ a b c, r a c → r b c → r a b) {x y : X}
    (h : Quot.mk r x = Quot.mk r y) : r x y := by
  have sy : ∀ a b, r a b → r b a := fun a b e => sub b a b (re b) e
  exact @Quotient.exact X ⟨r, ⟨re, fun {a b} => sy a b,
    fun {a b c} e f => sub a c b e (sy b c f)⟩⟩ x y h

lemma dd (x y z : A.carrier) :
    A.add (A.add x (A.neg z)) (A.neg (A.add y (A.neg z))) = A.add x (A.neg y) := by
  rw [na, swap, cancel.mpr rfl, az]

lemma boundary {k : Nat} (u v : Cocycle P M (k+1)) (h : cohomClass u = cohomClass v) :
    Cohomologous P M k u v := by
  refine effective (r := Cohomologous P M k) ?_ ?_ h
  · intro a
    refine ⟨(zeroCocycle P M k).toHom, fun _ => cancel.mpr rfl⟩
  · rintro a b c ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨diff f g, fun x => ?_⟩
    simp only [diff, ← hf, ← hg, dd]

lemma inject (C : AugChainComplex G) (m : Nat) :
    ∀ x y, (homologyIncl C m).toFun x = (homologyIncl C m).toFun y → x = y := by
  intro x y
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  intro e
  apply Quot.sound
  let S := (C.d (m+1)).im
  refine effective (r := GModQuotRel _ S) (x := a.val) (y := b.val) ?_ ?_ e
  · intro z
    unfold GModQuotRel
    rw [cancel.mpr rfl]
    exact S.zero_mem
  · intro x y z hx hy
    unfold GModQuotRel at *
    have t := S.add_mem hx (S.neg_mem hy)
    rwa [dd] at t

def cell (C : AugChainComplex G) (m : Nat) (hc : IsNMinusOneConnected C m) :
    YonedaExt G (homologyAt C m) m where
  low i := C.obj i.val
  top := coimAt C m
  incl := homologyIncl C m
  dTop := coimDiff C m
  dLow i := C.d i.val
  aug := C.aug
  incl_inj := inject C m
  exact_top := by
    intro x
    constructor
    · induction x using Quot.ind with | _ a =>
      intro e
      exact ⟨(GModQuot.mk _ (boundariesInCycles C m)).toFun ⟨a,e⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      induction y using Quot.ind with | _ z => exact z.property
  exact_mid_top := by
    cases m with
    | zero => intro hm; exact False.elim (Nat.lt_irrefl _ hm)
    | succ q =>
      intro _ x
      constructor
      · intro e
        obtain ⟨y,hy⟩ := hc.2.2 q (Nat.lt_succ_self _) x e
        exact ⟨(GModQuot.mk _ (C.d (q+2)).im).toFun y,hy⟩
      · rintro ⟨y,rfl⟩
        induction y using Quot.ind with | _ z => exact C.d_comp_d q z
  exact_low := by
    intro q h x
    refine ⟨hc.2.2 q (Nat.lt_succ_of_lt h) x, ?_⟩
    rintro ⟨y,rfl⟩
    exact C.d_comp_d q y
  exact_zero_succ := by
    intro _ x
    refine ⟨hc.2.1 x, ?_⟩
    rintro ⟨y,rfl⟩
    exact C.aug_comp_d y
  exact_zero_base := by
    rintro rfl x
    constructor
    · intro e
      obtain ⟨y,hy⟩ := hc.2.1 x e
      exact ⟨(GModQuot.mk _ (C.d 1).im).toFun y,hy⟩
    · rintro ⟨y,hy⟩
      change (coimDiff C 0).toFun y = x at hy
      subst x
      induction y using Quot.ind with | _ z => exact C.aug_comp_d z
  aug_surj := hc.1

variable (adj : CellAdjunction C P m)

lemma invComm (q : Nat) (h : q+1 ≤ m+1) (x : (P.obj (q+1)).carrier) :
    (C.d q).toFun ((adj.inv (q+1) h).toFun x) =
      (adj.inv q (Nat.le_of_succ_le h)).toFun ((P.d q).toFun x) := by
  rw [← adj.inv_inc q (Nat.le_of_succ_le h) ((C.d q).toFun _),
    ← adj.inc_comm, adj.inc_inv]

def canonical (hc : IsNMinusOneConnected C m) (adj : CellAdjunction C P m) :
    ExtLift P (cell C m hc) where
  mapLow i := adj.inv i.val (Nat.le_of_lt i.isLt)
  mapTop := comp (GModQuot.mk _ (C.d (m+1)).im) (adj.inv (m+1) (Nat.le_refl _))
  aug_comm x := by
    change C.aug.toFun ((adj.inv 0 _).toFun x) = _
    rw [← adj.inc_aug, adj.inc_inv]
  low_comm i x := invComm adj i.val (Nat.le_succ_of_le i.isLt) x
  top_comm x := invComm adj m (Nat.le_refl _) x
  cocycle := kInvariantCocycle C P m adj
  incl_cocycle _ := rfl

def pull (φ : AugChainMap Q P) (U : ExtLift P E) : ExtLift Q E where
  mapLow i := comp (U.mapLow i) (φ.f i.val)
  mapTop := comp U.mapTop (φ.f (m+1))
  aug_comm x := (U.aug_comm _).trans (φ.aug_comm x)
  low_comm i x := (U.low_comm i _).trans (congrArg (U.mapLow i.castSucc).toFun (φ.comm i.val x))
  top_comm x := (U.top_comm _).trans (congrArg (U.mapLow (Fin.last m)).toFun (φ.comm m x))
  cocycle := φ.pullbackCocycle _ U.cocycle
  incl_cocycle x := (U.incl_cocycle _).trans (congrArg U.mapTop.toFun (φ.comm (m+1) x))

lemma adjust (U : ExtLift P E)
    (h : cohomClass U.cocycle = cohomClass (zeroCocycle P M (m+2))) :
    ∃ t : GModHom (P.obj (m+1)) E.top,
      (∀ x, E.dTop.toFun (t.toFun x) = (U.mapLow (Fin.last m)).toFun ((P.d m).toFun x)) ∧
      ∀ x, t.toFun ((P.d (m+1)).toFun x) = E.top.zero := by
  obtain ⟨a,ha⟩ := boundary _ _ h
  refine ⟨diff U.mapTop (comp E.incl a), ?_, ?_⟩
  · intro x
    have e := (E.exact_top _).mpr ⟨a.toFun x,rfl⟩
    simp only [diff, comp, E.dTop.map_add, E.dTop.map_neg, e, nz, az, U.top_comm]
  · intro x
    have e := ha x
    change M.add _ (M.neg M.zero) = _ at e
    rw [nz, az] at e
    exact cancel.mpr ((U.incl_cocycle x).symm.trans (congrArg E.incl.toFun e))

def fromSection (hc : IsNMinusOneConnected C m) (s : PostnikovSection C P m) :
    ExtLift P (cell C m hc) where
  mapLow := s.sLow
  mapTop := s.sTop
  aug_comm := s.aug_comm
  low_comm := s.low_comm
  top_comm := s.top_comm
  cocycle := zeroCocycle _ _ _
  incl_cocycle x := (homologyIncl C m).map_zero.trans (s.vanish_above x).symm

end Comparison
open Comparison

theorem OMA.solution : type_of% @OMA.S_mo_310736.main := by
  intro G inst m C P hc hp adj
  let U := canonical hc adj
  refine ⟨fun M E => ⟨existsLift E hp, fun L R => uniqueClass L R hp⟩, ?_, ?_, ?_⟩
  · exact ⟨cell C m hc, rfl, rfl, HEq.rfl, HEq.rfl, fun _ => HEq.rfl, HEq.rfl,
      fun L => uniqueClass L U hp⟩
  · constructor
    · intro h
      obtain ⟨t,ht,hz⟩ := adjust U h
      exact ⟨⟨U.mapLow, t, U.aug_comm, U.low_comm, ht, hz⟩⟩
    · rintro ⟨s⟩
      exact uniqueClass U (fromSection hc s) hp
  · intro Q hQ adjQ φ
    exact uniqueClass (pull φ U) (canonical hc adjQ) hQ
