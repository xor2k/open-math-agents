import OMAStatements.S_mo_460734
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi

open OMA.S_mo_460734
namespace TowerProof

variable {R : OMA.S_mo_460734.CommRing} {S : CoalgInvSys R}

lemma cancelTensor {A B C D : RMod R}
    (f : RModHom A B) (g : RModHom C D) (u : RModHom B A) (v : RModHom D C)
    (h : ∀ x, u.toFun (f.toFun x) = x) (k : ∀ x, v.toFun (g.toFun x) = x)
    (t : (modTensor A C).carrier) :
    (tensorMap u v).toFun ((tensorMap f g).toFun t) = t := by
  revert t
  refine Quot.ind fun l => ?_
  apply congrArg (Quot.mk (TensorRel A C))
  induction l with
  | nil => rfl
  | cons p l ih =>
    exact congrArg₂ List.cons (congrArg₂ Prod.mk (h p.1) (k p.2)) ih

lemma determined {X : Nat → Type} (f : ∀ i, X (i+1) → X i) (n : Nat)
    (hi : ∀ i, n ≤ i → Function.Injective (f i))
    (x y : ∀ i, X i) (hx : ∀ i, f i (x (i+1)) = x i)
    (hy : ∀ i, f i (y (i+1)) = y i) (e : x n = y n) : x = y := by
  funext i
  rcases Nat.le_total n i with h|h
  · induction i, h using Nat.le_induction with
    | base => exact e
    | succ i h ih => apply hi i h; rw [hx, hy, ih]
  · suffices ∀ j, i ≤ j → x j = y j → x i = y i from this n h e
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact id
    | succ j _ ih =>
      intro he
      apply ih
      rw [← hx j, ← hy j, he]

lemma extendSeq {X : Nat → Type} (f : ∀ i, X (i+1) → X i) (n : Nat)
    (g : ∀ i, n ≤ i → X i → X (i+1))
    (h : ∀ i hi x, f i (g i hi x) = x) (z : X n) :
    ∃ x : ∀ i, X i, (∀ i, f i (x (i+1)) = x i) ∧ x n = z := by
  induction n generalizing X with
  | zero =>
    let x : ∀ i, X i := Nat.rec z (fun i => g i (Nat.zero_le _))
    exact ⟨x, fun i => h i (Nat.zero_le i) (x i), rfl⟩
  | succ n ih =>
    let Y := fun i => X (i+1)
    obtain ⟨x,hx,e⟩ := ih (X := Y) (fun i => f (i+1))
      (fun i hi => g (i+1) (Nat.succ_le_succ hi))
      (fun i hi => h (i+1) (Nat.succ_le_succ hi)) z
    refine ⟨fun i => Nat.casesOn (motive := X) i (f 0 (x 0)) x, ?_, e⟩
    rintro (_|i)
    · rfl
    · exact hx i

lemma inverseProj (H : DegreewiseStabilization S) (d n : Nat) (hn : H.bound d ≤ n) :
    ∃ u : RModHom ((S.obj n).deg d) (invLimMod S d),
      (∀ x : (invLimMod S d).carrier, u.toFun (x.1 n) = x) ∧
      ∀ y, (u.toFun y).1 n = y := by
  let f := fun i => ((S.step i).degMap d).toFun
  have inj : Function.Injective (invLimProj S d n).toFun := by
    intro x y e
    exact Subtype.ext (determined (X := fun i => ((S.obj i).deg d).carrier) f n
      (fun i hi => Function.LeftInverse.injective (H.left_inv d i (hn.trans hi)))
      x.1 y.1 x.2 y.2 e)
  have sur : Function.Surjective (invLimProj S d n).toFun := by
    intro y
    obtain ⟨x,hx,e⟩ := extendSeq (X := fun i => ((S.obj i).deg d).carrier) f n
      (fun i hi => (H.inv d i (hn.trans hi)).toFun)
      (fun i hi => H.right_inv d i (hn.trans hi)) y
    exact ⟨⟨x,hx⟩,e⟩
  let u := fun y => (sur y).choose
  have hu : ∀ y, (invLimProj S d n).toFun (u y) = y := fun y => (sur y).choose_spec
  refine ⟨⟨u, ?_, ?_⟩, fun x => inj (hu _), hu⟩
  · intro x y
    apply inj
    rw [hu, (invLimProj S d n).map_add, hu, hu]
  · intro r x
    apply inj
    rw [hu, (invLimProj S d n).map_smul, hu]

lemma stable (H : DegreewiseStabilization S) (a b : Nat) :
    Function.Bijective (tensorLimCmp S a b) := by
  let n := H.bound a + H.bound b
  have ha : H.bound a ≤ n := Nat.le_add_right _ _
  have hb : H.bound b ≤ n := Nat.le_add_left _ _
  obtain ⟨u,lu,ru⟩ := inverseProj H a n ha
  obtain ⟨v,lv,rv⟩ := inverseProj H b n hb
  constructor
  · intro x y e
    have q := congrArg (fun z : invLimTensorCarrier S a b =>
      (tensorMap u v).toFun (z.1 n)) e
    exact (cancelTensor (invLimProj S a n) (invLimProj S b n) u v lu lv x).symm.trans
      (q.trans (cancelTensor (invLimProj S a n) (invLimProj S b n) u v lu lv y))
  · intro y
    let t := (tensorMap u v).toFun (y.1 n)
    let x := tensorLimCmp S a b t
    refine ⟨t, Subtype.ext (determined
      (X := fun i => (modTensor ((S.obj i).deg a) ((S.obj i).deg b)).carrier)
      (fun i => (tensorMap ((S.step i).degMap a) ((S.step i).degMap b)).toFun)
      n ?_ x.1 y.1 x.2 y.2
      (cancelTensor u v (invLimProj S a n) (invLimProj S b n) ru rv _))⟩
    intro i hi
    exact Function.LeftInverse.injective
      (cancelTensor ((S.step i).degMap a) ((S.step i).degMap b)
        (H.inv a i (ha.trans hi)) (H.inv b i (hb.trans hi))
        (H.left_inv a i (ha.trans hi)) (H.left_inv b i (hb.trans hi)))

lemma universal (L : LimCoalgStruct S) (h : ∀ a b, Function.Injective (tensorLimCmp S a b))
    (D : GradedCoalg R) (c : CoalgCone S D) :
    ∃ u : GradedCoalgHom D L.toGradedCoalg,
      (∀ i d x, ((u.degMap d).toFun x).1 i = ((c.leg i).degMap d).toFun x) ∧
      (∀ v : GradedCoalgHom D L.toGradedCoalg,
        (∀ i d x, ((v.degMap d).toFun x).1 i = ((c.leg i).degMap d).toFun x) →
        ∀ d x, (v.degMap d).toFun x = (u.degMap d).toFun x) := by
  let f : ∀ d, RModHom (D.deg d) (invLimMod S d) := fun d =>
    ⟨fun x => ⟨fun i => ((c.leg i).degMap d).toFun x, fun i => c.compat i d x⟩,
      fun x y => Subtype.ext (funext fun i => ((c.leg i).degMap d).map_add x y),
      fun r x => Subtype.ext (funext fun i => ((c.leg i).degMap d).map_smul r x)⟩
  refine ⟨⟨f, ?_, fun x =>
    (L.compat_counit ((f 0).toFun x)).trans ((c.leg 0).map_counit x)⟩,
    fun _ _ _ => rfl, fun v hv d x => Subtype.ext (funext fun i => hv i d x)⟩
  intro a b x
  apply h a b
  apply Subtype.ext
  funext i
  refine Eq.trans ?_ (L.compat_comul i a b ((f (a+b)).toFun x)).symm
  refine Eq.trans ?_ ((c.leg i).map_comul a b x)
  generalize (D.comul a b).toFun x = t
  revert t
  refine Quot.ind fun l => ?_
  apply congrArg (Quot.mk (TensorRel ((S.obj i).deg a) ((S.obj i).deg b)))
  exact List.map_map

set_option maxHeartbeats 1000000 in
lemma structureOfBij (h : ∀ a b, Function.Bijective (tensorLimCmp S a b)) :
    Nonempty (LimCoalgStruct S) := by
  let F := fun a b x => ((h a b).2 (invLimComulRaw S a b x)).choose
  let P := fun i a b => tensorMap (invLimProj S a i) (invLimProj S b i)
  have hc : ∀ i a b x, (P i a b).toFun (F a b x) =
      ((S.obj i).comul a b).toFun (x.1 i) := by
    intro i a b x
    exact congrArg (fun z : invLimTensorCarrier S a b => z.1 i)
      (((h a b).2 (invLimComulRaw S a b x)).choose_spec)
  let G : ∀ a b, RModHom (invLimMod S (a+b))
      (modTensor (invLimMod S a) (invLimMod S b)) :=
    fun a b => ⟨F a b, by
      intro x y
      apply (h a b).1
      apply Subtype.ext
      funext i
      change (P i a b).toFun (F a b _) = (P i a b).toFun
        ((modTensor _ _).add (F a b x) (F a b y))
      rw [(P i a b).map_add, hc, hc, hc]
      exact ((S.obj i).comul a b).map_add _ _, by
      intro r x
      apply (h a b).1
      apply Subtype.ext
      funext i
      change (P i a b).toFun (F a b _) = (P i a b).toFun
        ((modTensor _ _).smul r (F a b x))
      rw [(P i a b).map_smul, hc, hc]
      exact ((S.obj i).comul a b).map_smul _ _⟩
  let e := fun x : (invLimMod S 0).carrier => (S.obj 0).counit (x.1 0)
  have he (i : Nat) (x : (invLimMod S 0).carrier) :
      e x = (S.obj i).counit (x.1 i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [ih, ← (S.step i).map_counit, x.2 i]
  refine ⟨⟨G, e, fun x y => (S.obj 0).counit_add _ _,
    fun r x => (S.obj 0).counit_smul _ _,
    (S.obj 0).counit_zero, ?_, ?_, hc, fun _ => rfl⟩⟩
  · intro d x
    apply Subtype.ext
    funext i
    refine Eq.trans ?_ ((S.obj i).left_counit d (x.1 i))
    have castProj (j : Nat) (q : d = j) :
        (invLimProj S j i).toFun (q ▸ x) = q ▸ (x.1 i) := by cases q; rfl
    rw [← castProj (0+d) (Nat.zero_add d).symm]
    let z : (invLimMod S (0+d)).carrier := (Nat.zero_add d).symm ▸ x
    refine Eq.trans ?_ (congrArg (leftCounitAction
      (C0 := (S.obj i).deg 0) (M := (S.obj i).deg d)
      (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul (S.obj i).counit_zero)
      (hc i 0 d z))
    unfold G
    dsimp only
    generalize F 0 d z = t
    revert t
    refine Quot.ind fun l => ?_
    induction l with
    | nil => rfl
    | cons p l ih =>
      exact congrArg₂ ((S.obj i).deg d).add
        (congrArg (fun r => ((S.obj i).deg d).smul r (p.2.1 i)) (he i p.1)) ih
  · intro d x
    apply Subtype.ext
    funext i
    refine Eq.trans ?_ ((S.obj i).right_counit d (x.1 i))
    refine Eq.trans ?_ (congrArg (rightCounitAction
      (C0 := (S.obj i).deg 0) (M := (S.obj i).deg d)
      (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul (S.obj i).counit_zero)
      (hc i d 0 x))
    unfold G
    dsimp only
    generalize F d 0 x = t
    revert t
    refine Quot.ind fun l => ?_
    induction l with
    | nil => rfl
    | cons p l ih =>
      exact congrArg₂ ((S.obj i).deg d).add
        (congrArg (fun r => ((S.obj i).deg d).smul r (p.1.1 i)) (he i p.2)) ih

def B : RMod f2Ring where
  carrier := Bool
  zero := false
  add := xor
  neg := id
  smul := and
  add_comm := f2Ring.add_comm
  add_assoc := f2Ring.add_assoc
  zero_add := f2Ring.zero_add
  add_neg_cancel := f2Ring.add_neg_cancel
  smul_add := f2Ring.left_distrib
  add_smul r s x := by
    change Bool at r s
    cases r <;> cases s <;> cases x <;> rfl
  mul_smul := f2Ring.mul_assoc
  one_smul := f2Ring.one_mul

def V : RMod f2Ring where
  carrier := Nat → Bool
  zero := fun _ => false
  add x y i := xor (x i) (y i)
  neg := id
  smul r x i := and r (x i)
  add_comm _ _ := funext fun _ => B.add_comm _ _
  add_assoc _ _ _ := funext fun _ => B.add_assoc _ _ _
  zero_add _ := funext fun _ => B.zero_add _
  add_neg_cancel _ := funext fun _ => B.add_neg_cancel _
  smul_add _ _ _ := funext fun _ => B.smul_add _ _ _
  add_smul _ _ _ := funext fun _ => B.add_smul _ _ _
  mul_smul _ _ _ := funext fun _ => B.mul_smul _ _ _
  one_smul _ := funext fun _ => B.one_smul _

def shift : RModHom V V :=
  ⟨fun x i => x (i+1), fun _ _ => rfl, fun _ _ => rfl⟩

def pureT {M N : RMod f2Ring} (x : M.carrier) (y : N.carrier) :
    (modTensor M N).carrier := Quot.mk (TensorRel M N) [(x,y)]

def unitL (M : RMod f2Ring) : RModHom M (modTensor B M) :=
  ⟨fun x => pureT (M := B) (N := M) true x,
    fun x y => Quot.sound (TensorRel.add_right (M := B) (N := M) true x y []),
    fun r x => (Quot.sound (TensorRel.smul_left (M := B) (N := M) r true x [])).symm⟩

def unitR (M : RMod f2Ring) : RModHom M (modTensor M B) :=
  ⟨fun x => pureT (M := M) (N := B) x true,
    fun x y => Quot.sound (TensorRel.add_left (M := M) (N := B) x y true []),
    fun _ _ => rfl⟩

def basis (n : Nat) : V.carrier := fun i => decide (i = n)

abbrev T := modTensor V V

def diag : Nat → T.carrier
  | 0 => T.zero
  | n+1 => T.add (pureT (M := V) (N := V) (basis n) (basis n)) (diag n)

lemma diagStep (n : Nat) : (tensorMap shift shift).toFun (diag (n+1)) = diag n := by
  have hp (x : V.carrier) :
      (tensorMap shift shift).toFun (pureT (M := V) (N := V) x x) =
        pureT (M := V) (N := V) (shift.toFun x) (shift.toFun x) := rfl
  change (tensorMap shift shift).toFun (diag (n+1)) = diag n
  induction n with
  | zero =>
    have e : shift.toFun (basis 0) = V.zero := by
      funext i
      change decide (i+1 = 0) = false
      simp
    rw [diag.eq_2, (tensorMap shift shift).map_add, hp, e]
    exact Quot.sound (TensorRel.zero_left (M := V) (N := V) V.zero [])
  | succ n ih =>
    have e : shift.toFun (basis (n+1)) = basis n := by
      funext i
      change decide (i+1 = n+1) = decide (i = n)
      simp
    rw [diag.eq_2, (tensorMap shift shift).map_add, hp, e, ih]
    rfl

def deg : Nat → RMod f2Ring
  | 0 => B
  | 1 => V
  | _+2 => B

def step : ∀ d, RModHom (deg d) (deg d)
  | 0 => ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
  | 1 => shift
  | _+2 => ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

def leftMap (d j : Nat) (e : d = j) : RModHom (deg j) (modTensor B (deg d)) :=
  by subst j; exact unitL (deg d)

def delta (n : Nat) : ∀ a b, RModHom (deg (a+b)) (modTensor (deg a) (deg b))
  | 0, b => leftMap b (0+b) (Nat.zero_add b).symm
  | a+1, 0 => unitR (deg (a+1))
  | 1, 1 => ⟨fun r => T.smul r (diag n), fun _ _ => T.add_smul _ _ _,
      fun _ _ => T.mul_smul _ _ _⟩
  | _+2, _+1 => ⟨fun _ => Quot.mk _ [], fun _ _ => rfl, fun _ _ => rfl⟩
  | 1, _+2 => ⟨fun _ => Quot.mk _ [], fun _ _ => rfl, fun _ _ => rfl⟩

lemma leftEval (d j : Nat) (q : d = j) (x : (deg d).carrier) :
    (leftMap d j q).toFun (q ▸ x) = (unitL (deg d)).toFun x := by
  subst j
  rfl

def obj (n : Nat) : GradedCoalg f2Ring where
  deg := deg
  comul := delta n
  counit := id
  counit_add _ _ := rfl
  counit_smul _ _ := rfl
  counit_zero := rfl
  left_counit d x := by
    rw [delta, leftEval]
    change (deg d).add ((deg d).smul f2Ring.one x) (deg d).zero = x
    rw [(deg d).one_smul, (deg d).add_comm, (deg d).zero_add]
  right_counit d x := by
    cases d with
    | zero =>
      change Bool at x
      cases x <;> rfl
    | succ d =>
      change (deg (d+1)).add ((deg (d+1)).smul f2Ring.one x) (deg (d+1)).zero = x
      rw [(deg (d+1)).one_smul, (deg (d+1)).add_comm, (deg (d+1)).zero_add]

lemma mapLeft (d j : Nat) (q : d = j) (x : (deg j).carrier) :
    (tensorMap (step 0) (step d)).toFun ((leftMap d j q).toFun x) =
      (leftMap d j q).toFun ((step j).toFun x) := by
  subst j
  rfl

def sys : CoalgInvSys f2Ring where
  obj := obj
  step n := ⟨step, by
    intro a b x
    rcases a with _|(_|a)
    · exact mapLeft b _ (Nat.zero_add b).symm x
    · rcases b with _|(_|b)
      · rfl
      · change f2Ring.carrier at x
        change (tensorMap shift shift).toFun (T.smul x (diag (n+1))) = T.smul x (diag n)
        rw [(tensorMap shift shift).map_smul, diagStep]
      · rfl
    · rcases b with _|(_|b) <;> rfl, fun _ => rfl⟩

lemma onto (i d : Nat) (y : ((sys.obj i).deg d).carrier) :
    ∃ x, ((sys.step i).degMap d).toFun x = y := by
  rcases d with _|(_|d)
  · exact ⟨y,rfl⟩
  · change V.carrier at y
    exact ⟨fun j => y (j-1), rfl⟩
  · exact ⟨y,rfl⟩

def row (i : Nat) : T.carrier → V.carrier :=
  leftCounitAction (C0 := V) (M := V) (fun x => x i)
    (fun _ _ => rfl) (fun _ _ => rfl) rfl

lemma rowCons (i j : Nat) (x y : V.carrier) (t : T.carrier) :
    row i (T.add (pureT (M := V) (N := V) x y) t) j =
      xor (and (x i) (y j)) (row i t j) := by
  revert t
  exact Quot.ind fun _ => rfl

lemma entry (n i j : Nat) : row i (diag n) j = decide (i = j ∧ i < n) := by
  induction n with
  | zero =>
    change false = _
    simp
  | succ n ih =>
    rw [diag.eq_2, rowCons, ih]
    change xor (and (decide (i = n)) (decide (j = n))) _ = _
    by_cases h : i = n
    · subst i
      by_cases k : j = n
      · subst j; simp
      · simp [k, Ne.symm k]
    · have e : i < n+1 ↔ i < n := by omega
      simp [h,e]

abbrev W := invLimMod sys 1

def coord (x : W.carrier) (n : Nat) : Bool := x.1 n 0

lemma coordAt (x : W.carrier) (n k : Nat) : x.1 (n+k) k = coord x n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (congrArg (fun y : V.carrier => y k) (x.2 (n+k))).trans ih

def proj (n : Nat) : RModHom W V := invLimProj sys 1 n

lemma sameRow (l : List (W.carrier × W.carrier)) (a b n i j : Nat)
    (ha : a+i = n) (hb : b+j = n)
    (h : ∀ p ∈ l, coord p.1 a = coord p.1 b) :
    row i ((tensorMap (proj n) (proj n)).toFun (Quot.mk (TensorRel W W) l)) i =
    row j ((tensorMap (proj n) (proj n)).toFun (Quot.mk (TensorRel W W) l)) i := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e : (proj n).toFun p.1 i = (proj n).toFun p.1 j := by
      calc
        _ = coord p.1 a := by rw [← ha]; exact coordAt _ _ _
        _ = coord p.1 b := h p (by simp)
        _ = _ := by rw [← hb]; exact (coordAt _ _ _).symm
    exact congrArg₂ xor (congrArg (fun z => and z ((proj n).toFun p.2 i)) e)
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

def w : (invLimMod sys 2).carrier := ⟨fun _ => true, fun _ => rfl⟩

lemma obstruction (t : (modTensor W W).carrier) :
    tensorLimCmp sys 1 1 t ≠ invLimComulRaw sys 1 1 w := by
  revert t
  refine Quot.ind fun l h => ?_
  obtain ⟨a,b,hab,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun a : Nat => fun k : Fin l.length => coord (l.get k).1 (a+1))
  have he : ∀ p ∈ l, coord p.1 (a+1) = coord p.1 (b+1) := by
    intro p hp
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hp
    exact congrFun e k
  let n := a+b+3
  have hn : (tensorMap (proj n) (proj n)).toFun (Quot.mk (TensorRel W W) l) =
      diag n := by
    refine Eq.trans ?_ (T.one_smul (diag n))
    exact congrArg (fun z : invLimTensorCarrier sys 1 1 => z.1 n) h
  have q := sameRow l (a+1) (b+1) n (b+2) (a+2) (by omega) (by omega) he
  rw [hn, entry, entry] at q
  have lt : b+2 < n := by omega
  simp [lt, hab] at q

end TowerProof

open TowerProof

theorem OMA.solution : type_of% @OMA.S_mo_460734.main := by
  refine ⟨?_, ?_, sys, onto, ⟨w, obstruction⟩, ?_⟩
  · intro R S L h D c
    exact universal L (fun a b {x y} => h a b x y) D c
  · intro R S H
    exact ⟨fun a b => ⟨fun x y e => (stable H a b).1 e, (stable H a b).2⟩,
      structureOfBij (stable H)⟩
  · intro L
    exact obstruction ((L.comul 1 1).toFun w)
      (Subtype.ext (funext fun i => L.compat_comul i 1 1 w))
