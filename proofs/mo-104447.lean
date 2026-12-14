import OMAStatements.S_mo_104447
import Mathlib.Data.Fin.Basic

open OMA.S_mo_104447
namespace KoszulProof

variable {R : CommRing} {M N : RMod R} {I : Ideal R}

lemma az (M : RMod R) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

lemma inverse (M : RMod R) {x y : M.carrier} (h : M.add x y = M.zero) :
    x = M.neg y := by
  have e := congrArg (fun u => M.add u (M.neg y)) h
  rw [M.add_assoc, M.add_comm y, M.add_left_neg, az, M.zero_add] at e
  exact e

lemma nn (M : RMod R) (x : M.carrier) : M.neg (M.neg x) = x :=
  (inverse M (by rw [M.add_comm, M.add_left_neg] : M.add x (M.neg x) = M.zero)).symm

lemma mz (M N : RMod R) (g : M.carrier → N.carrier)
    (h : ∀ x y, g (M.add x y) = N.add (g x) (g y)) : g M.zero = N.zero := by
  have e := congrArg (N.add (N.neg (g M.zero))) (h M.zero M.zero)
  rw [M.zero_add, ← N.add_assoc, N.add_left_neg, N.zero_add] at e
  exact e.symm

lemma mn (M N : RMod R) (g : M.carrier → N.carrier)
    (h : ∀ x y, g (M.add x y) = N.add (g x) (g y)) (x : M.carrier) :
    g (M.neg x) = N.neg (g x) :=
  inverse N (by rw [← h, M.add_left_neg, mz M N g h])

lemma sz (M : RMod R) (r : R.carrier) : M.smul r M.zero = M.zero :=
  mz M M _ (M.smul_add r)

lemma plus {x y : M.carrier} (hx : InIdealMul I M x) (hy : InIdealMul I M y) :
    InIdealMul I M (M.add x y) := by
  induction hx with
  | zero => rwa [M.zero_add]
  | smul_add r hr a b _ ih =>
    rw [M.add_assoc]
    exact .smul_add r hr a _ ih

lemma liftMem (M N : RMod R) (g : M.carrier → N.carrier)
    (ha : ∀ x y, g (M.add x y) = N.add (g x) (g y))
    (hs : ∀ r x, g (M.smul r x) = N.smul r (g x))
    {x} (hx : InIdealMul I M x) : InIdealMul I N (g x) := by
  induction hx with
  | zero => rw [mz M N g ha]; exact .zero
  | smul_add r hr a b _ ih =>
    rw [ha, hs]
    exact .smul_add r hr _ _ ih

lemma pairMem {x : M.carrier} {y : N.carrier}
    (hx : InIdealMul I M x) (hy : InIdealMul I N y) :
    InIdealMul I (prodRMod M N) (x,y) := by
  induction hx with
  | zero =>
    induction hy with
    | zero => exact .zero
    | smul_add r hr a b _ ih =>
      have e := @InIdealMul.smul_add R I (prodRMod M N) r hr (M.zero,a) _ ih
      dsimp only [prodRMod] at e ⊢
      rwa [sz, M.zero_add] at e
  | smul_add r hr a b _ ih =>
    have e := @InIdealMul.smul_add R I (prodRMod M N) r hr (a,N.zero) _ ih
    dsimp only [prodRMod] at e ⊢
    rwa [sz, N.zero_add] at e

lemma ringMem {x} (hx : InIdealMul I (ringRMod R) x) : I.mem x := by
  induction hx with
  | zero => exact I.zero_mem
  | smul_add r hr a b _ ih =>
    change I.mem (R.add (R.mul r a) b)
    erw [R.mul_comm]
    exact I.add_mem (I.mul_mem a hr) ih

variable {n : Nat} (f : Fin n → R.carrier)

def proj : RModHom ((koszulComplex f).deg 0) (ringRMod R) where
  toFun := koszulToRing f
  map_add := by
    induction n with
    | zero => intros; rfl
    | succ n ih => exact ih (fun i : Fin n => f i.castSucc)
  map_smul := by
    induction n with
    | zero => intros; rfl
    | succ n ih => exact ih (fun i : Fin n => f i.castSucc)

lemma bij : Function.Bijective (koszulToRing f) := by
  induction n with
  | zero => exact ⟨fun _ _ h => h, fun x => ⟨x,rfl⟩⟩
  | succ n ih => exact ih (fun i : Fin n => f i.castSucc)

def aug : RModHom ((koszulComplex f).deg 1) (ringRMod R) where
  toFun x := koszulToRing f (((koszulComplex f).d 0).toFun x)
  map_add x y := by rw [((koszulComplex f).d 0).map_add]; exact (proj f).map_add _ _
  map_smul r x := by rw [((koszulComplex f).d 0).map_smul]; exact (proj f).map_smul _ _

lemma stepEq (g : Fin (n+1) → R.carrier)
    (a : ((koszulComplex (fun i : Fin n => g i.castSucc)).deg 1).carrier)
    (b : ((koszulComplex (fun i : Fin n => g i.castSucc)).deg 0).carrier) :
    (aug g).toFun (a,b) = R.add ((aug (fun i : Fin n => g i.castSucc)).toFun a)
      (R.mul (koszulToRing (fun i : Fin n => g i.castSucc) b) (g (Fin.last n))) := by
  let p := proj (fun i : Fin n => g i.castSucc)
  rw [R.mul_comm]
  exact (p.map_add _ _).trans (congrArg (R.add _) (p.map_smul _ _))

lemma genHit (i : Fin n) : ∃ a, (aug f).toFun a = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let g := fun j : Fin n => f j.castSucc
    let C := koszulComplex g
    refine Fin.lastCases ?_ (fun j => ?_) i
    · obtain ⟨b,hb⟩ := (bij g).2 R.one
      have h : (aug g).toFun (C.deg 1).zero = R.zero := mz _ _ _ (aug g).map_add
      refine ⟨((C.deg 1).zero,b), (stepEq f _ _).trans ?_⟩
      rw [h, hb, R.zero_add, R.one_mul]
    · obtain ⟨a,ha⟩ := ih g j
      obtain ⟨b,hb⟩ := (bij g).2 R.zero
      refine ⟨(a,b), (stepEq f _ _).trans ?_⟩
      have h : R.mul (f (Fin.last n)) R.zero = R.zero := sz (ringRMod R) _
      rw [ha, hb, R.mul_comm, h, R.add_comm, R.zero_add]

lemma contained (a : ((koszulComplex f).deg 1).carrier) : IdealGen f ((aug f).toFun a) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    let g := fun j : Fin n => f j.castSucc
    have incl : ∀ x, IdealGen g x → IdealGen f x := by
      intro x hx
      induction hx with
      | zero => exact .zero
      | smul_add i c x _ h => exact .smul_add i.castSucc c x h
    obtain ⟨u,v⟩ := a
    erw [stepEq, R.add_comm]
    exact .smul_add (Fin.last n) _ _ (incl _ (ih g u))

lemma imageEq (x : R.carrier) : (∃ a, (aug f).toFun a = x) ↔ IdealGen f x := by
  constructor
  · rintro ⟨a,rfl⟩
    exact contained f a
  · intro hx
    let M := (koszulComplex f).deg 1
    induction hx with
    | zero => exact ⟨M.zero, mz _ _ _ (aug f).map_add⟩
    | smul_add i c x _ ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := genHit f i
      refine ⟨M.add (M.smul c b) a, ((aug f).map_add _ _).trans ?_⟩
      exact congrArg₂ R.add (((aug f).map_smul c b).trans (congrArg (R.mul c) hb)) ha

lemma negateMem {x : M.carrier} (h : InIdealMul I M x) :
    InIdealMul I M (M.neg x) := by
  have e : M.smul (R.neg R.one) x = M.neg x := by
    exact (mn (ringRMod R) M (fun r => M.smul r x) (fun r s => M.add_smul r s x)
      R.one).trans (congrArg M.neg (M.one_smul x))
  rw [← e]
  exact liftMem M M (M.smul _) (M.smul_add _) (by
    intro r a
    rw [← M.mul_smul, R.mul_comm, M.mul_smul]) h

lemma minimal (hf : ∀ i, I.mem (f i)) : IsMinimalComplex I (koszulComplex f) := by
  induction n with
  | zero =>
    intro k x
    cases k <;> exact .zero
  | succ n ih =>
    let g := fun j : Fin n => f j.castSucc
    have h := ih g (fun j => hf j.castSucc)
    have first (k) (a : ((koszulComplex g).deg (k+1)).carrier)
        (b : ((koszulComplex g).deg k).carrier) :
        InIdealMul I ((koszulComplex g).deg k)
          (((koszulComplex g).deg k).add (((koszulComplex g).d k).toFun a)
            (((koszulComplex g).deg k).smul (f (Fin.last n)) b)) := by
      rw [RMod.add_comm]
      exact .smul_add _ (hf _) b _ (h k a)
    intro k x
    cases k with
    | zero => exact first 0 x.1 x.2
    | succ k => exact pairMem (first _ x.1 x.2) (negateMem (h k x.2))

lemma cone (C : ChainComplex R) (t : R.carrier) (hc : IsAcyclicPositive C)
    (inj : ∀ y, (∃ x, (C.d 0).toFun x = (C.deg 0).smul t y) →
      ∃ b, (C.d 0).toFun b = y) : IsAcyclicPositive (koszulStep C t) := by
  intro k
  have solve (x : (C.deg (k+1)).carrier) (y : (C.deg k).carrier)
      (h : (C.deg k).add ((C.d k).toFun x) ((C.deg k).smul t y) = (C.deg k).zero)
      (hb : ∃ b, (C.d k).toFun b = y) :
      ∃ w, ((koszulStep C t).d (k+1)).toFun w = (x,y) := by
    obtain ⟨b,rfl⟩ := hb
    obtain ⟨a,ha⟩ := hc k ((C.deg (k+1)).add x ((C.deg (k+1)).smul t b)) (by
      rw [(C.d k).map_add, (C.d k).map_smul, h])
    refine ⟨(a,(C.deg (k+1)).neg b), ?_⟩
    dsimp only [koszulStep, prodRMod]
    apply Prod.ext
    · dsimp only
      rw [ha, mn _ _ _ ((C.deg (k+1)).smul_add t), RMod.add_assoc,
        (C.deg (k+1)).add_comm ((C.deg (k+1)).smul t b), RMod.add_left_neg, az]
    · dsimp only
      rw [mn _ _ _ (C.d k).map_add, nn]
  cases k with
  | zero =>
    rintro ⟨x,y⟩ h
    apply solve x y h
    apply inj
    refine ⟨(C.deg 1).neg x, ?_⟩
    rw [mn _ _ _ (C.d 0).map_add, inverse (C.deg 0) h, nn]
  | succ k =>
    rintro ⟨x,y⟩ h
    dsimp only [koszulStep, prodRMod] at h
    apply solve x y (congrArg Prod.fst h)
    apply hc k y
    have e : (C.deg k).neg ((C.d k).toFun y) = (C.deg k).zero := congrArg Prod.snd h
    have q := (C.deg k).add_left_neg ((C.d k).toFun y)
    rwa [e, RMod.zero_add] at q

lemma acyclic (hf : IsRegularSeq f) : IsAcyclicPositive (koszulComplex f) := by
  induction n with
  | zero => exact fun k x _ => ⟨(), rfl⟩
  | succ n ih =>
    let g := fun j : Fin n => f j.castSucc
    have hg : IsRegularSeq g := fun j => hf j.castSucc
    apply cone (koszulComplex g) (f (Fin.last n)) (ih g hg)
    rintro y ⟨x,hx⟩
    have h : IdealGen g (R.mul (f (Fin.last n)) (koszulToRing g y)) :=
      (imageEq g _).mp ⟨x, (congrArg (koszulToRing g) hx).trans ((proj g).map_smul _ _)⟩
    obtain ⟨b,hb⟩ := (imageEq g _).mpr (hf (Fin.last n) (koszulToRing g y) h)
    exact ⟨b, (bij g).1 hb⟩

lemma necessary (I J : Ideal R) (C : ChainComplex R) (h0 : C.deg 0 = ringRMod R)
    (hi : ∀ x : R.carrier,
      (∃ y, Eq.mp (congrArg RMod.carrier h0) ((C.d 0).toFun y) = x) ↔ J.mem x)
    (hm : IsMinimalComplex I C) (x) (hx : J.mem x) : I.mem x := by
  obtain ⟨y,rfl⟩ := (hi x).mpr hx
  apply ringMem
  exact (show ∀ (P : RMod R) (e : P = ringRMod R) (a : P.carrier),
      InIdealMul I P a → InIdealMul I (ringRMod R) (Eq.mp (congrArg RMod.carrier e) a)
    from by rintro _ rfl a ha; exact ha) _ h0 _ (hm 0 y)

variable (A : DGAlgebra R)

lemma dz : A.d A.mod.zero = A.mod.zero := mz _ _ _ A.d_add

lemma pz : A.parity A.mod.zero = A.mod.zero := mz _ _ _ A.parity_add

lemma leftZero (x) : A.mul A.mod.zero x = A.mod.zero :=
  mz A.mod A.mod (fun u => A.mul u x) (fun a b => A.right_distrib a b x)

lemma mulMem (a) {z} (hz : InIdealMul I A.mod z) : InIdealMul I A.mod (A.mul a z) :=
  liftMem _ _ _ (A.left_distrib a) (fun r => A.mul_smul r a) hz

lemma square (z) (hd : A.d z = A.mod.zero) (hp : A.parity z = A.mod.neg z)
    (hs : A.mul z z = A.mod.zero) (u v w : A.mod.carrier) :
    A.mod.add (A.d (A.mod.add (A.d u) (A.mul (A.parity v) z)))
      (A.mul (A.parity (A.mod.add (A.d v) (A.mul (A.parity w) z))) z) = A.mod.zero := by
  have rz (x) : A.mul x A.mod.zero = A.mod.zero := mz _ _ _ (A.left_distrib x)
  have ln (x y) : A.mul (A.mod.neg x) y = A.mod.neg (A.mul x y) :=
    mn A.mod A.mod (fun a => A.mul a y) (fun a b => A.right_distrib a b y) x
  rw [A.d_add, A.d_d, A.mod.zero_add, A.d_mul, A.d_parity, hd, rz, az, ln,
    A.parity_add, A.parity_mul, hp, A.right_distrib, A.mul_assoc, ln, hs,
    show A.mod.neg A.mod.zero = A.mod.zero from
      (az A.mod _).symm.trans (A.mod.add_left_neg _), rz, az, A.mod.add_left_neg]

def single (k : Nat) (x : A.mod.carrier) : DivPowerCarrier A :=
  ⟨fun i => if i = k then x else A.mod.zero, k, fun _ h => if_neg (Nat.ne_of_gt h)⟩

lemma singleMem (k : Nat) {x} (hx : InIdealMul I A.mod x) :
    InIdealMul I (divPowerMod A) (single A k x) := by
  apply liftMem A.mod (divPowerMod A) (single A k) _ _ hx
  · intro a b
    apply Subtype.ext
    funext i
    by_cases h : i = k <;> simp only [single, divPowerMod, h, if_true, if_false, A.mod.zero_add]
  · intro r a
    apply Subtype.ext
    funext i
    by_cases h : i = k <;> simp only [single, divPowerMod, h, if_true, if_false, sz]

lemma finiteMem (g : DivPowerCarrier A) (h : ∀ i, InIdealMul I A.mod (g.val i)) :
    InIdealMul I (divPowerMod A) g := by
  obtain ⟨n,hn⟩ := g.property
  have bound : ∀ i, n+1 ≤ i → g.val i = A.mod.zero := hn
  clear hn
  generalize n+1 = k at bound
  induction k generalizing g with
  | zero =>
    have e : g = (divPowerMod A).zero := Subtype.ext (funext fun i => bound i (Nat.zero_le _))
    rw [e]
    exact .zero
  | succ k ih =>
    let b : DivPowerCarrier A := ⟨fun i => if i = k then A.mod.zero else g.val i,
      k, fun i hi => (if_neg (Nat.ne_of_gt hi)).trans (bound i hi)⟩
    have hb : InIdealMul I (divPowerMod A) b := by
      apply ih
      · intro i
        by_cases e : i = k
        · simp only [b, e, if_true]
          exact .zero
        · simpa only [b, e, if_false] using h i
      · intro i hi
        by_cases e : i = k
        · simp only [b, e, if_true]
        · simp only [b, e, if_false, bound i (by omega)]
    have e : g = (divPowerMod A).add (single A k (g.val k)) b := by
      apply Subtype.ext
      funext i
      by_cases q : i = k <;> simp only [divPowerMod, single, b, q, if_true, if_false, az, A.mod.zero_add]
    exact e.symm ▸ plus (singleMem A k (h k)) hb

lemma dOne : A.d A.one = A.mod.zero := by
  have e := A.d_mul A.one A.one
  rw [A.one_mul, A.mul_one, A.parity_one, A.one_mul] at e
  have q := congrArg (A.mod.add (A.mod.neg (A.d A.one))) e
  rw [← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at q
  exact q.symm

lemma kill (z) : tateDivPowerDiff A z (single A 1 A.one) = divPowerEmbed A z := by
  apply Subtype.ext
  funext i
  cases i with
  | zero =>
    change A.mod.add (A.d A.mod.zero) (A.mul (A.parity A.one) z) = z
    rw [dz, A.parity_one, A.one_mul, A.mod.zero_add]
  | succ i =>
    cases i
    · change A.mod.add (A.d A.one) (A.mul (A.parity A.mod.zero) z) = A.mod.zero
      rw [dOne, pz, leftZero, A.mod.zero_add]
    · change A.mod.add (A.d A.mod.zero) (A.mul (A.parity A.mod.zero) z) = A.mod.zero
      rw [dz, pz, leftZero, A.mod.zero_add]

lemma emptyGen (g : Fin 0 → R.carrier) (a) (ha : IdealGen g a) : a = R.zero := by
  cases ha with
  | zero => rfl
  | smul_add i => exact Fin.elim0 i

lemma twoReg : IsRegularSeq (R := intCommRing) (fun _ : Fin 1 => (2 : Int)) := by
  intro k x h
  have hk : k = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst k
  have e := emptyGen (R := intCommRing) (fun _ : Fin 0 => (2 : Int)) _ h
  have q : x = intCommRing.zero := by
    revert e
    exact (show ∀ y : Int, 2 * y = 0 → y = 0 from by intro y; omega) x
  rw [q]
  exact .zero

end KoszulProof

open KoszulProof

theorem OMA.solution : type_of% @OMA.S_mo_104447.main := by
  refine ⟨fun _ _ f => ⟨imageEq f, acyclic f⟩, ?_, ?_, ?_, @necessary, acyclic _ twoReg, ?_⟩
  · intro L r f
    refine ⟨?_, minimal f⟩
    intro hm i
    obtain ⟨a,ha⟩ := genHit f i
    rw [← ha]
    exact ringMem (liftMem _ _ _ (proj f).map_add (proj f).map_smul (hm 0 a))
  · intro L A z hd hp hc
    constructor
    · refine ⟨(A.mod.zero,A.one), ?_⟩
      change (A.mod.add (A.d A.mod.zero) (A.mul (A.parity A.one) z), A.d A.one) = _
      rw [dz, A.parity_one, A.one_mul, A.mod.zero_add, dOne]
    · intro hm hz x
      exact pairMem (plus (hm x.1) (mulMem A (A.parity x.2) hz)) (hm x.2)
  · intro L A z hd hp hs
    refine ⟨fun f => Subtype.ext (funext fun i =>
      square A z hd hp hs (f.val i) (f.val (i+1)) (f.val (i+2))),
      ⟨_, kill A z⟩, ?_⟩
    intro hm hz f
    exact finiteMem A _ (fun i => plus (hm (f.val i)) (mulMem A (A.parity (f.val (i+1))) hz))
  · intro C h0 hi hm
    obtain ⟨k,hk⟩ := necessary (intPrincipalIdeal 3) (intPrincipalIdeal 2)
      C h0 hi hm (2 : Int) ⟨1,rfl⟩
    change (2 : Int) = 3 * k at hk
    omega
