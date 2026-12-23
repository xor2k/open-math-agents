import OMAStatements.S_mo_373694
import Mathlib
open OMA.S_mo_373694
namespace Aux
variable {R S : AssocRing} {M N : LeftMod R}
instance az (L : LeftMod R) : Zero L.M := ⟨L.zero⟩
instance aa (L : LeftMod R) : Add L.M := ⟨L.add⟩
instance an (L : LeftMod R) : Neg L.M := ⟨L.neg⟩
instance ag (L : LeftMod R) : AddCommGroup L.M where
  add := L.add
  neg := L.neg
  zero := L.zero
  add_assoc := L.add_assoc
  add_comm := L.add_comm
  zero_add := L.zero_add
  add_zero x := (L.add_comm _ _).trans (L.zero_add x)
  neg_add_cancel := L.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

def act (L : LeftMod R) (r : R.R) : L.M →+ L.M :=
  AddMonoidHom.mk' (L.smul r) (L.smul_add r)

def ah (f : LeftModHom R M N) : M.M →+ N.M :=
  AddMonoidHom.mk' f.toFun f.map_add

lemma he {f g : LeftModHom R M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact funext h

def reg (A : AssocRing) : LeftMod A :=
  ⟨A.R,A.zero,A.add,A.neg,A.mul,A.add_assoc,A.zero_add,A.add_comm,A.add_left_neg,
   A.left_distrib,A.right_distrib,A.mul_assoc,A.one_mul⟩

variable {d : ℕ}
lemma su (L : LeftMod R) (f : Fin d → L.M) : sumMod L f d = ∑ i, f i := by
  rw [Finset.sum_fin_eq_sum_range]
  suffices ∀ k, sumMod L f k = ∑ i ∈ Finset.range k, if h : i < d then f ⟨i,h⟩ else 0 from this d
  intro k
  induction k with
  | zero => rw [sumMod, Finset.range_zero, Finset.sum_empty]; rfl
  | succ k ih =>
    rw [sumMod, Finset.sum_range_succ, ih]
    split <;> first | rfl | exact (add_zero _).symm

section Tensor
variable (B : Bimod R S) (L : LeftMod S)
  (f : LeftModHom S L (rightAdjoint R S B M))
def ev : TensorExpr R S B L → M.M
  | .zero => 0
  | .pure b n => (f.toFun n).toFun b
  | .add x y => ev x + ev y
  | .neg x => -ev x

lemma evrel (x y) (h : TensorRel R S B L x y) : ev B L f x = ev B L f y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | add_congr _ _ i j => exact congrArg₂ M.add i j
  | neg_congr _ i => exact congrArg M.neg i
  | add_assoc => exact M.add_assoc _ _ _
  | add_comm => exact M.add_comm _ _
  | zero_add => exact M.zero_add _
  | add_left_neg => exact M.add_left_neg _
  | add_left a b n => exact (f.toFun n).map_add a b
  | add_right b n m => exact congrArg (fun g : LeftModHom R B.toLeftMod M => g.toFun b) (f.map_add n m)
  | smul_mid b s n => exact congrArg (fun g : LeftModHom R B.toLeftMod M => g.toFun b) (f.map_smul s n).symm

def unc : LeftModHom R (naivePullback R S B L) M where
  toFun := Quotient.lift (ev B L f) (evrel B L f)
  map_add x y := Quotient.inductionOn₂ x y fun _ _ => rfl
  map_smul r x := Quotient.inductionOn x fun e => by
    change ev B L f (tensorExprSmul r e) = act M r (ev B L f e)
    induction e with
    | pure b n => exact (f.toFun n).map_smul r b
    | _ => simp only [tensorExprSmul, ev, *, map_add, map_zero, map_neg]

def cur (g : LeftModHom R (naivePullback R S B L) M) :
    LeftModHom S L (rightAdjoint R S B M) where
  toFun n :=
    { toFun := fun b => g.toFun (pureTensor b n)
      map_add := fun x y => (congrArg g.toFun (Quotient.sound
        (TensorRel.add_left (B := B) (N := L) x y n))).trans (g.map_add (pureTensor x n) (pureTensor y n))
      map_smul := fun r b => g.map_smul r (pureTensor b n) }
  map_add n m := he fun b => (congrArg g.toFun (Quotient.sound
    (TensorRel.add_right (B := B) (N := L) b n m))).trans (g.map_add (pureTensor b n) (pureTensor b m))
  map_smul s n := he fun b => congrArg g.toFun (Quotient.sound
    (TensorRel.smul_mid (B := B) (N := L) b s n).symm)

lemma invcur (g : LeftModHom R (naivePullback R S B L) M) : unc B L (cur B L g) = g := by
  apply he
  intro x
  refine Quotient.inductionOn x ?_
  intro e
  let T := naivePullback R S B L
  let q : TensorExpr R S B L → T.M := Quotient.mk _
  change ev B L (cur B L g) e = ah g (q e)
  induction e with
  | zero => exact (map_zero (ah g)).symm
  | pure => rfl
  | add x y i j => rw [ev,i,j]; exact (g.map_add (q x) (q y)).symm
  | neg x i => rw [ev,i]; exact (map_neg (ah g) (q x)).symm
end Tensor

abbrev Bits (d : ℕ) := Fin d → Bool
def constB (d : ℕ) (b : Bool) : Bits d := fun _ => b
lemma cnt (v : Bits d) (k : ℕ) (h : k ≤ d) : countTrueBelow v k ≤ k := by
  induction k with
  | zero => simp [countTrueBelow]
  | succ k ih =>
    rw [countTrueBelow, dif_pos (show k < d by omega)]
    specialize ih (by omega)
    split <;> omega
lemma clear (v : Bits d) (i : Fin d) (hi : v i = true) (k : ℕ) (hk : k ≤ d) :
    countTrueBelow (setFalse v i) k + (if i.val < k then 1 else 0) = countTrueBelow v k := by
  induction k with
  | zero => simp [countTrueBelow]
  | succ k ih =>
    specialize ih (by omega)
    have h : k < d := hk
    simp only [countTrueBelow, dif_pos h]
    by_cases e : (⟨k,h⟩ : Fin d) = i
    · subst i; simp [setFalse, hi] at *; omega
    · have ne : k ≠ i.val := fun a => e (Fin.ext a)
      simp only [setFalse, if_neg e]
      split_ifs at * <;> omega
lemma wt (v : Bits d) (i : Fin d) (hi : v i = true) :
    bitWeight (setFalse v i) + 1 = bitWeight v := by
  simpa [bitWeight, i.isLt] using clear v i hi d le_rfl
lemma wc (d : ℕ) (b : Bool) : bitWeight (constB d b) = if b then d else 0 := by
  suffices ∀ k ≤ d, countTrueBelow (constB d b) k = if b then k else 0 from this d le_rfl
  intro k h
  induction k with
  | zero => simp [countTrueBelow]
  | succ k ih =>
    rw [countTrueBelow, dif_pos (show k < d from h), ih (by omega)]
    cases b <;> simp [constB,Nat.add_comm]
lemma low (v : Bits d) (h : bitWeight v = 0) : v = constB d false := by
  funext i
  cases e : v i with
  | false => rfl
  | true => have := wt v i e; omega
lemma high (v : Bits d) (h : bitWeight v = d) : v = constB d true := by
  funext i
  by_contra e
  let w : Bits d := fun j => if j = i then true else v j
  have a : setFalse w i = v := by
    funext j
    by_cases p : j = i
    · subst j; simp [setFalse,show v i = false from Bool.eq_false_iff.mpr e]
    · simp [setFalse,w,p]
  have b := wt w i (by simp [w])
  rw [a,h] at b
  exact Nat.not_succ_le_self d (b.trans_le (cnt w d le_rfl))

variable (D : RelDiffSys d) (L : LeftMod D.DX) {k : ℕ}
lemma fe {x y : DRForm D L k} (h : ∀ v, x.coeff v = y.coeff v) : x = y := by
  cases x; cases y; congr 1; exact funext h

def sg (n : ℕ) : L.M →+ L.M := AddMonoidHom.mk' (applySign L n) (by
  intro x y
  change applySign L n (L.add x y) = L.add _ _
  unfold applySign
  split
  · rfl
  · exact neg_add x y)

lemma sgact (n : ℕ) (r : D.DX.R) (x : L.M) :
    sg D L n (act L r x) = act L r (sg D L n x) := by
  change applySign L n _ = act L r (applySign L n x)
  unfold applySign
  split
  · rfl
  · exact (map_neg (act L r) x).symm

lemma comm (a b : D.DX.R) (e : D.DX.mul a b = D.DX.mul b a) (x : L.M) :
    act L a (act L b x) = act L b (act L a x) :=
  (L.mul_smul a b x).symm.trans ((congrArg (fun t => L.smul t x) e).trans (L.mul_smul b a x))

def step (v : Bits d) (i : Fin d) : L.M →+ L.M :=
  if v i then (sg D L (countTrueBelow v i.val)).comp (act L (D.deriv i)) else 0

lemma dc (x : DRForm D L k) (v : Bits d) (h : bitWeight v = k+1) :
    (dDRFun D L k x).coeff v = ∑ i, step D L v i (x.coeff (setFalse v i)) := by
  simp only [dDRFun,if_pos h,su]
  apply Finset.sum_congr rfl
  intro i _
  unfold step
  split <;> rfl

def diff (k : ℕ) : LeftModHom D.DY (drMod D L k) (drMod D L (k+1)) where
  toFun := dDRFun D L k
  map_add x y := by
    apply fe D L
    intro v
    by_cases h : bitWeight v = k+1
    · change _ = (dDRFun D L k x).coeff v + (dDRFun D L k y).coeff v
      erw [dc D L _ v h, dc D L _ v h, dc D L _ v h, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => map_add (step D L v i)
        (DRForm.coeff x (setFalse v i)) (DRForm.coeff y (setFalse v i))
    · exact Eq.trans (DRForm.support _ v h) (DRForm.support _ v h).symm
  map_smul r x := by
    apply fe D L
    intro v
    by_cases h : bitWeight v = k+1
    · let a := D.incl.toFun r
      change _ = act L a ((dDRFun D L k x).coeff v)
      erw [dc D L _ v h, dc D L _ v h,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      let z := DRForm.coeff x (setFalse v i)
      change step D L v i (act L a z) = act L a (step D L v i z)
      unfold step
      split
      · dsimp only [AddMonoidHom.comp_apply,a]
        rw [comm D L _ _ (D.deriv_incl_comm i r), sgact]
      · simp
    · exact Eq.trans (DRForm.support _ v h) (DRForm.support _ v h).symm

lemma signs (a b : ℕ) (x : L.M) :
    sg D L a (sg D L b x) + sg D L (b+1) (sg D L a x) = 0 := by
  change applySign L a (applySign L b x) + applySign L (b+1) (applySign L a x) = 0
  unfold applySign
  split_ifs <;> first | omega | simp only [show L.neg = Neg.neg from rfl,neg_neg,neg_add_cancel,add_neg_cancel]

def pair (x : DRForm D L k) (v : Bits d) (i j : Fin d) :=
  step D L v i (step D L (setFalse v i) j (x.coeff (setFalse (setFalse v i) j)))

lemma swap (x : DRForm D L k) (v : Bits d) (i j : Fin d) (h : i < j) :
    pair D L x v i j + pair D L x v j i = 0 := by
  have e : setFalse (setFalse v i) j = setFalse (setFalse v j) i := by
    funext l; unfold setFalse; split_ifs <;> rfl
  by_cases a : v i = true
  · by_cases b : v j = true
    · have p := clear v i a j.val j.isLt.le
      have q := clear v j b i.val i.isLt.le
      rw [if_pos (show i.val < j.val from h)] at p
      rw [if_neg (show ¬ j.val < i.val from not_lt.mpr h.le),Nat.add_zero] at q
      unfold pair step
      rw [e,if_pos a,if_pos b,if_pos (show setFalse v i j = true by simp [setFalse,h.ne',b]),
        if_pos (show setFalse v j i = true by simp [setFalse,h.ne,a])]
      simp only [AddMonoidHom.comp_apply,q,← p,← sgact]
      rw [comm D L _ _ (D.deriv_comm i j)]
      exact signs D L _ _ _
    · simp [pair,step,setFalse,b,h.ne']
  · simp [pair,step,setFalse,a,h.ne]

lemma square (x : DRForm D L k) : dDRFun D L (k+1) (dDRFun D L k x) = drZero D L (k+2) := by
  apply fe D L
  intro v
  by_cases h : bitWeight v = k+2
  · rw [dc D L _ v h]
    change _ = (0 : L.M)
    have t : ∀ i, step D L v i ((dDRFun D L k x).coeff (setFalse v i)) =
        ∑ j, pair D L x v i j := by
      intro i
      by_cases a : v i = true
      · rw [dc D L x _ (by have := wt v i a; omega),map_sum]; rfl
      · simp [pair,step,a]
    simp_rw [t]
    rw [← Fintype.sum_prod_type' ]
    have diag : ∀ i, pair D L x v i i = 0 := by intro i; simp [pair,step,setFalse]
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i,j⟩
      change pair D L x v i j + pair D L x v j i = 0
      rcases lt_trichotomy i j with l|rfl|l
      · exact swap D L x v i j l
      · simp [diag]
      · rw [add_comm]; exact swap D L x v j i l
    · rintro ⟨i,j⟩ hn e
      have : j = i := congrArg Prod.fst e
      subst j; exact hn (diag i)
    · simp
    · simp
  · exact DRForm.support _ v h

section
variable (A : LeftMod R) (P : AddSubgroup A.M)
  (st : ∀ r x, x ∈ P → act A r x ∈ P)
abbrev proj := QuotientAddGroup.mk' P
lemma eqp (x y : A.M) : proj A P x = proj A P y ↔ x - y ∈ P := by
  exact QuotientAddGroup.eq_iff_sub_mem
def descend (f : A.M →+ A.M) (h : ∀ x, x ∈ P → f x ∈ P) :
    A.M ⧸ P →+ A.M ⧸ P :=
  QuotientAddGroup.lift P ((proj A P).comp f) (by
    intro x hx
    change proj A P (f x) = 0
    rw [← map_zero (proj A P), eqp,sub_zero]
    exact h x hx)

def qm (st : ∀ r x, x ∈ P → act A r x ∈ P) : LeftMod R where
  M := A.M ⧸ P
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul r := descend A P (act A r) (st r)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  smul_add _ := map_add _
  add_smul r s x := Quotient.inductionOn x fun y => congrArg (proj A P) (A.add_smul r s y)
  mul_smul r s x := Quotient.inductionOn x fun y => congrArg (proj A P) (A.mul_smul r s y)
  one_smul x := Quotient.inductionOn x fun y => congrArg (proj A P) (A.one_smul y)
end

instance formAG : AddCommGroup (DRForm D L k) := ag (drMod D L k)
def cycles (k : ℕ) : LeftMod D.DY where
  M := DRCycle D L k
  zero := ⟨_,map_zero (ah (diff D L k))⟩
  add x y := ⟨_,(diff D L k).map_add x.val y.val |>.trans
    ((congrArg₂ (drMod D L (k+1)).add x.property y.property).trans ((drMod D L (k+1)).zero_add _))⟩
  neg x := ⟨_,(map_neg (ah (diff D L k)) x.val).trans
    ((congrArg (drMod D L (k+1)).neg x.property).trans (neg_zero (G := (drMod D L (k+1)).M)))⟩
  smul r x := ⟨_,((diff D L k).map_smul r x.val).trans
    ((congrArg ((drMod D L (k+1)).smul r) x.property).trans (map_zero (act (drMod D L (k+1)) r)))⟩
  add_assoc x y z := Subtype.ext ((drMod D L k).add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext ((drMod D L k).zero_add x.val)
  add_comm x y := Subtype.ext ((drMod D L k).add_comm x.val y.val)
  add_left_neg x := Subtype.ext ((drMod D L k).add_left_neg x.val)
  smul_add r x y := Subtype.ext ((drMod D L k).smul_add r x.val y.val)
  add_smul r s x := Subtype.ext ((drMod D L k).add_smul r s x.val)
  mul_smul r s x := Subtype.ext ((drMod D L k).mul_smul r s x.val)
  one_smul x := Subtype.ext ((drMod D L k).one_smul x.val)

instance cyAG : AddCommGroup (DRCycle D L k) := ag (cycles D L k)
def bd : (k : ℕ) → AddSubgroup (cycles D L k).M
  | 0 => ⊥
  | j+1 => (ah (diff D L j)).range.comap
    (AddMonoidHom.mk' (fun x : (cycles D L (j+1)).M => (x.val : (drMod D L (j+1)).M)) (fun _ _ => rfl))

lemma stable (k : ℕ) : ∀ r x, x ∈ bd D L k → act (cycles D L k) r x ∈ bd D L k := by
  cases k with
  | zero =>
    intro r x h
    change x = 0 at h
    change _ = 0
    rw [h,map_zero]
  | succ j =>
    intro r x h
    change ∃ y, (diff D L j).toFun y = x.val at h
    obtain ⟨y,hy⟩ := h
    exact ⟨(drMod D L j).smul r y, ((diff D L j).map_smul r y).trans
      (congrArg ((drMod D L (j+1)).smul r) hy)⟩

def coh (k : ℕ) := qm (cycles D L k) (bd D L k) (stable D L k)
def cp (k : ℕ) : DRCycle D L k → (coh D L k).M := proj (cycles D L k) (bd D L k)
lemma cpeq (k : ℕ) (x y : DRCycle D L k) :
    cp D L k x = cp D L k y ↔ DRBoundaryRel D L k x y := by
  unfold cp
  refine (eqp (cycles D L k) (bd D L k) x y).trans ?_
  cases k with
  | zero =>
    change ((x : (cycles D L 0).M) - (y : (cycles D L 0).M)) = 0 ↔ x.val = y.val
    rw [sub_eq_zero]
    exact ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩
  | succ j =>
    exact ⟨fun ⟨a,h⟩ => ⟨a,h.symm⟩,fun ⟨a,h⟩ => ⟨a,h.symm⟩⟩

lemma gm (k : ℕ) : IsGaussManinCohom D L k (coh D L k) := by
  let f : drCohomCarrier D L k → (coh D L k).M :=
    Quot.lift (cp D L k) fun a b => (cpeq D L k a b).mpr
  let g : (coh D L k).M → drCohomCarrier D L k :=
    Quotient.lift (s := QuotientAddGroup.leftRel (bd D L k))
      (fun a => Quot.mk (DRBoundaryRel D L k) a)
      (fun a b h => Quot.sound ((cpeq D L k a b).mp (Quotient.sound h)))
  exact ⟨g,f,fun x => Quotient.inductionOn x (fun _ => rfl),
    fun y => Quot.inductionOn y (fun _ => rfl),fun _ => rfl,fun _ _ _ _ _ => ⟨rfl,rfl⟩⟩

instance ringAG (A : AssocRing) : AddCommGroup A.R := ag (reg A)
def rt (A : AssocRing) (r : A.R) : A.R →+ A.R :=
  AddMonoidHom.mk' (fun x => A.mul x r) (fun x y => A.right_distrib x y r)
lemma sr (A : AssocRing) (f : Fin d → A.R) : sumRing A f d = ∑ i, f i := by
  refine Eq.trans ?_ (su (reg A) f)
  suffices ∀ n, sumRing A f n = sumMod (reg A) f n from this d
  intro n
  induction n with
  | zero => rfl
  | succ n ih => erw [sumRing,sumMod.eq_def,ih]; rfl
def ideal : AddSubgroup D.DX.R :=
  (AddMonoidHom.mk' (fun c : Fin d → D.DX.R => ∑ i, rt D.DX (D.deriv i) (c i))
    (by intro x y; simp [Finset.sum_add_distrib])).range
lemma im (x : D.DX.R) : x ∈ ideal D ↔ InRelLeftIdeal D x := by
  unfold InRelLeftIdeal
  simp_rw [sr]
  exact ⟨fun ⟨c,h⟩ => ⟨c,h.symm⟩,fun ⟨c,h⟩ => ⟨c,h.symm⟩⟩
lemma ist (r : D.DX.R) (x : D.DX.R) (h : x ∈ ideal D) : act (reg D.DX) r x ∈ ideal D := by
  change ∃ c : Fin d → D.DX.R, (∑ i, D.DX.mul (c i) (D.deriv i)) = x at h
  obtain ⟨c,rfl⟩ := h
  refine ⟨fun i => D.DX.mul r (c i), ?_⟩
  erw [map_sum]
  change (∑ i, D.DX.mul (D.DX.mul r (c i)) (D.deriv i)) = ∑ i, D.DX.mul r (D.DX.mul (c i) (D.deriv i))
  exact Finset.sum_congr rfl fun i _ => D.DX.mul_assoc _ _ _
lemma rst (p : D.DY.R) (x : D.DX.R) (h : x ∈ ideal D) :
    rt D.DX (D.incl.toFun p) x ∈ ideal D := by
  change ∃ c : Fin d → D.DX.R, (∑ i, D.DX.mul (c i) (D.deriv i)) = x at h
  obtain ⟨c,rfl⟩ := h
  refine ⟨fun i => D.DX.mul (c i) (D.incl.toFun p), ?_⟩
  rw [map_sum]
  change (∑ i, D.DX.mul (D.DX.mul (c i) (D.incl.toFun p)) (D.deriv i)) = _
  apply Finset.sum_congr rfl
  intro i _
  exact (D.DX.mul_assoc _ _ _).trans ((congrArg (D.DX.mul (c i))
    (D.deriv_incl_comm i p).symm).trans (D.DX.mul_assoc _ _ _).symm)

def tb : Bimod D.DX D.DY :=
  let A := qm (reg D.DX) (ideal D) (ist D)
  let q := proj (reg D.DX) (ideal D)
  { B := A.M
    zero := A.zero
    add := A.add
    neg := A.neg
    lsmul := A.smul
    rsmul := fun x p => descend (reg D.DX) (ideal D) (rt D.DX (D.incl.toFun p)) (rst D p) x
    add_assoc := A.add_assoc
    zero_add := A.zero_add
    add_comm := A.add_comm
    add_left_neg := A.add_left_neg
    lsmul_add := A.smul_add
    add_lsmul := A.add_smul
    mul_lsmul := A.mul_smul
    one_lsmul := A.one_smul
    rsmul_add := fun x y p => Quotient.inductionOn₂ x y fun a b =>
      congrArg q (D.DX.right_distrib a b (D.incl.toFun p))
    add_rsmul := fun x p t => Quotient.inductionOn x fun a =>
      congrArg q ((congrArg (D.DX.mul a) (D.incl.map_add p t)).trans (D.DX.left_distrib _ _ _))
    rsmul_mul := fun x p t => Quotient.inductionOn x fun a =>
      congrArg q ((congrArg (D.DX.mul a) (D.incl.map_mul p t)).trans (D.DX.mul_assoc _ _ _).symm)
    rsmul_one := fun x => Quotient.inductionOn x fun a =>
      congrArg q ((congrArg (D.DX.mul a) D.incl.map_one).trans (D.DX.mul_one _))
    lr_comm := fun r x p => Quotient.inductionOn x fun a =>
      congrArg q (D.DX.mul_assoc r a (D.incl.toFun p)).symm }
def qb : D.DX.R → (tb D).B := proj (reg D.DX) (ideal D)
lemma qbe (x y : D.DX.R) : qb D x = qb D y ↔ TransferRel D x y :=
  (eqp (reg D.DX) (ideal D) x y).trans (im D (D.DX.add x (D.DX.neg y)))

def point (b : Bool) (k : ℕ) (x : L.M) : DRForm D L k where
  coeff v := if bitWeight v = k ∧ v = constB d b then x else 0
  support v h := by simp [h]; rfl

lemma pointval (b : Bool) (x : L.M) (h : bitWeight (constB d b) = k) :
    (point D L b k x).coeff (constB d b) = x := if_pos ⟨h,rfl⟩
lemma extlow {x y : DRForm D L 0} (e : x.coeff (constB d false) = y.coeff (constB d false)) :
    x = y := by
  apply fe D L
  intro v
  by_cases h : bitWeight v = 0
  · rw [low v h,e]
  · rw [x.support v h,y.support v h]
lemma exthi {x y : DRForm D L d} (e : x.coeff (constB d true) = y.coeff (constB d true)) :
    x = y := by
  apply fe D L
  intro v
  by_cases h : bitWeight v = d
  · rw [high v h,e]
  · rw [x.support v h,y.support v h]

lemma horiz (x : DRForm D L 0) : dDRFun D L 0 x = drZero D L 1 ↔
    ∀ i, L.smul (D.deriv i) (x.coeff (constB d false)) = L.zero := by
  constructor
  · intro h i
    let v : Bits d := fun j => decide (j = i)
    have a : v i = true := by simp [v]
    have b : setFalse v i = constB d false := by
      funext j; by_cases e : j = i <;> simp [v,setFalse,e,constB]
    have c := wt v i a
    rw [b,wc] at c
    have e := congrArg (fun z : DRForm D L 1 => z.coeff v) h
    change (dDRFun D L 0 x).coeff v = (0 : L.M) at e
    rw [dc D L x v c.symm, Finset.sum_eq_single i] at e
    · rw [b,step,if_pos a,AddMonoidHom.comp_apply] at e
      change applySign L _ (L.smul _ _) = (0 : L.M) at e
      unfold applySign at e
      split at e
      · exact e
      · exact neg_eq_zero.mp e
    · intro j _ ne; simp [step,v,ne]
    · simp
  · intro h
    apply fe D L
    intro v
    by_cases a : bitWeight v = 0+1
    · rw [dc D L x v a]
      apply Finset.sum_eq_zero
      intro i _
      unfold step
      split
      next b =>
        rw [low _ (show bitWeight (setFalse v i) = 0 by have := wt v i b; omega),
          AddMonoidHom.comp_apply]
        exact (congrArg (sg D L _) (h i)).trans (map_zero _)
      · rfl
    · exact DRForm.support _ v a

abbrev HomT := LeftModHom D.DX (tb D).toLeftMod L
def ev1 (f : HomT D L) := f.toFun (qb D D.DX.one)
lemma evmul (f : HomT D L) (r : D.DX.R) :
    f.toFun (qb D r) = L.smul r (ev1 D L f) :=
  (congrArg (fun t => f.toFun (qb D t)) (D.DX.mul_one r).symm).trans
    (f.map_smul r (qb D D.DX.one))
lemma evkill (f : HomT D L) (i : Fin d) : L.smul (D.deriv i) (ev1 D L f) = L.zero := by
  rw [← evmul]
  have e : qb D (D.deriv i) = qb D D.DX.zero := by
    refine (eqp (reg D.DX) (ideal D) _ _).mpr ?_
    change D.deriv i - (0 : D.DX.R) ∈ ideal D
    rw [sub_zero,im]
    refine ⟨fun j => if j = i then D.DX.one else D.DX.zero, ?_⟩
    rw [sr,Finset.sum_eq_single i]
    · simp [D.DX.one_mul]
    · intro j _ hj
      simp only [if_neg hj]
      exact map_zero (rt D.DX (D.deriv j))
    · simp
  rw [e]
  exact map_zero (ah f)

def orbit (m : L.M) : D.DX.R →+ L.M :=
  AddMonoidHom.mk' (fun r => L.smul r m) (fun r s => L.add_smul r s m)
def liftH (m : L.M) (h : ∀ i, L.smul (D.deriv i) m = L.zero) : HomT D L where
  toFun := QuotientAddGroup.lift (ideal D) (orbit D L m) (by
    intro x hx
    obtain ⟨c,rfl⟩ := (im D x).mp hx
    change orbit D L m _ = 0
    rw [sr,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change L.smul _ m = L.zero
    rw [L.mul_smul,h]
    exact map_zero (act L (c i)))
  map_add x y := Quotient.inductionOn₂ x y fun a b => L.add_smul a b m
  map_smul r x := Quotient.inductionOn x fun a => L.mul_smul r a m

def zc (f : HomT D L) : DRCycle D L 0 :=
  ⟨point D L false 0 (ev1 D L f), (horiz D L _).mpr (by
    rw [pointval D L _ _ (by simp [wc])]
    exact evkill D L f)⟩
lemma zv (f : HomT D L) : (zc D L f).val.coeff (constB d false) = ev1 D L f :=
  pointval D L _ _ (by simp [wc])

def zmap : LeftModHom D.DY (rightAdjoint D.DX D.DY (tb D) L) (coh D L 0) where
  toFun f := cp D L 0 (zc D L f)
  map_add f g := by
    refine (cpeq D L 0 _ (⟨_,_⟩ : DRCycle D L 0)).mpr ?_
    apply extlow D L
    erw [zv]
    exact (congrArg₂ L.add (zv D L f) (zv D L g)).symm
  map_smul r f := by
    refine (cpeq D L 0 _ (⟨_,_⟩ : DRCycle D L 0)).mpr ?_
    apply extlow D L
    erw [zv]
    change LeftModHom.toFun f (qb D (D.DX.mul D.DX.one (D.incl.toFun r))) =
      L.smul (D.incl.toFun r) ((zc D L f).val.coeff (constB d false))
    erw [D.DX.one_mul,zv]
    exact evmul D L f _

lemma isoOf (f : LeftModHom R M N) (h : Function.Bijective f.toFun) :
    Nonempty (LeftModIso R M N) := by
  let e := Equiv.ofBijective f.toFun h
  have t : ∀ x, f.toFun (e.symm x) = x := e.apply_symm_apply
  refine ⟨⟨f,⟨e.symm,?_,?_⟩,e.symm_apply_apply,t⟩⟩
  · intro x y; apply h.1; rw [t,f.map_add,t,t]
  · intro r x; apply h.1; rw [t,f.map_smul,t]

lemma ziso : Nonempty (LeftModIso D.DY (rightAdjoint D.DX D.DY (tb D) L) (coh D L 0)) := by
  apply isoOf (zmap D L)
  constructor
  · intro f g h
    have e : (zc D L f).val = (zc D L g).val := (cpeq D L 0 _ _).mp h
    have a : ev1 D L f = ev1 D L g := by erw [← zv,← zv,e]
    apply he
    intro x
    refine Quotient.inductionOn x ?_
    intro r
    change LeftModHom.toFun f (qb D r) = LeftModHom.toFun g (qb D r)
    exact (evmul D L f r).trans ((congrArg (L.smul r) a).trans (evmul D L g r).symm)
  · intro y
    refine Quotient.inductionOn y ?_
    intro x
    let z : DRCycle D L 0 := x
    let m := z.val.coeff (constB d false)
    let f := liftH D L m ((horiz D L z.val).mp z.property)
    refine ⟨f,(cpeq D L 0 (zc D L f) z).mpr (extlow D L ?_)⟩
    erw [zv]
    exact L.one_smul m

def tc (x : L.M) : DRCycle D L d :=
  ⟨point D L true d x,by
    apply fe D L
    intro v
    exact DRForm.support _ v (Nat.ne_of_lt (Nat.lt_succ_of_le (cnt v d le_rfl)))⟩
lemma tv (x : L.M) : (tc D L x).val.coeff (constB d true) = x :=
  pointval D L _ _ (by simp [wc])
def topq (x : L.M) := cp D L d (tc D L x)
lemma tadd (x y : L.M) :
    (coh D L d).add (topq D L x) (topq D L y) = topq D L (L.add x y) := by
  refine congrArg (cp D L d) (show (cycles D L d).add (tc D L x) (tc D L y) =
    tc D L (L.add x y) from Subtype.ext (exthi D L ?_))
  exact (congrArg₂ L.add (tv D L x) (tv D L y)).trans (tv D L _).symm
lemma tsm (r : D.DY.R) (x : L.M) :
    (coh D L d).smul r (topq D L x) = topq D L (L.smul (D.incl.toFun r) x) := by
  refine congrArg (cp D L d) (show (cycles D L d).smul r (tc D L x) =
    tc D L _ from Subtype.ext (exthi D L ?_))
  exact (congrArg (L.smul (D.incl.toFun r)) (tv D L x)).trans (tv D L _).symm

lemma ss (n : ℕ) (x : L.M) : sg D L n (sg D L n x) = x := by
  change applySign L n (applySign L n x) = x
  unfold applySign
  split
  · rfl
  · exact neg_neg x

lemma holes : Function.Injective (setFalse (constB d true)) := by
  intro i j e
  by_contra h
  have := congrFun e i
  simp [setFalse,constB,h] at this

section
variable (E : RelDiffSys (k+1)) (A : LeftMod E.DX)
def readC (x : DRForm E A k) (i : Fin (k+1)) :=
  sg E A (countTrueBelow (constB (k+1) true) i.val) (x.coeff (setFalse (constB (k+1) true) i))
lemma readSurj : Function.Surjective (readC E A) := by
  intro c
  let v := constB (k+1) true
  let f := Function.extend (setFalse v) (fun i => sg E A (countTrueBelow v i.val) (c i)) (fun _ => 0)
  refine ⟨⟨fun w => if bitWeight w = k then f w else 0,fun w h => if_neg h⟩,?_⟩
  funext i
  have e : bitWeight (setFalse v i) = k := by
    have a := wt v i rfl
    have b : bitWeight v = k+1 := by simp [v,wc]
    omega
  change sg E A _ (if bitWeight (setFalse v i) = k then f (setFalse v i) else 0) = c i
  rw [if_pos e]
  unfold f v
  rw [holes.extend_apply,ss]
lemma readDiff (x : DRForm E A k) :
    (dDRFun E A k x).coeff (constB (k+1) true) =
      sumMod A (fun i => A.smul (E.deriv i) (readC E A x i)) (k+1) := by
  rw [dc E A x _ (by simp [wc]),su]
  apply Finset.sum_congr rfl
  intro i _
  unfold step
  rw [if_pos (show constB (k+1) true i = true from rfl),AddMonoidHom.comp_apply,sgact]
  rfl
end

lemma teq (x y : L.M) : topq D L x = topq D L y ↔ CoinvarRel D L x y := by
  unfold topq CoinvarRel InDerivIm
  rw [cpeq]
  cases d with
  | zero =>
    change (tc D L x).val = (tc D L y).val ↔ _
    constructor
    · intro e
      have h : x = y := by rw [← tv D L x,← tv D L y,e]
      subst y
      exact ⟨Fin.elim0,add_neg_cancel x⟩
    · rintro ⟨c,h⟩
      have e : x = y := sub_eq_zero.mp (show x - y = 0 from h)
      rw [e]
  | succ j =>
    constructor
    · rintro ⟨a,h⟩
      refine ⟨readC D L a,?_⟩
      rw [← readDiff,← h]
      exact (congrArg₂ L.add (tv D L x) (congrArg L.neg (tv D L y))).symm
    · rintro ⟨c,h⟩
      obtain ⟨a,rfl⟩ := readSurj D L c
      refine ⟨a,exthi D L ?_⟩
      exact (congrArg₂ L.add (tv D L x) (congrArg L.neg (tv D L y))).trans
        (h.trans (readDiff D L a).symm)

def oneD : RelDiffSys 1 where
  DY := intRing
  DX := intRing
  incl := ⟨id,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  deriv := fun _ => (2 : ℤ)
  deriv_comm _ _ := rfl
  deriv_incl_comm _ p := Int.mul_comm 2 p

lemma parity (x y : ℤ) : x % 2 = y % 2 ↔ CoinvarRel oneD (reg intRing) x y := by
  constructor
  · intro h
    refine ⟨fun _ => (x-y)/2,?_⟩
    change x + -y = 0 + 2 * ((x-y)/2)
    omega
  · rintro ⟨c,h⟩
    let a : ℤ := c 0
    change x + -y = 0 + 2 * a at h
    omega
def asZ (x : (reg intRing).M) : ℤ := x
def dbl : LeftModHom oneD.DX (reg intRing) (reg intRing) :=
  ⟨fun x => Int.mul (asZ x) 2,fun x y => Int.add_mul x y 2,fun r x => Int.mul_assoc r x 2⟩

lemma shift (k : ℕ) : drCohomCarrier D L k = gmCohomCarrier D L ((k : ℤ) - d) := by
  unfold gmCohomCarrier gmDegree
  rw [sub_add_cancel,if_pos (Int.natCast_nonneg k),Int.toNat_natCast]

def ii (A : LeftMod R) : LeftModIso R A A :=
  ⟨⟨id,fun _ _ => rfl,fun _ _ => rfl⟩,⟨id,fun _ _ => rfl,fun _ _ => rfl⟩,
    fun _ => rfl,fun _ => rfl⟩
end Aux
open Aux
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_373694.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro R S B N M
    exact ⟨cur B N,unc B N,invcur B N,fun _ => rfl,fun _ _ _ => rfl⟩
  · intro R S B A C E u v inj z
    refine ⟨fun f g h => he fun b => inj _ _ (congrArg
      (fun t : LeftModHom R B.toLeftMod C => t.toFun b) h),
      fun f => he fun b => z (f.toFun b),?_⟩
    intro sec f h
    let a := fun b => sec (f.toFun b) (congrArg
      (fun t : LeftModHom R B.toLeftMod E => t.toFun b) h)
    refine ⟨⟨fun b => (a b).val,?_,?_⟩,he fun b => (a b).property⟩
    · intro x y
      apply inj
      rw [(a _).property,u.map_add,(a x).property,(a y).property,f.map_add]
    · intro r x
      apply inj
      rw [(a _).property,u.map_smul,(a x).property,f.map_smul]
  · intro d D L k
    exact ⟨square D L,(diff D L k).map_add,(diff D L k).map_smul,coh D L k,gm D L k⟩
  · intro d D L
    refine ⟨tb D,qb D,coh D L 0,coh D L d,coh D L d,qbe D,fun _ _ => rfl,
      fun _ _ => rfl,gm D L 0,gm D L d,⟨topq D L,teq D L,tadd D L,tsm D L⟩,
      ziso D L,⟨ii _⟩,?_⟩
    intro k _
    let e := Equiv.cast (shift D L k)
    exact ⟨e,e.symm,e.symm_apply_apply,e.apply_symm_apply⟩
  · intro f n
    cases n <;> simp [zEndComp,weylD,weylT] <;> ring
  · intro f
    simp [weylD,show ∀ n : ℕ, (n : ℤ) + 1 ≠ 0 by intro n; omega]
  · refine ⟨oneD,reg intRing,fun x => asZ x % 2,rfl,?_,parity,⟨(0 : ℤ),(1 : ℤ),by decide⟩,
      dbl,?_,(0 : ℤ),(1 : ℤ),fun h => ?_,(parity 0 2).mp (by decide)⟩
    · intro m h
      change 2 * asZ m = 0 at h
      change asZ m = 0
      omega
    · intro x y h
      change asZ x * 2 = asZ y * 2 at h
      change asZ x = asZ y
      omega
    · exact (by decide : (0 : ℤ) % 2 ≠ 1 % 2) ((parity 0 1).mpr h)
