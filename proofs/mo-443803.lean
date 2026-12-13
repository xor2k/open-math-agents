import OMAStatements.S_mo_443803
import Mathlib

open OMA.S_mo_443803

namespace TorusProof

variable {n : ℕ} {R S : CRing}

local instance ringOf (R : CRing) : CommRing R.carrier := by
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  exact { Ring.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
            R.one_mul R.mul_one R.left_distrib R.right_distrib with
          mul_comm := R.mul_comm }

lemma fs (f : Fin n → R.carrier) : finSum R f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]; rfl
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma fp (f : Fin n → R.carrier) : finProd R f = ∏ i, f i := by
  induction n with
  | zero => simp [finProd]; rfl
  | succ n ih => rw [finProd, ih, Fin.prod_univ_castSucc]; rfl

def pe (p : Perm n) : Equiv.Perm (Fin n) :=
  ⟨p.toFun, p.invFun, p.left_inv, p.right_inv⟩

def back (p : Equiv.Perm (Fin n)) : Perm n :=
  ⟨p, p.symm, p.symm_apply_apply, p.apply_symm_apply⟩

def ins (x : Fin (n+1) × Equiv.Perm (Fin n)) :=
  pe (insertAt x.1 (back x.2))

lemma insBij (n : ℕ) : Function.Bijective (ins (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  rintro ⟨p, a⟩ ⟨q, b⟩ h
  have hp := DFunLike.congr_fun h (Fin.last n)
  simp [ins, pe, insertAt] at hp
  subst q
  suffices a = b by rw [this]
  ext i
  have hi := DFunLike.congr_fun h i.castSucc
  simp [ins, pe, insertAt, back, i.isLt] at hi
  by_cases ha : (a i).val < p.val <;> by_cases hb : (b i).val < p.val <;>
    simp [ha, hb] at hi <;> omega

lemma sumFin {M : Type} [AddCommMonoid M] (f : Fin n → M) :
    ((allFin n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp [allFin]
  | succ n ih => simp [allFin, ih, Fin.sum_univ_castSucc]

lemma sumFlat {M α β : Type} [AddCommMonoid M] (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l <;> simp_all

lemma sumPerm {M : Type} [AddCommMonoid M] (f : Perm n → M) :
    ((allPerms n).map f).sum = ∑ p : Equiv.Perm (Fin n), f (back p) := by
  induction n with
  | zero =>
    rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0))]
    simp [allPerms]
    rfl
  | succ n ih =>
    rw [allPerms, sumFlat, sumFin, ← Equiv.sum_comp (Equiv.ofBijective _ (insBij n)),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [List.map_map, ih]
    rfl

def parityVal (b : Bool) : ℤˣ := if b then -1 else 1

lemma foldProd (f : Bool → Fin n → Bool) (g : Fin n → ℤˣ)
    (h : ∀ b i, parityVal (f b i) = parityVal b * g i) (b : Bool) :
    parityVal ((allFin n).foldl f b) = parityVal b * ∏ i, g i := by
  induction n with
  | zero => simp [allFin]
  | succ n ih =>
    rw [allFin, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil, h,
      ih _ (fun i => g i.castSucc) (fun c i => h c i.castSucc),
      Fin.prod_univ_castSucc, mul_assoc]

lemma parity (p : Perm n) : parityVal (permParity p) = (pe p).sign := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  unfold permParity
  refine (foldProd _ (fun i => ∏ j ∈ Finset.Ioi i, if pe p i < pe p j then 1 else -1)
    ?_ false).trans (one_mul _)
  intro b i
  have he : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext; simp
  rw [he, Finset.prod_filter]
  apply foldProd
  intro c j
  change parityVal (if (decide (i.val < j.val) && decide (pe p j < pe p i)) then !c else c) = _
  by_cases h : i < j
  · rcases lt_or_gt_of_ne ((pe p).injective.ne h.ne) with e | e
    · simp [show i.val < j.val from h, h, e, e.not_gt]
    · cases c <;> simp [show i.val < j.val from h, h, e, e.not_gt, parityVal]
  · simp [show ¬ i.val < j.val from h, h]

lemma signCast (R : CRing) (p : Perm n) :
    permSign R p = (((pe p).sign : ℤ) : R.carrier) := by
  rw [← parity]
  unfold permSign parityVal
  split <;> simp <;> rfl

def mx (A : Mat R n) : Matrix (Fin n) (Fin n) R.carrier := Matrix.of A

lemma mxMul (A B : Mat R n) : mx (matMul R A B) = mx A * mx B := by
  ext i j
  change finSum R _ = _
  rw [fs, Matrix.mul_apply]
  rfl

lemma detEq (A : Mat R n) : leibnizDet R A = (mx A).det := by
  have ls : ∀ l, listSum R l = List.sum l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [listSum, ih, List.sum_cons]; rfl
  rw [leibnizDet, ls, sumPerm, ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro p _
  rw [signCast, fp]
  rfl

lemma detMul (A B : Mat R n) :
    leibnizDet R (matMul R A B) = R.mul (leibnizDet R A) (leibnizDet R B) := by
  rw [detEq, mxMul, Matrix.det_mul, detEq, detEq]
  rfl

lemma detMono (p : Perm n) (t : Fin n → UnitElem R) :
    leibnizDet R (monomialMat R p t) =
      R.mul (permSign R p) (finProd R (fun i => (t i).val)) := by
  have hm : mx (monomialMat R p t) =
      (Matrix.diagonal (fun i => (t i).val)).submatrix (pe p).symm id := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.symm_apply_eq, id_eq]
    change (if i = pe p j then (t j).val else (0 : R.carrier)) = _
    split
    · subst i
      simp
    · simp_all
  rw [detEq, hm, Matrix.det_permute, Matrix.det_diagonal, signCast, fp]
  simp only [← Equiv.Perm.inv_def, Equiv.Perm.sign_inv]
  rfl

lemma mulMono (p q : Perm n) (t u : Fin n → UnitElem R) :
    matMul R (monomialMat R p t) (monomialMat R q u) =
      monomialMat R (p.comp q) (NTSL.mulDiag t q u) := by
  funext i j
  unfold matMul
  rw [fs, Finset.sum_eq_single (q.toFun j)]
  · change (if i = p.toFun (q.toFun j) then (t (q.toFun j)).val else 0) *
        (if q.toFun j = q.toFun j then (u j).val else 0) =
        if i = p.toFun (q.toFun j) then (t (q.toFun j)).val * (u j).val else 0
    split <;> simp
  · intro k _ h
    simp only [monomialMat, if_neg h]
    exact mul_zero _
  · simp

lemma liftPerm (hn : 0 < n) (R : CRing) (p : Perm n) :
    ∃ x : NTSL n R, x.perm = p := by
  let a : Fin n := ⟨0, hn⟩
  have hs : permSign R p * permSign R p = 1 := by
    rw [signCast, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  let t : Fin n → UnitElem R := fun i =>
    if i = a then ⟨_, _, hs, hs⟩ else ⟨R.one, R.one, R.one_mul _, R.one_mul _⟩
  refine ⟨⟨p, t, ?_⟩, rfl⟩
  rw [fp, Finset.prod_eq_single a]
  · simp [t]; exact hs
  · intro i _ h
    simp [t, h]; rfl
  · simp

def mu (f : CRingHom R S) (u : UnitElem R) : UnitElem S :=
  ⟨f.toFun u.val, f.toFun u.inv,
   by rw [← f.map_mul, u.mul_inv, f.map_one],
   by rw [← f.map_mul, u.inv_mul, f.map_one]⟩

lemma mapMono (f : CRingHom R S) (p : Perm n) (t : Fin n → UnitElem R) :
    mapMat f (monomialMat R p t) = monomialMat S p (fun a => mu f (t a)) := by
  funext i j
  simp only [mapMat, monomialMat, mu, apply_ite f.toFun, f.map_zero]

lemma monoEq {p q : Perm n} {t u : Fin n → UnitElem R}
    (h : monomialMat R p t = monomialMat R q u) (a : Fin n) :
    (R.one ≠ R.zero → p.toFun a = q.toFun a) ∧ (t a).val = (u a).val := by
  have hp := congrFun (congrFun h (p.toFun a)) a
  have hq := congrFun (congrFun h (q.toFun a)) a
  by_cases e : p.toFun a = q.toFun a
  · exact ⟨fun _ => e, by simpa [monomialMat, e] using hp⟩
  simp [monomialMat, e, Ne.symm e] at hp hq
  refine ⟨fun hn => (hn ?_).elim, hp.trans hq⟩
  rw [← (t a).mul_inv, hp]
  exact zero_mul _

def dataOf {C : CechCover} (g : SLCocycle C n) (m : ∀ i j, NTSL n (C.O2 i j))
    (hm : ∀ i j, (g.trans i j).toGL.mat = monomialMat (C.O2 i j) (m i j).perm (m i j).diag) :
    EtaleCoverLineBundle C n := by
  have hc := g.cocycle
  simp only [hm, mapMono, mulMono] at hc
  have hd := g.diag_id
  have one (A : CRing) : matOne A n = monomialMat A (Perm.id n)
      (fun _ => ⟨A.one, A.one, A.one_mul _, A.one_mul _⟩) := rfl
  simp only [hm, mapMono, one] at hd
  exact {
    coverPerm := fun i j => (m i j).perm
    lineTrans := fun i j => (m i j).diag
    cover_cocycle := fun i j k h a => (monoEq (hc i j k) a).1 h
    cover_diag := fun i h a => (monoEq (hd i) a).1 h
    line_cocycle := fun i j k a => (monoEq (hc i j k) a).2
    line_diag := fun i a => (monoEq (hd i) a).2 }

lemma factor (C : CechCover) (n : ℕ) (g : SLCocycle C n) :
    FactorsThroughBNTSL C n g ↔
      ∃ E : EtaleCoverLineBundle C n, HasCompatibleOrientation C n E ∧
        ∃ g', SLCohomologous C n g g' ∧ IsPushforwardOf C n g' E := by
  constructor
  · rintro ⟨g', m, h, hm⟩
    exact ⟨dataOf g' m hm, fun i j => (m i j).det_cond, g', h, hm⟩
  · rintro ⟨E, h, g', e, he⟩
    exact ⟨g', fun i j => ⟨E.coverPerm i j, E.lineTrans i j, h i j⟩, e, he⟩

lemma signId (R : CRing) (p : Perm n) (h : ∀ a, p.toFun a = a) :
    permSign R p = R.one := by
  have e : pe p = 1 := Equiv.ext h
  rw [signCast, e]
  simp
  rfl

def incl (t : TSL n R) : NTSL n R :=
  ⟨Perm.id n, t.diag, by rw [signId R _ (fun _ => rfl), R.one_mul, t.det_cond]⟩

lemma torus (C : CechCover) (n : ℕ) (g : SLCocycle C n) :
    (FactorsThroughBTSL C n g ↔
      ∃ E : EtaleCoverLineBundle C n, (∀ i j a, (E.coverPerm i j).toFun a = a) ∧
        HasCompatibleOrientation C n E ∧
        ∃ g', SLCohomologous C n g g' ∧ IsPushforwardOf C n g' E) ∧
      (FactorsThroughBTSL C n g → FactorsThroughBNTSL C n g) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g', t, h, ht⟩
    exact ⟨dataOf g' (fun i j => incl (t i j)) ht, fun _ _ _ => rfl,
      fun i j => (incl (t i j)).det_cond, g', h, ht⟩
  · rintro ⟨E, e, ho, g', h, hm⟩
    have d (i j : C.Idx) := ho i j
    unfold discriminantCocycle at d
    simp only [signId _ _ (e _ _), CRing.one_mul] at d
    refine ⟨g', fun i j => ⟨E.lineTrans i j, d i j⟩, h, ?_⟩
    intro i j
    rw [hm i j]
    funext a b
    simp [monomialMat, diagMat, e]
  · rintro ⟨g', t, h, ht⟩
    exact ⟨g', fun i j => incl (t i j), h, ht⟩

lemma mxInj : Function.Injective (mx (R := R) (n := n)) := fun _ _ h => h

lemma mxOne : mx (matOne R n) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rfl

lemma assoc (A B D : Mat R n) :
    matMul R (matMul R A B) D = matMul R A (matMul R B D) := by
  apply mxInj
  simp only [mxMul, mul_assoc]

lemma leftOne (A : Mat R n) : matMul R (matOne R n) A = A := by
  apply mxInj
  rw [mxMul, mxOne, one_mul]

lemma rightOne (A : Mat R n) : matMul R A (matOne R n) = A := by
  apply mxInj
  rw [mxMul, mxOne, mul_one]

def ident (R : CRing) (n : ℕ) : SL n R :=
  ⟨⟨matOne R n, matOne R n, leftOne _, leftOne _⟩,
    by rw [detEq, mxOne, Matrix.det_one]; rfl⟩

abbrev ZMat := Mat intRing 2
abbrev ZSL := SL 2 intRing

def revSL (A : ZSL) : ZSL :=
  ⟨⟨A.toGL.inv, A.toGL.mat, A.toGL.inv_mul, A.toGL.mul_inv⟩, by
    have h := detMul A.toGL.mat A.toGL.inv
    rw [A.toGL.mul_inv, A.det_eq_one, intRing.one_mul] at h
    exact h.symm.trans (ident intRing 2).det_eq_one⟩

def edge (A : ZSL) (i j : Fin 3) : ZSL :=
  if i = 0 ∧ j = 1 then A else if i = 1 ∧ j = 0 then revSL A else ident intRing 2

lemma edgeRefl (A : ZSL) (i : Fin 3) : (edge A i i).toGL.mat = matOne intRing 2 := by
  fin_cases i <;> rfl

def loop (A : ZSL) : SLCocycle circleCechCover 2 where
  trans := edge A
  diag_id := edgeRefl A
  cocycle := by
    intro i j k
    change Fin 3 at i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact leftOne _
      | exact rightOne _
      | exact A.toGL.mul_inv
      | exact A.toGL.inv_mul

def turn : ZSL :=
  ⟨⟨!![(0 : ℤ), -1; 1, 0], !![(0 : ℤ), 1; -1, 0],
    by funext i j; fin_cases i <;> fin_cases j <;> rfl,
    by funext i j; fin_cases i <;> fin_cases j <;> rfl⟩, by rfl⟩

def shear : ZSL :=
  ⟨⟨!![(1 : ℤ), 1; 0, 1], !![(1 : ℤ), -1; 0, 1],
    by funext i j; fin_cases i <;> fin_cases j <;> rfl,
    by funext i j; fin_cases i <;> fin_cases j <;> rfl⟩, by rfl⟩

def square (A : ZMat) := matMul intRing A A

lemma unitSq (a : UnitElem intRing) : intRing.mul a.val a.val = intRing.one := by
  let u : ℤˣ := ⟨a.val, a.inv, a.mul_inv, a.inv_mul⟩
  exact congrArg Units.val (Int.units_mul_self u)

lemma diagSq (t : Fin 2 → UnitElem intRing) :
    square (monomialMat intRing (Perm.id 2) t) = matOne intRing 2 := by
  rw [square, mulMono]
  funext i j
  simp only [monomialMat, Perm.comp, Perm.id, NTSL.mulDiag, UnitElem.mul, unitSq, matOne]

lemma monoSq (p : Perm 2) (t : Fin 2 → UnitElem intRing) :
    square (square (monomialMat intRing p t)) = matOne intRing 2 := by
  have hp : pe p * pe p = 1 := by
    simpa [Fintype.card_perm, Nat.factorial_two, pow_two] using pow_card_eq_one (x := pe p)
  have he (i : Fin 2) : p.toFun (p.toFun i) = i := DFunLike.congr_fun hp i
  have hm : square (monomialMat intRing p t) =
      monomialMat intRing (Perm.id 2) (NTSL.mulDiag t p t) := by
    rw [square, mulMono]
    funext i j
    simp [monomialMat, Perm.comp, Perm.id, he]
    rfl
  rw [hm, diagSq]

def intertwines (A B : ZMat) : Prop :=
  ∃ H : ZSL, matMul intRing H.toGL.mat A = matMul intRing B H.toGL.mat

lemma sqInter {A B : ZMat} (h : intertwines A B) : intertwines (square A) (square B) := by
  obtain ⟨H, e⟩ := h
  exact ⟨H, by rw [square, square, ← assoc, e, assoc, e, assoc]⟩

lemma interOne {A : ZMat} (h : intertwines A (matOne intRing 2)) : A = matOne intRing 2 := by
  obtain ⟨H, e⟩ := h
  rw [leftOne] at e
  have he := congrArg (matMul intRing H.toGL.inv) e
  rwa [← assoc, H.toGL.inv_mul, leftOne] at he

local instance (k : ℕ) : OfNat circleCechCover.Idx k :=
  ⟨(OfNat.ofNat k : Fin 3)⟩

lemma around {A : ZSL} {g : SLCocycle circleCechCover 2}
    (h : SLCohomologous circleCechCover 2 (loop A) g) :
    intertwines A.toGL.mat
      (matMul intRing (g.trans 0 1).toGL.mat
        (matMul intRing (g.trans 1 2).toGL.mat (g.trans 2 0).toGL.mat)) := by
  obtain ⟨H, e⟩ := h
  have e01 : matMul intRing (H 0).toGL.mat A.toGL.mat =
      matMul intRing (g.trans 0 1).toGL.mat (H 1).toGL.mat := e 0 1
  have e12 : matMul intRing (H 1).toGL.mat (matOne intRing 2) =
      matMul intRing (g.trans 1 2).toGL.mat (H 2).toGL.mat := e 1 2
  have e20 : matMul intRing (H 2).toGL.mat (matOne intRing 2) =
      matMul intRing (g.trans 2 0).toGL.mat (H 0).toGL.mat := e 2 0
  erw [rightOne] at e12 e20
  refine ⟨H 0, ?_⟩
  erw [e01, e12, e20, assoc, assoc]

lemma noDiag : ¬ FactorsThroughBTSL circleCechCover 2 (loop turn) := by
  rintro ⟨g, t, h, ht⟩
  have hm (i j : Fin 3) : (g.trans i j).toGL.mat =
      monomialMat intRing (Perm.id 2) (t i j).diag := ht i j
  have e := around h
  erw [hm, hm, hm, mulMono, mulMono] at e
  have es := sqInter e
  erw [show (Perm.id 2).comp ((Perm.id 2).comp (Perm.id 2)) = Perm.id 2 from rfl, diagSq] at es
  have he : (-1 : ℤ) = 1 := congrFun (congrFun (interOne es) 0) 0
  contradiction

lemma shearFour : square (square shear.toGL.mat) ≠ matOne intRing 2 := by
  have two : square shear.toGL.mat = !![(1 : ℤ), 2; 0, 1] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [two]
  intro h
  have he : (4 : ℤ) = 0 := congrFun (congrFun h 0) 1
  contradiction

lemma period {A : ZMat} (x y z : NTSL 2 intRing)
    (e : intertwines A (matMul intRing (monomialMat intRing x.perm x.diag)
      (matMul intRing (monomialMat intRing y.perm y.diag)
        (monomialMat intRing z.perm z.diag)))) :
    square (square A) = matOne intRing 2 := by
  rw [mulMono, mulMono] at e
  have es := sqInter (sqInter e)
  rw [monoSq] at es
  exact interOne es

lemma noMono : ¬ FactorsThroughBNTSL circleCechCover 2 (loop shear) := by
  rintro ⟨g, m, h, hm⟩
  have e := around h
  rw [hm, hm, hm] at e
  exact shearFour (period (m 0 1) (m 1 2) (m 2 0) e)

def pos : UnitElem intRing := ⟨(1 : ℤ), (1 : ℤ), rfl, rfl⟩
def neg : UnitElem intRing := ⟨(-1 : ℤ), (-1 : ℤ), rfl, rfl⟩

def turnLift (i j : Fin 3) : NTSL 2 intRing :=
  if i = 0 ∧ j = 1 then
    ⟨back (Equiv.swap 0 1), ![pos, neg], by rfl⟩
  else if i = 1 ∧ j = 0 then
    ⟨back (Equiv.swap 0 1), ![neg, pos], by rfl⟩
  else ⟨Perm.id 2, fun _ => pos, by rfl⟩

lemma yesMono : FactorsThroughBNTSL circleCechCover 2 (loop turn) := by
  refine ⟨loop turn, turnLift, ⟨fun _ => ident intRing 2, ?_⟩, ?_⟩
  · intro i j
    exact (leftOne (edge turn i j).toGL.mat).trans (rightOne _).symm
  · intro i j
    change Fin 3 at i j
    change (edge turn i j).toGL.mat =
      monomialMat intRing (turnLift i j).perm (turnLift i j).diag
    unfold edge turnLift
    split_ifs <;> funext a b <;> fin_cases a <;> fin_cases b <;> rfl

lemma closed (n : ℕ) (R : CRing) (x y : NTSL n R) :
    InNTSL n R (matMul R (monomialMat R x.perm x.diag) (monomialMat R y.perm y.diag)) ∧
    matMul R (monomialMat R x.perm x.diag) (monomialMat R y.perm y.diag) =
      monomialMat R (Perm.comp x.perm y.perm) (NTSL.mulDiag x.diag y.perm y.diag) := by
  rw [mulMono]
  refine ⟨⟨⟨Perm.comp x.perm y.perm, NTSL.mulDiag x.diag y.perm y.diag, ?_⟩, rfl⟩, rfl⟩
  rw [← detMono, ← mulMono, detMul, detMono, detMono, x.det_cond, y.det_cond, R.one_mul]

end TorusProof

open TorusProof

theorem OMA.solution : type_of% @OMA.S_mo_443803.main := by
  exact ⟨fun _ _ => detMul, fun _ _ => detMono, closed, fun _ => liftPerm, factor, torus,
    fun _ _ E i j => detMono (E.coverPerm i j) (E.lineTrans i j),
    ⟨loop turn, yesMono, noDiag⟩, ⟨loop shear, noMono⟩⟩
