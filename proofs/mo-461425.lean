import OMAStatements.S_mo_461425
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_mo_461425
namespace Weil
universe u

lemma params (d : SplitPrimeData) :
    d.curveParam ≠ QSqrtNeg3.zero ∧ d.conjCurveParam = d.curveParam.conj := by
  constructor
  · intro h
    have r := congrArg QSqrtNeg3.re h
    have i := congrArg QSqrtNeg3.im h
    simp only [SplitPrimeData.curveParam, QSqrtNeg3.div4, QSqrtNeg3.mul,
      QSqrtNeg3.zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at r i
    have z : d.ω.toK.im = 0 := by
      have m : d.ω.toK.re * d.ω.toK.im = 0 := by linarith
      rcases mul_eq_zero.mp m with a | b
      · rw [a] at r
        simpa using r
      · exact b
    rw [z] at r
    have y : d.ω.toK.re = 0 := by simpa using r
    simp [EisensteinInt.toK] at z
    simp [EisensteinInt.toK, z] at y
    have n := d.hω_norm
    simp [EisensteinInt.norm, y, z] at n
    have := d.hp_prime.1
    omega
  · unfold SplitPrimeData.conjCurveParam SplitPrimeData.curveParam
    simp only [EisensteinInt.toK, EisensteinInt.conj, QSqrtNeg3.conj,
      QSqrtNeg3.div4, QSqrtNeg3.mul, Int.cast_add, Int.cast_neg]
    congr 1 <;> ring

variable {T : AVTheory.{u}} {X Y Z W : T.Obj}

lemma ext {f g : T.Hom W (T.prod X Y)}
    (a : T.comp T.fst f = T.comp T.fst g)
    (b : T.comp T.snd f = T.comp T.snd g) : f = g := by
  exact (T.pair_eta f).symm.trans (by rw [a, b, T.pair_eta])

def chain (i : Iso T X Y) (j : Iso T Y Z) : Iso T X Z :=
  ⟨T.comp j.hom i.hom, T.comp i.inv j.inv, by
    rw [T.comp_assoc, ← T.comp_assoc i.hom, i.hom_inv, T.id_comp, j.hom_inv], by
    rw [T.comp_assoc, ← T.comp_assoc j.inv, j.inv_hom, T.id_comp, i.inv_hom]⟩

def flipI (i : Iso T X Y) : Iso T Y X :=
  ⟨i.inv, i.hom, i.inv_hom, i.hom_inv⟩

def prodI {V : T.Obj} (i : Iso T X Y) (j : Iso T Z V) :
    Iso T (T.prod X Z) (T.prod Y V) :=
  ⟨T.pair (T.comp i.hom T.fst) (T.comp j.hom T.snd),
   T.pair (T.comp i.inv T.fst) (T.comp j.inv T.snd), by
    apply ext <;> simp only [← T.comp_assoc, T.fst_pair, T.snd_pair, T.comp_id] <;>
      rw [T.comp_assoc] <;> simp only [T.fst_pair, T.snd_pair, ← T.comp_assoc,
        i.hom_inv, j.hom_inv, T.id_comp], by
    apply ext <;> simp only [← T.comp_assoc, T.fst_pair, T.snd_pair, T.comp_id] <;>
      rw [T.comp_assoc] <;> simp only [T.fst_pair, T.snd_pair, ← T.comp_assoc,
        i.inv_hom, j.inv_hom, T.id_comp]⟩

variable (T) (X)
abbrev P := T.prod X (T.conjObj X)
abbrev p : T.Hom (P T X) X := T.fst
abbrev q : T.Hom (P T X) (T.conjObj X) := T.snd

def swap : T.Hom (T.conjObj (P T X)) (P T X) :=
  T.pair (T.comp (T.conjInvHom X) (T.conjMap (q T X))) (T.conjMap (p T X))

lemma sq : T.comp (swap T X) (T.conjMap (swap T X)) = T.conjInvHom (P T X) := by
  apply ext
  · rw [← T.comp_assoc, show T.comp T.fst (swap T X) = _ from T.fst_pair _ _,
        T.comp_assoc, ← T.conj_comp, T.conjInv_nat]
    unfold q swap p
    rw [T.snd_pair]
  · rw [← T.comp_assoc, show T.comp T.snd (swap T X) = _ from T.snd_pair _ _,
        ← T.conj_comp, T.conjInv_nat]
    unfold p swap q
    rw [T.fst_pair, T.conj_comp, T.conjInv_coh]

abbrev R : QAbelianVar T where
  base := P T X
  descent := ⟨swap T X, T.comp (T.conjMap (swap T X)) (T.conjInvInv _), by
    rw [← T.comp_assoc, sq, T.conjInv_hom_inv], by
      rw [T.comp_assoc, show T.comp (T.conjInvInv (P T X)) (swap T X) =
        T.comp (T.conjMap (T.conjMap (swap T X))) (T.conjInvInv _) by
          calc
            _ = T.comp (T.conjInvInv _) (T.comp (T.comp (swap T X) (T.conjInvHom _))
              (T.conjInvInv _)) := by rw [T.comp_assoc (swap T X), T.conjInv_hom_inv, T.comp_id]
            _ = _ := by rw [T.conjInv_nat, ← T.comp_assoc, ← T.comp_assoc,
                            T.conjInv_inv_hom, T.id_comp],
        ← T.comp_assoc, ← T.conj_comp, sq, T.conjInv_coh, T.conjInv_hom_inv]⟩
  cocycle := sq T X

variable {T X} {A B C : QAbelianVar T}

def twist (B : QAbelianVar T) (f : T.Hom B.base X) :=
  T.comp (T.conjMap f) B.descent.inv

lemma untwist (f : T.Hom B.base X) :
    T.comp (T.conjInvHom X) (twist B (twist B f)) = f := by
  unfold twist
  rw [T.conj_comp, ← T.comp_assoc, ← T.comp_assoc, ← T.conjInv_nat,
      ← B.cocycle, T.comp_assoc, T.comp_assoc, T.comp_assoc,
      ← T.comp_assoc (T.conjMap B.descent.hom), ← T.conj_comp,
      B.descent.hom_inv, T.conj_id, T.id_comp, B.descent.hom_inv, T.comp_id]

def liftK (B : QAbelianVar T) (f : T.Hom B.base X) :
    QAbelianVarHom T B (R T X) where
  hom := T.pair f (twist B f)
  comm := by
    change T.comp (T.pair f (twist B f)) B.descent.hom =
      T.comp (swap T X) (T.conjMap (T.pair f (twist B f)))
    apply ext
    · unfold swap q
      rw [← T.comp_assoc, T.fst_pair, ← T.comp_assoc, T.fst_pair, T.comp_assoc,
          ← T.conj_comp, T.snd_pair]
      have h := congrArg (fun k => T.comp k B.descent.hom) (untwist (B := B) f)
      simpa only [twist, T.comp_assoc, B.descent.inv_hom, T.comp_id] using h.symm
    · unfold swap p
      rw [← T.comp_assoc, T.snd_pair, ← T.comp_assoc, T.snd_pair, ← T.conj_comp,
          T.fst_pair, twist, T.comp_assoc, B.descent.inv_hom, T.comp_id]

def wr (T : AVTheory) (X : T.Obj) : IsWeilRestriction T X (R T X) where
  toK g := T.comp (p T X) g.hom
  fromK {B} f := liftK B f
  toK_fromK _ := T.fst_pair _ _
  fromK_toK {B} g := by
    have h := congrArg (fun k => T.comp (q T X) (T.comp k B.descent.inv)) g.comm
    change T.comp (q T X) (T.comp (T.comp g.hom B.descent.hom) B.descent.inv) =
      T.comp (q T X) (T.comp (T.comp (swap T X) (T.conjMap g.hom)) B.descent.inv) at h
    unfold q swap at h
    rw [T.comp_assoc g.hom, B.descent.hom_inv, T.comp_id, ← T.comp_assoc,
        ← T.comp_assoc, T.snd_pair, ← T.conj_comp] at h
    change T.pair (T.comp (p T X) g.hom) (T.comp (T.conjMap (T.comp (p T X) g.hom))
      B.descent.inv) = g.hom
    rw [← h]
    exact T.pair_eta _
  toK_nat _ _ := (T.comp_assoc _ _ _).symm

def mulQ (g : QAbelianVarHom T B C) (f : QAbelianVarHom T A B) :
    QAbelianVarHom T A C :=
  ⟨T.comp g.hom f.hom, by
    rw [T.comp_assoc, f.comm, ← T.comp_assoc, g.comm, T.comp_assoc, T.conj_comp]⟩

def oneQ (A : QAbelianVar T) : QAbelianVarHom T A A :=
  ⟨T.id _, by rw [T.id_comp, T.conj_id, T.comp_id]⟩

lemma uniq (w : IsWeilRestriction T X A) (v : IsWeilRestriction T X B) :
    T.comp (w.fromK (v.toK (oneQ B))).hom (v.fromK (w.toK (oneQ A))).hom = T.id A.base := by
  let f := w.fromK (v.toK (oneQ B))
  let g := v.fromK (w.toK (oneQ A))
  have h : w.toK (mulQ f g) = w.toK (oneQ A) := by
    refine (w.toK_nat f g).trans ?_
    unfold f
    rw [w.toK_fromK, ← v.toK_nat]
    have e : mulQ (oneQ B) g = g := by
      cases g
      simp [mulQ, oneQ, T.id_comp]
    change v.toK (mulQ (oneQ B) g) = _
    rw [e]
    exact v.toK_fromK _
  have a := w.fromK_toK (mulQ f g)
  rw [h, w.fromK_toK] at a
  exact a.symm

def uniqueI (w : IsWeilRestriction T X A) (v : IsWeilRestriction T X B) :
    QAbelianVarIso T A B :=
  ⟨v.fromK (w.toK (oneQ A)), w.fromK (v.toK (oneQ B)), uniq v w, uniq w v⟩

lemma twist_back (g : T.Hom B.base (T.conjObj X)) :
    twist B (T.comp (T.conjInvHom X) (twist B g)) = g := by
  unfold twist
  rw [T.conj_comp, T.conjInv_coh, T.comp_assoc]
  exact untwist (B := B) g

def other (w : IsWeilRestriction T X A) (i : Iso T (T.conjObj X) Y) :
    IsWeilRestriction T Y A where
  toK {B} g := T.comp i.hom (twist B (w.toK g))
  fromK {B} f := w.fromK (B := B) (T.comp (T.conjInvHom X) (twist B (T.comp i.inv f)))
  toK_fromK {B} f := by
    rw [w.toK_fromK, twist_back, ← T.comp_assoc, i.hom_inv, T.id_comp]
  fromK_toK {B} g := by
    rw [← T.comp_assoc, i.inv_hom, T.id_comp, untwist, w.fromK_toK]
  toK_nat {B C} g h := by
    have e : T.comp (T.conjMap h.hom) B.descent.inv = T.comp C.descent.inv h.hom := by
      calc
        _ = T.comp C.descent.inv (T.comp C.descent.hom
            (T.comp (T.conjMap h.hom) B.descent.inv)) := by
              rw [← T.comp_assoc, C.descent.inv_hom, T.id_comp]
        _ = _ := by rw [← T.comp_assoc C.descent.hom, ← h.comm, T.comp_assoc h.hom,
                         B.descent.hom_inv, T.comp_id]
    rw [w.toK_nat]
    unfold twist
    rw [T.conj_comp, T.comp_assoc (T.conjMap _), e, T.comp_assoc, T.comp_assoc]

def dualI (i : Iso T X Y) : Iso T (T.dualObj Y) (T.dualObj X) :=
  ⟨T.dualMap i.hom, T.dualMap i.inv, by rw [← T.dual_comp, i.inv_hom, T.dual_id],
    by rw [← T.dual_comp, i.hom_inv, T.dual_id]⟩

def dc (T : AVTheory) (X : T.Obj) :
    Iso T (T.conjObj (T.dualObj X)) (T.dualObj (T.conjObj X)) :=
  ⟨_, _, T.dualConj_hom_inv X, T.dualConj_inv_hom X⟩

lemma cancel (i : Iso T X Y) {f g : T.Hom W X}
    (h : T.comp i.hom f = T.comp i.hom g) : f = g := by
  have a := congrArg (T.comp i.inv) h
  rwa [← T.comp_assoc, ← T.comp_assoc, i.inv_hom, T.id_comp, T.id_comp] at a

abbrev D (A : QAbelianVar T) : QAbelianVar T where
  base := T.dualObj A.base
  descent := chain (dc T A.base) (dualI (flipI A.descent))
  cocycle := by
    have e : T.comp (T.conjMap A.descent.inv) A.descent.inv = T.conjInvInv _ := by
      apply cancel (⟨_, _, T.conjInv_hom_inv A.base, T.conjInv_inv_hom A.base⟩ :
        Iso T _ _)
      change T.comp (T.conjInvHom _) _ = T.comp (T.conjInvHom _) _
      rw [T.conjInv_hom_inv, ← A.cocycle, T.comp_assoc,
          ← T.comp_assoc (T.conjMap _), ← T.conj_comp, A.descent.hom_inv,
          T.conj_id, T.id_comp, A.descent.hom_inv]
    simp only [chain, dc, dualI, flipI, T.conj_comp, T.comp_assoc]
    rw [← T.comp_assoc (T.dualConjHom _), T.dualConj_nat,
        T.comp_assoc (T.dualMap (T.conjMap _)), ← T.comp_assoc, ← T.dual_comp,
        e, T.dualConj_inv_coh]

def baseI (i : QAbelianVarIso T A B) : Iso T A.base B.base :=
  ⟨_, _, i.hom_inv, i.inv_hom⟩

def asQ (i : Iso T A.base B.base)
    (h : T.comp i.hom A.descent.hom = T.comp B.descent.hom (T.conjMap i.hom)) :
    QAbelianVarIso T A B :=
  ⟨⟨_, h⟩, ⟨i.inv, by
    apply cancel i
    rw [← T.comp_assoc, i.hom_inv, T.id_comp, ← T.comp_assoc, h, T.comp_assoc,
        ← T.conj_comp, i.hom_inv, T.conj_id, T.comp_id]⟩, i.hom_inv, i.inv_hom⟩

def rev (i : QAbelianVarIso T A B) : QAbelianVarIso T B A :=
  ⟨i.inv, i.hom, i.inv_hom, i.hom_inv⟩

def joinQ (i : QAbelianVarIso T A B) (j : QAbelianVarIso T B C) :
    QAbelianVarIso T A C :=
  ⟨mulQ j.hom i.hom, mulQ i.inv j.inv, (chain (baseI i) (baseI j)).hom_inv,
    (chain (baseI i) (baseI j)).inv_hom⟩

def dualQ (i : QAbelianVarIso T A B) : QAbelianVarIso T (D B) (D A) := by
  apply asQ (dualI (baseI i))
  have h : T.comp B.descent.inv i.hom.hom =
      T.comp (T.conjMap i.hom.hom) A.descent.inv := by
    apply cancel B.descent
    rw [← T.comp_assoc, B.descent.hom_inv, T.id_comp, ← T.comp_assoc,
        ← i.hom.comm, T.comp_assoc, A.descent.hom_inv, T.comp_id]
  simp only [dualI, baseI, D, chain, dc, flipI, T.comp_assoc]
  rw [T.dualConj_nat, ← T.comp_assoc, ← T.comp_assoc (T.dualMap A.descent.inv),
      ← T.dual_comp, ← T.dual_comp, h]

def givenDual (v : IsDualQAbelianVar T A B) : QAbelianVarIso T B (D A) :=
  asQ v.baseIso (v.descent_compat.trans (T.comp_assoc _ _ _).symm)

variable (T X)
abbrev left : T.Hom X (P T X) := T.pair (T.id _) (T.zero _ _)
abbrev right : T.Hom (T.conjObj X) (P T X) := T.pair (T.zero _ _) (T.id _)

lemma swapped : T.comp (R T X).descent.inv (right T X) = T.conjMap (left T X) := by
  apply cancel (R T X).descent
  rw [← T.comp_assoc, (R T X).descent.hom_inv, T.id_comp]
  change right T X = T.comp (swap T X) (T.conjMap (left T X))
  unfold right swap left p q
  apply ext
  · rw [T.fst_pair, ← T.comp_assoc, T.fst_pair, T.comp_assoc,
        ← T.conj_comp, T.snd_pair, T.conj_zero, T.comp_zero]
  · rw [T.snd_pair, ← T.comp_assoc, T.snd_pair, ← T.conj_comp, T.fst_pair, T.conj_id]

variable {T X}
def conjI (i : Iso T X Y) : Iso T (T.conjObj X) (T.conjObj Y) :=
  ⟨T.conjMap i.hom, T.conjMap i.inv, by rw [← T.conj_comp, i.hom_inv, T.conj_id],
    by rw [← T.conj_comp, i.inv_hom, T.conj_id]⟩

def pol (i : Iso T (T.dualObj X) X) :
    Iso T (D (R T X)).base (R T X).base :=
  chain (⟨_, _, T.dualProd_hom_inv X (T.conjObj X), T.dualProd_inv_hom _ _⟩ :
    Iso T (T.dualObj (P T X)) (T.prod (T.dualObj X) (T.dualObj (T.conjObj X))))
    (prodI i (chain (flipI (dc T X)) (conjI i)))

lemma second (i : Iso T (T.dualObj X) X) :
    T.comp (T.comp (T.conjMap i.hom) (T.dualConjInv X)) (T.dualMap (right T X)) =
      twist (D (R T X)) (T.comp i.hom (T.dualMap (left T X))) := by
  let A := R T X
  have h : T.comp (T.dualMap (right T X)) (D A).descent.hom =
      T.comp (T.dualConjHom X) (T.conjMap (T.dualMap (left T X))) := by
    change T.comp _ (T.comp (T.dualMap (R T X).descent.inv) (T.dualConjHom _)) = _
    rw [← T.comp_assoc, ← T.dual_comp, swapped, T.dualConj_nat]
  have e := congrArg (fun k => T.comp k (D A).descent.inv) h
  dsimp only at e
  rw [T.comp_assoc, (D A).descent.hom_inv, T.comp_id] at e
  unfold twist
  rw [e, T.conj_comp, ← T.comp_assoc, ← T.comp_assoc, T.comp_assoc (T.conjMap i.hom),
      T.dualConj_inv_hom, T.comp_id]

def self (i : Iso T (T.dualObj X) X) : QAbelianVarIso T (D (R T X)) (R T X) := by
  apply asQ (pol i)
  have e : (pol i).hom =
      (liftK (D (R T X)) (T.comp i.hom (T.dualMap (left T X)))).hom := by
    simp only [pol, chain, prodI, flipI, dc, conjI, liftK]
    apply ext
    · rw [← T.comp_assoc, T.fst_pair, T.comp_assoc, T.dualProd_fst, T.fst_pair]
    · rw [← T.comp_assoc, T.snd_pair, T.comp_assoc, T.dualProd_snd, T.snd_pair]
      exact second i
  rw [e]
  exact (liftK _ _).comm

def conjugate (T : AVTheory) (c b : QSqrtNeg3) (h : c ≠ QSqrtNeg3.zero)
    (k : b ≠ QSqrtNeg3.zero) (e : b = c.conj) :
    Iso T (T.conjObj (T.ellipticCurve c h)) (T.ellipticCurve b k) := by
  subst b
  exact ⟨_, _, T.conjElliptic_hom_inv c h k, T.conjElliptic_inv_hom c h k⟩

end Weil

open Weil

theorem OMA.solution : type_of% @OMA.S_mo_461425.main := by
  intro T d
  obtain ⟨hc, e⟩ := params d
  have hb : d.conjCurveParam ≠ QSqrtNeg3.zero := by
    rw [e]
    intro h
    apply hc
    have a := congrArg QSqrtNeg3.conj h
    cases he : d.curveParam
    rw [he] at a
    simpa [QSqrtNeg3.conj, QSqrtNeg3.zero] using a
  let X := T.ellipticCurve d.curveParam hc
  let i : Iso T (T.dualObj X) X :=
    ⟨_, _, T.ellipticSelfDual_inv_hom _ hc, T.ellipticSelfDual_hom_inv _ hc⟩
  let j := conjugate T _ _ hc hb e
  let s := self i
  refine ⟨hc, hb, ⟨R T X, ⟨wr T X⟩, R T X, ⟨⟨baseI (rev s), ?_⟩⟩⟩, ?_⟩
  · exact (rev s).hom.comm.trans (T.comp_assoc _ _ _)
  · intro A w B v
    let a := uniqueI w (wr T X)
    let idX : Iso T X X := ⟨T.id X, T.id X, T.id_comp _, T.id_comp _⟩
    exact ⟨⟨joinQ a (joinQ (rev s) (joinQ (dualQ a) (rev (givenDual v))))⟩,
      ⟨chain (baseI a) (prodI idX j)⟩, ⟨other w j⟩⟩
