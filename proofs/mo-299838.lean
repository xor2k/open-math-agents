import OMAStatements.S_mo_299838
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace OMA.S_mo_299838.Helpers

variable (R : CommRing)

local instance ringInst : _root_.CommRing R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  _root_.CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
    R.mul_assoc R.one_mul (mul_comm := R.mul_comm) (left_distrib := R.left_distrib)

lemma convolution (f g : FPS R) (n k : ℕ) :
    cauchySum R f g n k = ∑ i ∈ Finset.range (k+1), f i * g (n-i) := by
  induction k with
  | zero => rw [Finset.sum_range_one, Nat.sub_zero]; rfl
  | succ k ih => rw [Finset.sum_range_succ, cauchySum, ih]; rfl

noncomputable def series (f : FPS R) : PowerSeries R.carrier := PowerSeries.mk (fun n => f n)

lemma readCoeff (f : FPS R) (n : ℕ) : PowerSeries.coeff n (series R f) = f n :=
  PowerSeries.coeff_mk _ _

lemma product (f g : FPS R) :
    series R (fpsMul R f g) = series R f * series R g := by
  apply PowerSeries.ext
  intro n
  rw [readCoeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [readCoeff, fpsMul, convolution]

lemma unitSeries : series R (fpsOne R) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [readCoeff, PowerSeries.coeff_one]
  cases n <;> simp only [fpsOne, Nat.succ_ne_zero, ↓reduceIte] <;> rfl

lemma reflectEq {f g : FPS R} (h : series R f = series R g) : f = g := by
  funext n
  simpa only [readCoeff] using congrArg (PowerSeries.coeff n) h

lemma inverse (a : R.carrier) :
    fpsMul R (fpsLinear R a) (tateL1 R true a) = fpsOne R := by
  have trim (n k : ℕ) : cauchySum R (fpsLinear R a) (fpsGeom R a) n (k+1) =
      cauchySum R (fpsLinear R a) (fpsGeom R a) n 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [cauchySum, ih, fpsLinear]
      have hz (x : R.carrier) : R.mul R.zero x = R.zero := zero_mul x
      rw [hz, R.add_zero]
  funext n
  change cauchySum R (fpsLinear R a) (fpsGeom R a) n n = _
  cases n with
  | zero => exact R.one_mul _
  | succ n =>
    rw [trim, cauchySum, cauchySum, fpsLinear, fpsLinear, R.one_mul,
      Nat.add_sub_cancel, fpsOne]
    unfold fpsGeom
    rw [ringPow, R.mul_comm _ a, ← R.right_distrib, R.add_comm, R.add_left_neg]
    exact zero_mul _

lemma appendSeries (l m : List (Bool × R.carrier)) :
    splitTorusL R (l ++ m) = fpsMul R (splitTorusL R l) (splitTorusL R m) := by
  induction l with
  | nil =>
    apply reflectEq
    rw [List.nil_append, splitTorusL, product, unitSeries, one_mul]
  | cons p l ih =>
    obtain ⟨b,a⟩ := p
    rw [List.cons_append, splitTorusL, ih, splitTorusL]
    apply reflectEq
    simp only [product, mul_assoc]

lemma euler (l : List R.carrier) :
    fpsMul R (eulerPoly R l) (splitTorusL R (l.map (fun a => (true, a)))) = fpsOne R := by
  induction l with
  | nil =>
    apply reflectEq
    rw [List.map_nil, eulerPoly, splitTorusL, product, unitSeries, one_mul]
  | cons a l ih =>
    apply reflectEq
    rw [List.map_cons, eulerPoly, splitTorusL, product, product, product,
      mul_mul_mul_comm, ← product, inverse, ← product, ih, unitSeries, one_mul]

variable {W : Grp} {A : TorusDualAction W}

def coc (p : LParam A) : Cocycle1 A where
  toFun w := (p.hom.toFun w).1
  cocycle_law x y := by
    rw [p.hom.map_mul]
    change A.T_hat.mul _ (A.act (p.hom.toFun x).2 _) = _
    rw [p.proj_eq_id]

def param (c : Cocycle1 A) : LParam A where
  hom := {
    toFun := fun w => (c.toFun w, w)
    map_one := by
      refine Prod.ext ?_ rfl
      have h := c.cocycle_law W.one W.one
      rw [W.one_mul, A.act_one_grp] at h
      have e := congrArg (A.T_hat.mul (A.T_hat.inv (c.toFun W.one))) h
      rw [A.T_hat.inv_mul, ← A.T_hat.mul_assoc, A.T_hat.inv_mul, A.T_hat.one_mul] at e
      exact e.symm
    map_mul := fun x y => Prod.ext (c.cocycle_law x y) rfl }
  proj_eq_id _ := rfl

lemma recover (p : LParam A) : param (coc p) = p := by
  have h : (param (coc p)).hom.toFun = p.hom.toFun :=
    funext fun w => Prod.ext rfl (p.proj_eq_id w).symm
  have hh : (param (coc p)).hom = p.hom := by
    exact GrpHom.mk.injEq _ _ _ _ _ _ |>.mpr h
  exact LParam.mk.injEq _ _ _ _ |>.mpr hh

lemma cocBij (G : Grp) (B : TorusDualAction G) :
    ∃ e : LParam B → Cocycle1 B, IsBijective e := by
  refine ⟨coc, ?_, fun c => ⟨param c, rfl⟩⟩
  intro p q h
  exact (recover p).symm.trans ((congrArg param h).trans (recover q))

variable (G : Grp) (T : CommGrp)

def character (p : LParam (splitTorusAction G T)) : GrpHom G T.toGrp where
  toFun := (coc p).toFun
  map_one := congrArg Prod.fst p.hom.map_one
  map_mul := (coc p).cocycle_law

lemma invariant (p q : LParam (splitTorusAction G T))
    (h : LParamConj (splitTorusAction G T) p q) :
    character G T p = character G T q := by
  obtain ⟨t, ht⟩ := h
  unfold character
  congr 1
  funext w
  change (p.hom.toFun w).1 = (q.hom.toFun w).1
  rw [ht]
  change (p.hom.toFun w).1 = T.mul (T.mul t (p.hom.toFun w).1) (T.inv t)
  erw [T.mul_comm t, T.mul_assoc, T.mul_inv, T.mul_one]

lemma splitBij :
    ∃ e : LParamClass (splitTorusAction G T) → GrpHom G T.toGrp, IsBijective e := by
  refine ⟨Quot.lift (character G T) (invariant G T), ?_, ?_⟩
  · intro x y
    induction x using Quot.inductionOn with
    | _ p =>
      induction y using Quot.inductionOn with
      | _ q =>
        intro h
        change character G T p = character G T q at h
        have hc : coc p = coc q := by
          have hf := congrArg GrpHom.toFun h
          unfold coc
          congr 1
        exact congrArg (Quot.mk _) ((recover p).symm.trans
          ((congrArg param hc).trans (recover q)))
  · intro f
    exact ⟨Quot.mk _ (param (A := splitTorusAction G T) ⟨f.toFun, f.map_mul⟩), rfl⟩

lemma iso (r : Rep (lGroup A) R) (p q : LParam A) (h : LParamConj A p q) :
    RepIso (pullbackRep r p) (pullbackRep r q) := by
  obtain ⟨t, ht⟩ := h
  let u : (lGroup A).carrier := (t, W.one)
  refine ⟨r.mat u, r.mat ((lGroup A).inv u), ?_, ?_, ?_⟩
  · erw [← r.mat_mul, (lGroup A).mul_inv, r.mat_one]
    rfl
  · erw [← r.mat_mul, (lGroup A).inv_mul, r.mat_one]
    rfl
  · intro w
    change rectMatMul R (r.mat u) (r.mat (p.hom.toFun w)) =
      rectMatMul R (r.mat (q.hom.toFun w)) (r.mat u)
    erw [← r.mat_mul, ← r.mat_mul, ht, (lGroup A).mul_assoc _ ((lGroup A).inv _) u,
      (lGroup A).inv_mul, (lGroup A).mul_one]

end OMA.S_mo_299838.Helpers

open OMA.S_mo_299838 OMA.S_mo_299838.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_299838.main := by
  refine ⟨cocBij, splitBij, fun _ _ R => iso R, ?_, ?_⟩
  · intro W R A F
    refine ⟨Quot.lift (fun p r => F.L_factor (pullbackRep r p))
      (fun p q h => funext fun r => F.L_iso_inv _ _ (iso R r p q h)),
      Quot.lift (fun p r => F.eps_factor (pullbackRep r p))
      (fun p q h => funext fun r => F.eps_iso_inv _ _ (iso R r p q h)),
      fun _ _ => ⟨rfl, rfl⟩, ?_⟩
    intro c
    induction c using Quot.inductionOn with
    | _ p =>
      intro r s
      exact ⟨F.L_direct_sum (pullbackRep r p) (pullbackRep s p),
        F.eps_direct_sum (pullbackRep r p) (pullbackRep s p)⟩
  · intro R
    exact ⟨fun a => ⟨inverse R a, rfl⟩, appendSeries R, euler R⟩
