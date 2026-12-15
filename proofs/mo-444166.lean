import OMAStatements.S_mo_444166
import Mathlib.Logic.Function.Basic

open OMA.S_mo_444166

namespace KunnethAux

variable {R : CRingData} {M N P : ModData R}

lemma cancelRight (A : ModData R) {x y z : A.Carrier}
    (h : A.add x z = A.add y z) : x = y := by
  have e := congrArg (fun t => A.add t (A.neg z)) h
  simpa only [A.add_assoc, A.add_neg, A.add_zero] using e

lemma interchange (A : ModData R) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  have h := A.add_smul R.one R.one (A.add b c)
  rw [A.smul_add, A.add_smul, A.add_smul, A.one_smul, A.one_smul, A.one_smul] at h
  have e : A.add b c = A.add c b := by
    have l : A.add (A.neg b) b = A.zero := by
      apply cancelRight A (z := A.neg b)
      rw [A.add_assoc, A.add_neg, A.add_zero, A.zero_add]
    have q := congrArg (fun t => A.add (A.neg b) t) h
    simp only [← A.add_assoc, l, A.zero_add] at q
    exact cancelRight A q
  rw [A.add_assoc, A.add_assoc a c, ← A.add_assoc b, e, A.add_assoc]

def comp (g : ModHom N P) (f : ModHom M N) : ModHom M P where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := by intros; rw [f.map_add, g.map_add]
  map_smul := by intros; rw [f.map_smul, g.map_smul]

def left (b : BilinMap M N P) (x : M.Carrier) : ModHom N P where
  toFun := b.toFun x
  map_zero := b.map_zero_right x
  map_add := b.map_add_right x
  map_smul r := b.map_smul_right r x

def right (b : BilinMap M N P) (y : N.Carrier) : ModHom M P where
  toFun x := b.toFun x y
  map_zero := b.map_zero_left y
  map_add x z := b.map_add_left x z y
  map_smul r x := b.map_smul_left r x y

lemma mapSum (f : ModHom M N) {n : Nat} (v : Fin n → M.Carrier) :
    f.toFun (finSum M v) = finSum N (fun i => f.toFun (v i)) := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih => simp only [finSum, f.map_add, ih]

def sumHom {n : Nat} (f : Fin n → ModHom M N) : ModHom M N where
  toFun x := finSum N (fun i => (f i).toFun x)
  map_zero := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [finSum, ModHom.map_zero, N.add_zero]
      exact ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  map_add x y := by
    induction n with
    | zero => exact (N.add_zero _).symm
    | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), ModHom.map_add, interchange]
  map_smul r x := by
    induction n with
    | zero => exact (N.smul_zero _).symm
    | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), ModHom.map_smul, N.smul_add]

lemma retract (T : TensorProd M N) (b : BilinMap M N P) (f : ModHom P T.toMod)
    (h : ∀ x y, f.toFun (b.toFun x y) = T.tmul.toFun x y) :
    ∀ t, f.toFun ((kunnethMap T b).toFun t) = t := by
  let I : ModHom T.toMod T.toMod := ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  apply T.lift_unique T.toMod (comp f (kunnethMap T b)) I
  intro x y
  change f.toFun ((T.lift P b).toFun _) = T.tmul.toFun x y
  rw [T.lift_tmul, h]

def bassTensor : TensorProd intMod intPairMod where
  toMod := intPairMod
  tmul := {
    toFun := intPairMod.smul
    map_zero_left := fun ⟨a,b⟩ => Prod.ext (Int.zero_mul a) (Int.zero_mul b)
    map_add_left := intPairMod.add_smul
    map_smul_left := intPairMod.mul_smul
    map_zero_right := intPairMod.smul_zero
    map_add_right := intPairMod.smul_add
    map_smul_right := by
      intro r n y
      erw [← intPairMod.mul_smul, ← intPairMod.mul_smul, intRing.mul_comm]
  }
  lift _ b := left b intRing.one
  lift_tmul _ b n y := by
    change b.toFun intRing.one (intPairMod.smul n y) = b.toFun n y
    erw [b.map_smul_right, ← b.map_smul_left, show intMod.smul n intRing.one = n from
      (intRing.mul_comm n intRing.one).trans (intRing.one_mul n)]
  lift_unique _ f g h t := by
    have e := h intRing.one t
    change f.toFun (intPairMod.smul intRing.one t) = g.toFun (intPairMod.smul intRing.one t) at e
    rwa [intPairMod.one_smul] at e

end KunnethAux

open KunnethAux

theorem OMA.solution : type_of% @OMA.S_mo_444166.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R X Y Z T D
    let f := sumHom (fun i => comp (left T.tmul (D.diagLeft i)) (D.pushSlice i))
    refine ⟨f, retract T D.extProd f ?_, ?_⟩
    · intro x y
      have h := mapSum (right T.tmul y)
        (fun i => X.smul (D.eulerSlice i x) (D.diagLeft i))
      rw [D.diag_repro_X] at h
      simpa only [f, sumHom, comp, left, right, D.proj_formula,
        T.tmul.map_smul_left, T.tmul.map_smul_right] using h.symm
    · intro z
      unfold f sumHom comp left kunnethMap
      dsimp only
      rw [mapSum]
      simp only [T.lift_tmul, D.diag_repro_XY]
  · intro R X Y Z T D
    let f := sumHom (fun i => comp (right T.tmul (D.basisY i)) (D.pushFirst i))
    have h : ∀ t, f.toFun ((kunnethMap T D.extProd).toFun t) = t := by
      apply retract
      intro x y
      have e := mapSum (left T.tmul x)
        (fun i => Y.smul (D.eulerY i y) (D.basisY i))
      rw [D.dual_basis_Y] at e
      simpa only [f, sumHom, comp, left, right, D.proj_formula,
        T.tmul.map_smul_left, T.tmul.map_smul_right] using e.symm
    exact ⟨f, h, fun _ _ e => Function.LeftInverse.injective h e⟩
  · refine ⟨bassTensor, ?_, (show Int × Int × Int from (0, 0, 1)), ?_⟩
    · intro x y h
      change ((1 : Int) * x.1, 1 * x.2, (0 : Int)) =
        ((1 : Int) * y.1, 1 * y.2, (0 : Int)) at h
      simp only [Int.one_mul] at h
      exact congrArg (fun p : Int × Int × Int => (p.1, p.2.1)) h
    · intro t h
      exact (by decide : (0 : Int) ≠ 1) (congrArg (fun p : Int × Int × Int => p.2.2) h)
  · intro R X Y Z T b f h
    let k := kunnethMap T b
    change ∀ t, f.toFun (k.toFun t) = t at h
    constructor
    · intro surj z hz
      obtain ⟨t, rfl⟩ := surj z
      have e := (h t).symm.trans hz
      rw [e, ModHom.map_zero]
    · intro ker z
      have e : Z.add z (k.toFun (T.toMod.neg (f.toFun z))) = Z.zero := by
        apply ker
        rw [f.map_add, h, T.toMod.add_neg]
      refine ⟨f.toFun z, ?_⟩
      change k.toFun (f.toFun z) = z
      apply cancelRight Z (z := k.toFun (T.toMod.neg (f.toFun z)))
      rw [e, ← k.map_add, T.toMod.add_neg, k.map_zero]
