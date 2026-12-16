import OMAStatements.S_mo_6799
import Mathlib

open OMA.S_mo_6799

namespace Lifting

scoped instance (A : AbGrp) : Zero A.Carrier := ⟨A.zero⟩
scoped instance (A : AbGrp) : Add A.Carrier := ⟨A.add⟩
scoped instance (A : AbGrp) : Neg A.Carrier := ⟨A.neg⟩

scoped instance grp (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add a)
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma diff {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  apply eq_sub_of_add_eq
  change B.add _ _ = _
  rw [← f.map_add]
  exact congrArg f.toFun (sub_add_cancel x y)

scoped instance ringK (K : FieldData) : CommRing K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : One K.Carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.add_left_neg K.mul_assoc
    K.mul_comm K.one_mul K.left_distrib

variable {S : TwoChartHomSystem} {f : GlobalQ S}

lemma compareLifts (l m : LocalLift S f) (d : S.homK₀₁.Carrier)
    (h : S.ι₀₁.toFun d =
      (S.resI₀.toFun l.l₀ - S.resI₁.toFun l.l₁) -
      (S.resI₀.toFun m.l₀ - S.resI₁.toFun m.l₁)) :
    IsCechCoboundary S d := by
  obtain ⟨a, ha⟩ := S.exact₀ (l.l₀ - m.l₀) (by
    rw [diff, l.lift₀, m.lift₀]; exact sub_self _)
  obtain ⟨b, hb⟩ := S.exact₁ (l.l₁ - m.l₁) (by
    rw [diff, l.lift₁, m.lift₁]; exact sub_self _)
  refine ⟨a, b, S.ι₀₁_inj _ _ ?_⟩
  change S.ι₀₁.toFun d = S.ι₀₁.toFun (S.resK₀.toFun a - S.resK₁.toFun b)
  rw [h, diff, ← S.resI₀_ι₀, ← S.resI₁_ι₁, ha, hb, diff, diff]
  abel

lemma criterion (l : LocalLift S f) (d : S.homK₀₁.Carrier)
    (h : IsObstructionCocycle S l d) :
    (∃ g : GlobalI S, IsGlobalLift S f g) ↔ IsCechCoboundary S d := by
  change S.ι₀₁.toFun d = S.resI₀.toFun l.l₀ - S.resI₁.toFun l.l₁ at h
  constructor
  · rintro ⟨g, h₀, h₁⟩
    apply compareLifts l ⟨g.g₀, g.g₁, h₀, h₁⟩
    dsimp only
    rw [g.compat, sub_self, sub_zero, h]
  · rintro ⟨a, b, e⟩
    change d = S.resK₀.toFun a - S.resK₁.toFun b at e
    rw [e, diff, ← S.resI₀_ι₀, ← S.resI₁_ι₁] at h
    refine ⟨⟨l.l₀ - S.ι₀.toFun a, l.l₁ - S.ι₁.toFun b, ?_⟩, ?_, ?_⟩
    · rw [diff, diff, ← sub_eq_zero]
      calc
        _ = (S.resI₀.toFun l.l₀ - S.resI₁.toFun l.l₁) -
            (S.resI₀.toFun (S.ι₀.toFun a) - S.resI₁.toFun (S.ι₁.toFun b)) := by abel
        _ = 0 := by rw [h, sub_self]
    · dsimp only
      rw [diff, S.π₀_ι₀, l.lift₀]
      exact sub_zero _
    · dsimp only
      rw [diff, S.π₁_ι₁, l.lift₁]
      exact sub_zero _

def det {R : Type} [CommRing R] (a b c d e f g h i : R) : R :=
  a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)

lemma rankTwo {R : Type} [CommRing R] (x y z u v w a b c d e f : R) :
    det (a*x+b*u) (a*y+b*v) (a*z+b*w)
        (c*x+d*u) (c*y+d*v) (c*z+d*w)
        (e*x+f*u) (e*y+f*v) (e*z+f*w) = 0 := by
  unfold det
  ring

def mono (K : FieldData) (i : ℕ) : PolyFun K :=
  ⟨fun n => if n = i then K.one else K.zero,
    i+1, fun n hn => if_neg (by omega)⟩

lemma glue (K : FieldData) :
    (resPos K).toFun (mono K 0) = (resNeg K).toFun (mono K 0) := by
  apply Subtype.ext
  funext n
  change (if 0 ≤ n then (mono K 0).1 n.toNat else K.zero) =
    (if n ≤ 0 then (mono K 0).1 (-n).toNat else K.zero)
  simp only [mono]
  split_ifs <;> first | rfl | omega

def lin (K : FieldData) (a b c : K.Carrier) : BivPoly K :=
  ⟨fun i j => if i = 0 ∧ j = 0 then a else
    if i = 1 ∧ j = 0 then b else if i = 0 ∧ j = 1 then c else K.zero,
    2, by
      intro i j h
      dsimp only
      split_ifs <;> first | rfl | omega⟩

end Lifting

open Lifting

theorem OMA.solution : type_of% @OMA.S_mo_6799.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S f l
    refine ⟨?_, ?_, criterion l⟩
    · obtain ⟨d, hd⟩ := S.exact₀₁ (S.resI₀.toFun l.l₀ - S.resI₁.toFun l.l₁) (by
        rw [diff, ← S.resQ₀_π₀, ← S.resQ₁_π₁, l.lift₀, l.lift₁, f.compat]
        exact sub_self _)
      exact ⟨d, hd, fun d' h => S.ι₀₁_inj _ _ (Eq.trans h hd.symm)⟩
    · intro m d e hd he
      apply compareLifts l m (d - e)
      rw [diff]
      exact congrArg₂ (· - ·) hd he
  · intro K
    have noLift : ¬ ∃ g : GlobalI (p1TrivialBundleSystem K),
        IsGlobalLift (p1TrivialBundleSystem K) (p1EvalMorph K) g := by
      rintro ⟨g, h, _⟩
      have e := congrArg (fun p : LaurFun K => p.1 1) g.compat
      exact K.zero_ne_one (Eq.trans e.symm h)
    let l : LocalLift (p1TrivialBundleSystem K) (p1EvalMorph K) :=
      ⟨⟨mono K 1, rfl⟩, polyZero K, rfl, rfl⟩
    refine ⟨⟨l, _, rfl, ?_⟩, noLift⟩
    exact fun h => noLift ((criterion l _ rfl).mpr h)
  · intro K
    exact ⟨⟨⟨mono K 1, rfl⟩, rfl⟩, ⟨⟨mono K 0, mono K 0, glue K⟩, rfl, rfl⟩⟩
  · intro K
    refine ⟨?_, ?_, ?_⟩
    · intro u v _ _ span
      obtain ⟨a,b,h₁,h₂,h₃⟩ := span 1 0 0
      obtain ⟨c,d,h₄,h₅,h₆⟩ := span 0 1 0
      obtain ⟨e,f,h₇,h₈,h₉⟩ := span 0 0 1
      have h := rankTwo (u.1 2 0) (u.1 1 1) (u.1 0 2)
        (v.1 2 0) (v.1 1 1) (v.1 0 2) a b c d e f
      change det (K.add (K.mul a (u.1 2 0)) (K.mul b (v.1 2 0)))
        (K.add (K.mul a (u.1 1 1)) (K.mul b (v.1 1 1)))
        (K.add (K.mul a (u.1 0 2)) (K.mul b (v.1 0 2)))
        (K.add (K.mul c (u.1 2 0)) (K.mul d (v.1 2 0)))
        (K.add (K.mul c (u.1 1 1)) (K.mul d (v.1 1 1)))
        (K.add (K.mul c (u.1 0 2)) (K.mul d (v.1 0 2)))
        (K.add (K.mul e (u.1 2 0)) (K.mul f (v.1 2 0)))
        (K.add (K.mul e (u.1 1 1)) (K.mul f (v.1 1 1)))
        (K.add (K.mul e (u.1 0 2)) (K.mul f (v.1 0 2))) = 0 at h
      rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉] at h
      simp [det] at h
      exact K.zero_ne_one h.symm
    · intro p q r
      refine ⟨?_, rfl⟩
      simp [InFatIdeal, fatGlobalLift, bivAdd, bivMulX2, bivMulXY, bivMulY2, K.zero_add]
    · intro q
      refine ⟨lin K q.c20 q.c30 q.c21, lin K q.c11 K.zero K.zero,
        lin K q.c02 q.c12 q.c03, ?_⟩
      have az (x : K.Carrier) : K.add x K.zero = x :=
        (K.add_comm _ _).trans (K.zero_add _)
      simp [fatConormalMap, fatProj, fatGlobalLift, bivAdd, bivMulX2, bivMulXY,
        bivMulY2, lin, az, K.zero_add]
