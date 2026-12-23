import OMAStatements.S_mo_473025
import Mathlib.Algebra.Ring.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.OrdinaryProof

open OMA.S_mo_473025

variable {A : Type} [CommRing A]

private lemma mat_eq {M N : Mat2 A}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M
  cases N
  simp only at ha hb hc hd
  subst ha hb hc hd
  rfl

private lemma assoc (M N K : Mat2 A) :
    (M.mul N).mul K = M.mul (N.mul K) := by
  apply mat_eq <;> dsimp [Mat2.mul] <;> ring

private lemma det_mul (M N : Mat2 A) : (M.mul N).det = M.det * N.det := by
  dsimp [Mat2.det, Mat2.mul]
  ring

private lemma act_mul (M N : Mat2 A) (v : A × A) :
    (M.mul N).mulVec v = M.mulVec (N.mulVec v) := by
  apply Prod.ext <;> dsimp [Mat2.mulVec, Mat2.mul] <;> ring

private lemma act_scale (M : Mat2 A) (r : A) (v : A × A) :
    M.mulVec (r * v.1, r * v.2) = (r * (M.mulVec v).1, r * (M.mulVec v).2) := by
  apply Prod.ext <;> dsimp [Mat2.mulVec] <;> ring

private lemma inv_det (P : GL2 A) : P.detUnit.inv * P.mat.det = 1 := by
  rw [P.det_eq]
  exact P.detUnit.inv_val

private lemma inv_mul (P : GL2 A) : P.inv.mat.mul P.mat = Mat2.one := by
  have h := inv_det P
  unfold Mat2.det at h
  apply mat_eq <;> dsimp [GL2.inv, Mat2.mul, Mat2.one]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

private lemma mul_inv (P : GL2 A) : P.mat.mul P.inv.mat = Mat2.one := by
  have h := inv_det P
  unfold Mat2.det at h
  apply mat_eq <;> dsimp [GL2.inv, Mat2.mul, Mat2.one]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

private def conjMat (P : GL2 A) (M : Mat2 A) := (P.inv.mat.mul M).mul P.mat

private lemma conj_det (P : GL2 A) (M : Mat2 A) : (conjMat P M).det = M.det := by
  unfold conjMat
  rw [det_mul, det_mul, P.inv.det_eq, mul_right_comm]
  change P.detUnit.inv * P.mat.det * M.det = M.det
  rw [inv_det, one_mul]

private lemma first_col (P : GL2 A) (M : Mat2 A) (x : A) :
    (conjMat P M).a = x ∧ (conjMat P M).c = 0 ↔
      M.mulVec (P.mat.a, P.mat.c) = (x * P.mat.a, x * P.mat.c) := by
  have h : ((conjMat P M).a, (conjMat P M).c) =
      P.inv.mat.mulVec (M.mulVec (P.mat.a, P.mat.c)) :=
    act_mul P.inv.mat M (P.mat.a, P.mat.c)
  constructor
  · rintro ⟨ha, hc⟩
    rw [ha, hc] at h
    have e := congrArg P.mat.mulVec h
    rw [← act_mul, mul_inv] at e
    simpa [Mat2.one, Mat2.mulVec, mul_comm] using e.symm
  · intro he
    have e : P.inv.mat.mulVec (P.mat.a, P.mat.c) = (1, 0) :=
      congrArg (fun N : Mat2 A => (N.a, N.c)) (inv_mul P)
    rw [he, act_scale P.inv.mat x (P.mat.a, P.mat.c), e] at h
    simpa using h

private lemma ordinary_iff (I : Type) [Group I] (A : Type) [CommRing A]
    (hloc : IsLocalCommRing A) (ρ : Rep2 I A) (χ : I → Aˣ) :
    IsOrdinary ρ χ ↔
      (∃ v : A × A, IsUnimodular v ∧
        ∀ g : I, (ρ.toFun g).mat.mulVec v = ((χ g).1 * v.1, (χ g).1 * v.2) ∧
          (ρ.toFun g).mat.det = (χ g).1) := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨(P.mat.a, P.mat.c), ?_, ?_⟩
    · have h : IsUnit P.mat.det := P.det_eq.symm ▸ P.detUnit.isUnit
      rw [Mat2.det, sub_eq_add_neg] at h
      rcases hloc.2 _ _ h with h₁ | h₂
      · exact Or.inl (isUnit_of_mul_isUnit_left h₁)
      · exact Or.inr (isUnit_of_mul_isUnit_right ((IsUnit.neg_iff _).mp h₂))
    · intro g
      obtain ⟨ha, hc, hd⟩ := hP g
      refine ⟨(first_col P _ _).mp ⟨ha, hc⟩, ?_⟩
      rw [← conj_det P, conjMat, Mat2.det, ha, hc, hd, mul_one, mul_zero, sub_zero]
  · rintro ⟨v, hv, hρ⟩
    have hex : ∃ P : GL2 A, P.mat.a = v.1 ∧ P.mat.c = v.2 := by
      rcases hv with ⟨u, hu⟩ | ⟨u, hu⟩
      · refine ⟨⟨⟨v.1, 0, v.2, 1⟩, u, ?_⟩, rfl, rfl⟩
        simp [Mat2.det, hu]
      · refine ⟨⟨⟨v.1, -1, v.2, 0⟩, u, ?_⟩, rfl, rfl⟩
        simp [Mat2.det, hu]
    obtain ⟨P, hp, hq⟩ := hex
    refine ⟨P, fun g => ?_⟩
    obtain ⟨he, hd⟩ := hρ g
    obtain ⟨ha, hc⟩ := (first_col P (ρ.toFun g).mat (χ g).1).mpr (by
      rw [hp, hq]
      exact he)
    refine ⟨ha, hc, ?_⟩
    have h := (conj_det P (ρ.toFun g).mat).trans hd
    rw [Mat2.det, ha, hc, mul_zero, sub_zero] at h
    apply (χ g).isUnit.mul_left_cancel
    rw [mul_one]
    exact h

private lemma unique_line (I : Type) [Group I] (A : Type) [CommRing A]
    (ρ : Rep2 I A) (χ : I → Aˣ) (P : GL2 A)
    (hP : ∀ g : I,
      let M := (P.inv.mat.mul (ρ.toFun g).mat).mul P.mat
      M.a = (χ g).1 ∧ M.c = 0 ∧ M.d = 1)
    (hg : ∃ g : I, IsUnit ((χ g).1 - 1))
    (w : A × A)
    (hw : ∀ g : I, (ρ.toFun g).mat.mulVec w = ((χ g).1 * w.1, (χ g).1 * w.2)) :
    ∃ t : A, w = (t * P.mat.a, t * P.mat.c) := by
  obtain ⟨g, hu⟩ := hg
  obtain ⟨_, hc, hd⟩ := hP g
  let q := P.inv.mat.mulVec w
  have hq : P.mat.mulVec q = w := by
    unfold q
    rw [← act_mul, mul_inv]
    simp [Mat2.one, Mat2.mulVec]
  have he : ((P.inv.mat.mul (ρ.toFun g).mat).mul P.mat).mulVec q =
      ((χ g).1 * q.1, (χ g).1 * q.2) := by
    rw [act_mul, hq, act_mul, hw, act_scale]
  have e := congrArg Prod.snd he
  dsimp only [Mat2.mulVec] at e
  rw [hc, hd, zero_mul, zero_add, one_mul] at e
  have hz : q.2 = 0 := by
    apply hu.mul_left_cancel
    rw [mul_zero, sub_mul, one_mul, ← e, sub_self]
  refine ⟨q.1, hq.symm.trans ?_⟩
  simp [Mat2.mulVec, hz, mul_comm]

private lemma diagonalize (A : Type) [CommRing A] (hloc : IsLocalCommRing A)
    (M : GL2 A) (x : Aˣ)
    (hdet : M.mat.det = x.1) (htr : M.mat.trace = x.1 + 1)
    (ha : IsUnit (M.mat.a - 1)) (_ : IsUnit (x.1 - M.mat.d))
    (hc : ¬ IsUnit M.mat.c) :
    ∃ P : GL2 A, (P.inv.mat.mul M.mat).mul P.mat = ⟨x.1, 0, 0, 1⟩ := by
  let B : Mat2 A := ⟨M.mat.a - 1, -M.mat.b, M.mat.c, M.mat.a - 1⟩
  have hb : IsUnit B.det := by
    have h : IsUnit (B.det + -M.mat.b * M.mat.c) := by
      unfold Mat2.det
      dsimp only [B]
      rw [sub_add_cancel]
      exact ha.mul ha
    exact (hloc.2 _ _ h).resolve_right (fun h' => hc (isUnit_of_mul_isUnit_right h'))
  obtain ⟨u, hu⟩ := hb
  let P : GL2 A := ⟨B, u, hu.symm⟩
  refine ⟨P, ?_⟩
  have hMP : M.mat.mul P.mat = P.mat.mul ⟨x.1, 0, 0, 1⟩ := by
    unfold Mat2.det at hdet
    unfold Mat2.trace at htr
    apply mat_eq <;> dsimp only [Mat2.mul, P, B]
    · linear_combination M.mat.a * htr - hdet
    · ring
    · linear_combination M.mat.c * htr
    · linear_combination hdet - htr
  rw [assoc, hMP, ← assoc, inv_mul]
  simp [Mat2.one, Mat2.mul]

private def liftOne {k : Type} [CommRing k] (t : k) : DualNum k := ⟨1, t⟩

private lemma lift_add {k : Type} [CommRing k] (s t : k) :
    liftOne (s + t) = liftOne s * liftOne t := by
  change DualNum.mk 1 (s + t) = DualNum.mk (1 * 1) (1 * t + s * 1)
  simp [add_comm]

private lemma fixed_re {k : Type} [CommRing k] (t : k) (ht : IsUnit t)
    (z : DualNum k) (h : liftOne t * z = z) : z.re = 0 := by
  have e := congrArg DualNum.eps h
  change 1 * z.eps + t * z.re = z.eps at e
  apply ht.mul_left_cancel
  rw [mul_zero]
  simpa using e

private lemma counterexample (k : Type) [CommRing k] (hk : (1 : k) ≠ 0) :
    ∃ ρ : Rep2 ZGroup (DualNum k),
      (∀ g : ZGroup, matRed (ρ.toFun g).mat = Mat2.one) ∧
      (∀ g : ZGroup, (ρ.toFun g).mat.det = 1) ∧
      ¬ IsOrdinary ρ (fun _ => 1) := by
  let D : ZGroup → Mat2 (DualNum k) := fun g =>
    ⟨liftOne (g.val : k), 0, 0, liftOne (-(g.val : k))⟩
  have hz : liftOne (0 : k) = 1 := rfl
  have hdet (g : ZGroup) : (D g).det = 1 := by
    simp [D, Mat2.det, ← lift_add, hz]
  let ρ : Rep2 ZGroup (DualNum k) := {
    toFun := fun g => ⟨D g, 1, hdet g⟩
    map_one := by
      have h : (1 : ZGroup).val = 0 := rfl
      simp [D, h, hz, Mat2.one]
    map_mul := fun g h => by
      have e : (g * h).val = g.val + h.val := rfl
      simp [D, Mat2.mul, e, lift_add, mul_comm]
  }
  refine ⟨ρ, fun _ => rfl, hdet, ?_⟩
  rintro ⟨P, hP⟩
  let g : ZGroup := ⟨1⟩
  obtain ⟨ha, hc, _⟩ := hP g
  have he := (first_col P (D g) 1).mp ⟨ha, hc⟩
  have ea : P.mat.a.re = 0 := by
    apply fixed_re 1 isUnit_one
    simpa [Mat2.mulVec, D, g] using congrArg Prod.fst he
  have ec : P.mat.c.re = 0 := by
    apply fixed_re (-1) isUnit_one.neg
    simpa [Mat2.mulVec, D, g] using congrArg Prod.snd he
  have hd := congrArg DualNum.re P.det_eq
  change P.mat.a.re * P.mat.d.re + -(P.mat.b.re * P.mat.c.re) = P.detUnit.1.re at hd
  rw [ea, ec, zero_mul, mul_zero, neg_zero, add_zero] at hd
  have hi := congrArg DualNum.re P.detUnit.val_inv
  change P.detUnit.1.re * P.detUnit.inv.re = 1 at hi
  rw [← hd, zero_mul] at hi
  exact hk hi.symm

end OMA.OrdinaryProof

open OMA.OrdinaryProof

theorem OMA.solution : type_of% @OMA.S_mo_473025.main :=
  ⟨ordinary_iff, unique_line, diagonalize, counterexample⟩
