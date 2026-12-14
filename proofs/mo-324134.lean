import OMAStatements.S_mo_324134
import Mathlib

open OMA.S_mo_324134

namespace Perturb

variable (V : QVec)

scoped instance : Zero V.carrier := ⟨V.zero⟩
scoped instance : Add V.carrier := ⟨V.add⟩
scoped instance : Neg V.carrier := ⟨V.neg⟩

scoped instance group : AddCommGroup V.carrier where
  add := V.add
  zero := V.zero
  neg := V.neg
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero a := (V.add_comm _ _).trans (V.zero_add a)
  add_comm := V.add_comm
  neg_add_cancel := V.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

scoped instance action : SMul ℚ V.carrier := ⟨V.smul⟩

scoped instance modQ : Module ℚ V.carrier :=
  Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul

lemma plus (a b : V.carrier) : V.add a b = a + b := rfl
lemma scale (r : ℚ) (a : V.carrier) : V.smul r a = r • a := rfl
lemma origin : V.zero = (0 : V.carrier) := rfl

variable (L : LInf3) (x y z : L.V.carrier)

lemma bAdd : L.l₂ x (L.V.add y z) = L.V.add (L.l₂ x y) (L.l₂ x z) := by
  rw [L.l₂_comm, L.l₂_add_left, L.l₂_comm y, L.l₂_comm z]

lemma bSmul (r : ℚ) : L.l₂ x (L.V.smul r y) = L.V.smul r (L.l₂ x y) := by
  rw [L.l₂_comm, L.l₂_smul_left, L.l₂_comm y]

lemma tAdd (w : L.V.carrier) :
    L.l₃ x (L.V.add y z) w = L.V.add (L.l₃ x y w) (L.l₃ x z w) := by
  rw [L.l₃_swap12, L.l₃_add_1, L.l₃_swap12 y, L.l₃_swap12 z]

lemma tSmul (r : ℚ) :
    L.l₃ x (L.V.smul r y) z = L.V.smul r (L.l₃ x y z) := by
  rw [L.l₃_swap12, L.l₃_smul_1, L.l₃_swap12 y]

lemma uAdd (w : L.V.carrier) :
    L.l₃ x y (L.V.add z w) = L.V.add (L.l₃ x y z) (L.l₃ x y w) := by
  rw [L.l₃_swap23, tAdd, L.l₃_swap23 x z, L.l₃_swap23 x w]

lemma uSmul (r : ℚ) :
    L.l₃ x y (L.V.smul r z) = L.V.smul r (L.l₃ x y z) := by
  rw [L.l₃_swap23, tSmul, L.l₃_swap23 x z]

lemma expand :
    mcCurv L (L.V.add x y) =
      L.V.add (L.V.add (L.V.add (mcCurv L x) (twist1 L x y))
        (L.V.smul (1 / 2) (twist2 L x y y))) (L.V.smul (1 / 6) (L.l₃ y y y)) := by
  simp only [mcCurv, twist1, twist2, L.l₁_add, L.l₂_add_left, bAdd,
    L.l₃_add_1, tAdd, uAdd]
  simp only [L.l₂_comm, L.l₃_swap12, L.l₃_swap23, plus, scale]
  module

lemma combine {a b c d t : V.carrier} (ha : a = V.zero) (hb : b = V.zero)
    (hc : c = V.zero) (hd : d = V.zero) (r : ℚ)
    (h : t = a + b + (1/2 : ℚ) • c + r • d) : t = V.zero := by
  rw [h, ha, hb, hc, hd, origin]
  simp

set_option maxHeartbeats 1000000 in
lemma square :
    L.V.add (twist1 L x (twist1 L x y)) (twist2 L x (mcCurv L x) y) = L.V.zero := by
  simp only [twist1, twist2, mcCurv, L.l₁_add, L.l₁_smul, L.l₂_add_left,
    L.l₂_smul_left, bAdd, bSmul, tAdd, tSmul, uAdd, uSmul, L.st1, L.V.zero_add]
  have h := congrArg (fun a => (1/24 : ℚ) • a) (L.st5 x x x x y)
  simp only [origin, smul_zero] at h
  apply combine L.V (L.st2 x y) h (L.st3 x x y) (L.st4 x x x y) (1/6)
  simp only [L.l₂_comm, L.l₃_swap12, L.l₃_swap23, plus, scale]
  module

set_option maxHeartbeats 1000000 in
lemma leibniz :
    L.V.add (L.V.add (L.V.add (twist1 L x (twist2 L x y z))
      (twist2 L x (twist1 L x y) z)) (twist2 L x y (twist1 L x z)))
      (L.l₃ (mcCurv L x) y z) = L.V.zero := by
  apply combine L.V (L.st2 y z) (L.st3 x y z) (L.st4 x x y z) (L.st5 x x x y z) (1/6)
  simp only [twist1, twist2, mcCurv, L.l₁_add, L.l₂_add_left,
    L.l₂_smul_left, bAdd, bSmul, L.l₃_add_1, L.l₃_smul_1, tAdd, tSmul, uAdd, uSmul]
  simp only [L.l₂_comm, L.l₃_swap12, L.l₃_swap23, plus, scale]
  module

def plane : QVec where
  carrier := ℚ × ℚ
  zero := (0,0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  smul r a := (r * a.1, r * a.2)
  add_assoc := by intros; simp [add_assoc]
  zero_add := by intros; simp
  add_comm := by intros; simp [add_comm]
  add_left_neg := by intros; simp
  one_smul := by intros; simp
  mul_smul := by intros; simp [mul_assoc]
  smul_add := by intros; simp [mul_add]
  add_smul := by intros; simp [add_mul]

def cubic : LInf3 where
  V := plane
  l₁ _ := (0,0)
  l₂ _ _ := (0,0)
  l₃ a b c := (0, a.1 * b.1 * c.1)
  l₁_add := by intros; simp [plane]
  l₁_smul := by intros; simp [plane]
  l₂_comm := by intros; rfl
  l₂_add_left := by intros; simp [plane]
  l₂_smul_left := by intros; simp [plane]
  l₃_swap12 := by intros; simp [plane, mul_comm]
  l₃_swap23 := by intros; simp [plane, mul_assoc, mul_comm, mul_left_comm]
  l₃_add_1 := by intros; simp [plane, add_mul]
  l₃_smul_1 := by intros; simp [plane, mul_assoc]
  st1 := by intros; rfl
  st2 := by intros; simp [plane]
  st3 := by intros; simp [plane]
  st4 := by intros; simp [plane]
  st5 := by intros; simp [plane]

end Perturb

open Perturb

theorem OMA.solution : type_of% @OMA.S_mo_324134.main := by
  refine ⟨expand, ?_, ?_, ?_, ?_⟩
  · intro L x y hx
    unfold IsStrictMC at hx
    unfold IsHomotopyMC
    rw [expand, mcCurv, hx, L.V.zero_add]
  · intro L x y hx
    unfold IsHomotopyMC at *
    rw [expand, hx, L.V.zero_add]
  · intro L x
    refine ⟨square L x, leibniz L x, ?_⟩
    intro hx
    unfold IsHomotopyMC at hx
    have bz (y : L.V.carrier) : L.l₂ L.V.zero y = L.V.zero := by
      have h := L.l₂_add_left L.V.zero L.V.zero y
      rw [L.V.zero_add] at h
      simp only [plus, origin] at h ⊢
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have tz (y z : L.V.carrier) : L.l₃ L.V.zero y z = L.V.zero := by
      have h := L.l₃_add_1 L.V.zero L.V.zero y z
      rw [L.V.zero_add] at h
      simp only [plus, origin] at h ⊢
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have az (y : L.V.carrier) : L.V.add y L.V.zero = y :=
      (L.V.add_comm _ _).trans (L.V.zero_add y)
    constructor
    · intro y
      have h := square L x y
      rw [hx, twist2, bz, L.l₃_swap12 x, tz, az, az] at h
      exact h
    · intro y z
      have h := leibniz L x y z
      rw [hx, tz, az] at h
      exact h
  · refine ⟨cubic, (1,0), (-1,0), ?_⟩
    unfold IsStrictMC IsHomotopyMC mcCurv cubic plane
    norm_num
    change ((1, 0) : ℚ × ℚ) ≠ (0, 0) ∧ ((-1, 0) : ℚ × ℚ) ≠ (0, 0) ∧
      ((0, 1 / 6) : ℚ × ℚ) ≠ (0, 0)
    norm_num
