import OMAStatements.S_mo_281762
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Prod

open OMA.S_mo_281762

namespace BlowAux

lemma cancel (A : EvenCohomRing) {i : ℕ} (a b : A.H i)
    (h : A.add i a b = a) : b = A.zero i := by
  have e := congrArg (A.add i (A.neg i a)) h
  rwa [← A.add_assoc, A.add_left_neg, A.zero_add] at e

lemma pushPull {A B : EvenCohomRing} (g : GysinMap A B) (x : B.H 1) :
    g.push (g.pull.map 1 x) = B.cup x (g.push A.one) := by
  simpa only [A.cup_one] using g.proj_formula x A.one

lemma excess (D : BlowUpCohomologyData) (x : D.HX.H 1) (n : ℕ) :
    D.HW.cup (D.pi_pull.map 1 x) (nsmulCohom D.HW 1 n (D.jE.push D.HE.one)) =
      D.jE.push (D.pE_pull.map 1 (nsmulCohom D.HY 1 n (D.iY_pull.map 1 x))) := by
  induction n with
  | zero =>
    rw [nsmulCohom, nsmulCohom, D.pE_pull.map_zero, D.jE.push_zero]
    apply cancel D.HW
    rw [← D.HW.cup_add_right, D.HW.zero_add]
  | succ n ih =>
    rw [nsmulCohom, nsmulCohom, D.HW.cup_add_right, ih, D.pE_pull.map_add,
      D.jE.push_add, ← D.sq_exc, pushPull]

lemma formula (D : BlowUpCohomologyData) (x : D.HX.H 1) :
    D.pi_pull.map 2 (D.j2.push (D.j2.pull.map 1 x)) =
      D.HW.add 2 (D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 x)))
        (D.jE.push (D.pE_pull.map 1 (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 x)))) := by
  rw [pushPull, D.pi_pull.map_cup x (D.j2.push D.HZ.one), D.strict_transform_class,
    D.HW.cup_add_right, excess, ← D.sq_strict, pushPull]

lemma detect (D : BlowUpCohomologyData) (b : D.HY.H 1)
    (h : D.jE.push (D.pE_pull.map 1 b) = D.HW.zero 2) : b = D.HY.zero 1 := by
  apply (D.blowup_h4_inj (D.HX.zero 2) (D.HX.zero 2) b (D.HY.zero 1) ?_).2
  rw [h, D.pE_pull.map_zero, D.jE.push_zero]

variable (k : BaseField)

lemma mz (a : k.carrier) : k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
    rw [← k.left_distrib, k.zero_add]
  have e := congrArg (k.add (k.neg (k.mul a k.zero))) h
  rwa [← k.add_assoc, k.add_left_neg, k.zero_add] at e

lemma zm (a : k.carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, mz]

def pt {n : ℕ} (u : NonzeroVec k n) : ProjSpace k n :=
  Quotient.mk (projSetoid k n) u

lemma parallel (v u : NonzeroVec k 1)
    (h : k.mul (v.1 0) (u.1 1) = k.mul (v.1 1) (u.1 0)) :
    pt k v = pt k u := by
  obtain ⟨i, hi⟩ := v.2
  have cross (j : Fin 2) : k.mul (v.1 i) (u.1 j) = k.mul (v.1 j) (u.1 i) := by
    have two (t : Fin 2) : t = 0 ∨ t = 1 := by omega
    rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
    · rfl
    · exact h
    · exact h.symm
    · rfl
  have scale (j : Fin 2) :
      u.1 j = k.mul (k.mul (k.inv (v.1 i)) (u.1 i)) (v.1 j) := by
    rw [k.mul_assoc, k.mul_comm (u.1 i), ← cross j, ← k.mul_assoc,
      k.mul_comm (k.inv _), k.mul_inv_cancel _ hi, k.one_mul]
  apply Quotient.sound
  refine ⟨_, ?_, scale⟩
  intro e
  obtain ⟨j, hj⟩ := u.2
  apply hj
  rw [scale j, e, zm]

def pair (a b : k.carrier) (h : ¬ (a = k.zero ∧ b = k.zero)) : NonzeroVec k 1 :=
  ⟨fun i => if i = 0 then a else b, by
    by_cases ha : a = k.zero
    · exact ⟨1, fun hb => h ⟨ha, hb⟩⟩
    · exact ⟨0, ha⟩⟩

def horizontal : NonzeroVec k 1 :=
  pair k k.one k.zero (fun h => k.zero_ne_one h.1.symm)

def vertical : NonzeroVec k 1 :=
  pair k k.zero k.one (fun h => k.zero_ne_one h.2.symm)

def origin : NonzeroVec k 3 :=
  ⟨fun i => if i = 0 then k.one else k.zero, ⟨0, fun h => k.zero_ne_one h.symm⟩⟩

lemma uniqueOff (x : ProjSpace k 3) (u v : ProjSpace k 1)
    (hu : blowUpEq k x u) (hv : blowUpEq k x v) (hx : ¬ lineP3 k x) : u = v := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep u
  obtain ⟨c, rfl⟩ := Quotient.exists_rep v
  let w := pair k (a.1 2) (a.1 3) hx
  exact (parallel k w b hu).symm.trans (parallel k w c hv)

lemma horizEq (x : ProjSpace k 3) (hx : hyperplaneP3 k x) :
    blowUpEq k x (pt k (horizontal k)) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  change a.1 3 = k.zero at hx
  change k.mul (a.1 2) k.zero = k.mul (a.1 3) k.one
  rw [hx, mz, zm]

lemma horizOnly (x : ProjSpace k 3) (u : ProjSpace k 1) (h : blowUpEq k x u)
    (hs : strictTransformH k ⟨(x, u), h⟩) : pt k (horizontal k) = u := by
  obtain ⟨b, rfl⟩ := Quotient.exists_rep u
  apply parallel k (horizontal k) b
  have hb : b.1 1 = k.zero := hs.2
  change k.mul k.one (b.1 1) = k.mul k.zero (b.1 0)
  rw [hb, mz, zm]

lemma overOrigin (v : NonzeroVec k 1) :
    blowUpEq k (pt k (origin k)) (pt k v) := by
  change k.mul k.zero (v.1 1) = k.mul k.zero (v.1 0)
  rw [zm, zm]

def R (A : Type) [CommRing A] : EvenCohomRing where
  H _ := A
  zero _ := 0
  add _ := (· + ·)
  neg _ := Neg.neg
  one := 1
  cup := (· * ·)
  add_assoc _ := add_assoc
  zero_add _ := zero_add
  add_comm _ := add_comm
  add_left_neg _ := neg_add_cancel
  cup_one := mul_one
  cup_add_right := mul_add

def ident : GradedRingHom (R ℤ) (R ℤ) where
  map _ x := x
  map_zero _ := rfl
  map_add _ _ _ := rfl
  map_one := rfl
  map_cup _ _ := rfl

def diag : GradedRingHom (R ℤ) (R (ℤ × ℤ)) where
  map _ x := (x, x)
  map_zero _ := rfl
  map_add _ _ _ := rfl
  map_one := rfl
  map_cup _ _ := rfl

def g₁ : GysinMap (R ℤ) (R (ℤ × ℤ)) where
  pull := {
    map := fun _ x => x.1
    map_zero := fun _ => rfl
    map_add := fun _ _ _ => rfl
    map_one := rfl
    map_cup := fun _ _ => rfl }
  push x := (x, 0)
  push_zero := rfl
  push_add _ _ := rfl
  proj_formula b _ := Prod.ext rfl (mul_zero (b.2 : ℤ)).symm

def gE : GysinMap (R ℤ) (R (ℤ × ℤ)) where
  pull := {
    map := fun _ x => x.2
    map_zero := fun _ => rfl
    map_add := fun _ _ _ => rfl
    map_one := rfl
    map_cup := fun _ _ => rfl }
  push x := (0, x)
  push_zero := rfl
  push_add _ _ := rfl
  proj_formula b _ := Prod.ext (mul_zero (b.1 : ℤ)).symm rfl

def model : BlowUpCohomologyData where
  HX := R ℤ
  HY := R ℤ
  HZ := R ℤ
  HW := R (ℤ × ℤ)
  HE := R ℤ
  HY1 := R ℤ
  pi_pull := diag
  iY_pull := ident
  pE_pull := ident
  pi1_pull := ident
  pi1_pull_inv := ident
  pi1_left_inv _ _ := rfl
  pi1_right_inv _ _ := rfl
  j1 := g₁
  j2 := {
    pull := ident
    push := fun x => x
    push_zero := rfl
    push_add := fun _ _ => rfl
    proj_formula := fun _ _ => rfl }
  jE := gE
  sq_strict _ _ := rfl
  sq_exc _ _ := rfl
  mult := 1
  strict_transform_class := rfl
  blowup_h4_inj := by
    intro a b c d h
    change ℤ at a b c d
    change ((a : ℤ) + 0, (a : ℤ) + c) = ((b : ℤ) + 0, (b : ℤ) + d) at h
    have e : a = b := by simpa using congrArg Prod.fst h
    subst b
    exact ⟨rfl, Int.add_left_cancel (congrArg Prod.snd h)⟩

end BlowAux

open BlowAux

theorem OMA.solution : type_of% @OMA.S_mo_281762.main := by
  refine ⟨?_, ?_, model, (1 : ℤ), rfl, ?_⟩
  · intro D x
    refine ⟨formula D x, ?_⟩
    intro hn he
    rw [D.pi1_left_inv] at he
    apply hn
    apply detect
    exact cancel D.HW _ _ ((formula D x).symm.trans he.symm)
  · intro k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨x, u⟩, hu⟩ ⟨⟨y, v⟩, hv⟩ hx _ e
      change x = y at e
      subst y
      exact Subtype.ext (Prod.ext rfl (uniqueOff k x u v hu hv hx))
    · intro x hx
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      let w := pair k (a.1 2) (a.1 3) hx
      exact ⟨⟨(pt k a, pt k w), k.mul_comm (a.1 2) (a.1 3)⟩, hx, rfl⟩
    · rintro ⟨⟨x, u⟩, hu⟩ ⟨⟨y, v⟩, hv⟩ hs ht e
      change x = y at e
      subst y
      exact Subtype.ext (Prod.ext rfl
        ((horizOnly k x u hu hs).symm.trans (horizOnly k x v hv ht)))
    · intro x hx
      exact ⟨⟨(x, pt k (horizontal k)), horizEq k x hx⟩, ⟨hx, rfl⟩, rfl⟩
    · exact ⟨⟨(_, _), overOrigin k (horizontal k)⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨⟨(_, _), overOrigin k (vertical k)⟩, ⟨rfl, rfl⟩,
        fun hs => k.zero_ne_one (Eq.symm hs.2)⟩
    · rintro ⟨⟨x, u⟩, hu⟩
      constructor
      · intro hx
        by_cases h : lineP3 k x
        · exact Or.inr h
        · have e := uniqueOff k x u _ hu (horizEq k x hx) h
          subst u
          exact Or.inl ⟨hx, rfl⟩
      · rintro (hs | he)
        · exact hs.1
        · change lineP3 k x at he
          change hyperplaneP3 k x
          obtain ⟨a, rfl⟩ := Quotient.exists_rep x
          exact he.2
  · change ((1 : ℤ), (0 : ℤ)) ≠ (1, 1)
    decide
