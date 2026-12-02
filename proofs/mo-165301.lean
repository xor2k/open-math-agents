import OMAStatements.S_mo_165301


/-!
An explicit group of order 729 with six base-three coordinates.
The fourth coordinate generator has order three and lies in the second center.
Every element of the third lower central subgroup has fourth coordinate zero.
-/

namespace Mo165301
open scoped commutatorElement

universe u

structure G : Type u where
  i : Fin 3
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  d : ZMod 3
  e : ZMod 3
  deriving DecidableEq

def coordinates : G.{u} ≃ Fin 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.i, x.a, x.b, x.c, x.d, x.e)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨i,a,b,c,d,e⟩; rfl

instance : Fintype G.{u} := Fintype.ofEquiv _ coordinates.symm

theorem card : Nat.card G.{u} = 3 ^ 6 := by
  rw [Nat.card_congr coordinates]
  norm_num [Nat.card_prod, Nat.card_zmod]

def carry (i j : Fin 3) : ZMod 3 := if 3 ≤ i.val + j.val then 1 else 0

def binom (j : Fin 3) : ZMod 3 := if j = 2 then 1 else 0

def digit (j : Fin 3) : ZMod 3 := if j = 0 then 0 else if j = 1 then 1 else 2

def product (x y : G.{u}) : G.{u} :=
  ⟨x.i + y.i, x.a + y.a, x.b + digit y.i * x.a + y.b,
    x.c + carry x.i y.i + y.c,
    x.d + digit y.i * x.b + binom y.i * x.a + y.d,
    x.e + digit y.i * x.d + binom y.i * x.b + 2 * carry x.i y.i * x.a + y.e +
      2 * (x.c + carry x.i y.i) * y.a⟩

def unit : G.{u} := ⟨0, 0, 0, 0, 0, 0⟩

def inverse (x : G.{u}) : G.{u} :=
  let j := -x.i
  let c := x.c + carry x.i j
  ⟨j, -x.a, -(x.b + digit j * x.a), -c,
    -(x.d + digit j * x.b + binom j * x.a),
    -(x.e + digit j * x.d + binom j * x.b + 2 * carry x.i j * x.a - 2 * c * x.a)⟩

set_option maxHeartbeats 4000000 in
theorem product_assoc (x y z : G.{u}) : product (product x y) z = product x (product y z) := by
  obtain ⟨i,a,b,c,d,e⟩ := x
  obtain ⟨j,A,B,C,D,E⟩ := y
  obtain ⟨k,u,v,w,s,t⟩ := z
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [product, digit, carry, binom] <;>
    (repeat' first | apply And.intro | exact True.intro) <;>
    ring_nf <;>
    try simp [show (3 : ZMod 3) = 0 by decide, show (4 : ZMod 3) = 1 by decide,
      show (6 : ZMod 3) = 0 by decide, show (8 : ZMod 3) = 2 by decide]

theorem product_unit (x : G.{u}) : product x unit = x := by
  obtain ⟨i,a,b,c,d,e⟩ := x
  fin_cases i <;> simp [product, unit, digit, carry, binom]

theorem product_inverse (x : G.{u}) : product x (inverse x) = unit := by
  obtain ⟨i,a,b,c,d,e⟩ := x
  fin_cases i <;> simp [product, inverse, unit, digit, carry, binom]

instance : Group G.{u} := by
  letI : Mul G.{u} := ⟨product⟩
  letI : One G.{u} := ⟨unit⟩
  letI : Inv G.{u} := ⟨inverse⟩
  exact Group.ofRightAxioms product_assoc product_unit product_inverse

theorem mul_def (x y : G.{u}) : x * y = product x y := rfl
theorem one_def : (1 : G.{u}) = unit := rfl

def f1 : G.{u} := ⟨1, 0, 0, 0, 0, 0⟩
def f2 : G.{u} := ⟨0, 1, 0, 0, 0, 0⟩
def f3 : G.{u} := ⟨0, 0, 1, 0, 0, 0⟩
def f4 : G.{u} := ⟨0, 0, 0, 1, 0, 0⟩
def f5 : G.{u} := ⟨0, 0, 0, 0, 1, 0⟩
def f6 : G.{u} := ⟨0, 0, 0, 0, 0, 1⟩

def bracket (x y : G.{u}) : G.{u} :=
  let u := product x y
  let v := product y x
  let b := u.b - v.b
  let d := u.d - v.d - digit v.i * b
  ⟨0, 0, b, 0, d, u.e - v.e - digit v.i * d - binom v.i * b⟩

theorem comm_def (x y : G.{u}) : ⁅x, y⁆ = bracket x y := by
  apply mul_right_cancel (b := y * x)
  rw [commutatorElement_def]
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  change product x y = product (bracket x y) (product y x)
  obtain ⟨i,a,b,c,d,e⟩ := x
  obtain ⟨j,A,B,C,D,E⟩ := y
  fin_cases i <;> fin_cases j <;>
    simp [product, bracket, digit, binom, carry] <;>
    (repeat' first | apply And.intro | exact True.intro) <;> ring

theorem cube_first (x : G.{u}) : (x ^ 3).i = 0 ∧ (x ^ 3).a = 0 ∧ (x ^ 3).b = 0 := by
  obtain ⟨i,a,b,c,d,e⟩ := x
  fin_cases i <;>
    simp [pow_succ, one_def, mul_def, product, digit, binom, carry, unit] <;>
    (repeat' first | apply And.intro | exact True.intro) <;> ring_nf <;>
    try simp [show (3 : ZMod 3) = 0 by decide, show (6 : ZMod 3) = 0 by decide]

theorem cube_of_first_zero (x : G.{u}) (hi : x.i = 0) : x ^ 3 = 1 := by
  obtain ⟨i,a,b,c,d,e⟩ := x
  change i = 0 at hi
  subst i
  simp [pow_succ, one_def, mul_def, product, digit, binom, carry, unit] <;>
    (repeat' first | apply And.intro | exact True.intro) <;> ring_nf <;>
    try simp [show (3 : ZMod 3) = 0 by decide, show (6 : ZMod 3) = 0 by decide]

theorem inv_def (x : G.{u}) : x⁻¹ = inverse x := rfl

open Subgroup

def D : Subgroup G.{u} where
  carrier := {x | x.i = 0 ∧ x.a = 0 ∧ x.c = 0}
  one_mem' := by decide
  mul_mem' := by
    intro x y hx hy
    obtain ⟨i,a,b,c,d,e⟩ := x
    obtain ⟨j,A,B,C,D,E⟩ := y
    change i = 0 ∧ a = 0 ∧ c = 0 at hx
    change j = 0 ∧ A = 0 ∧ C = 0 at hy
    obtain ⟨rfl,rfl,rfl⟩ := hx
    obtain ⟨rfl,rfl,rfl⟩ := hy
    change (product ⟨0,0,b,0,d,e⟩ ⟨0,0,B,0,D,E⟩).i = 0 ∧ (product ⟨0,0,b,0,d,e⟩ ⟨0,0,B,0,D,E⟩).a = 0 ∧ (product ⟨0,0,b,0,d,e⟩ ⟨0,0,B,0,D,E⟩).c = 0
    simp [product, digit, binom, carry]
  inv_mem' := by
    intro x hx
    obtain ⟨i,a,b,c,d,e⟩ := x
    change i = 0 ∧ a = 0 ∧ c = 0 at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    change (inverse ⟨0,0,b,0,d,e⟩).i = 0 ∧ (inverse ⟨0,0,b,0,d,e⟩).a = 0 ∧ (inverse ⟨0,0,b,0,d,e⟩).c = 0
    simp [inverse, digit, binom, carry]

def L : Subgroup G.{u} where
  carrier := {x | x.i = 0 ∧ x.a = 0 ∧ x.b = 0 ∧ x.c = 0}
  one_mem' := by decide
  mul_mem' := by
    intro x y hx hy
    obtain ⟨i,a,b,c,d,e⟩ := x
    obtain ⟨j,A,B,C,D,E⟩ := y
    change i = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 at hx
    change j = 0 ∧ A = 0 ∧ B = 0 ∧ C = 0 at hy
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hx
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hy
    change (product ⟨0,0,0,0,d,e⟩ ⟨0,0,0,0,D,E⟩).i = 0 ∧ (product ⟨0,0,0,0,d,e⟩ ⟨0,0,0,0,D,E⟩).a = 0 ∧ (product ⟨0,0,0,0,d,e⟩ ⟨0,0,0,0,D,E⟩).b = 0 ∧ (product ⟨0,0,0,0,d,e⟩ ⟨0,0,0,0,D,E⟩).c = 0
    simp [product, digit, binom, carry]
  inv_mem' := by
    intro x hx
    obtain ⟨i,a,b,c,d,e⟩ := x
    change i = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 at hx
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hx
    change (inverse ⟨0,0,0,0,d,e⟩).i = 0 ∧ (inverse ⟨0,0,0,0,d,e⟩).a = 0 ∧ (inverse ⟨0,0,0,0,d,e⟩).b = 0 ∧ (inverse ⟨0,0,0,0,d,e⟩).c = 0
    simp [inverse, digit, binom, carry]

def Z : Subgroup G.{u} where
  carrier := {x | x.i = 0 ∧ x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0}
  one_mem' := by decide
  mul_mem' := by
    intro x y hx hy
    obtain ⟨i,a,b,c,d,e⟩ := x
    obtain ⟨j,A,B,C,D,E⟩ := y
    change i = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 at hx
    change j = 0 ∧ A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 at hy
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hx
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hy
    change (product ⟨0,0,0,0,0,e⟩ ⟨0,0,0,0,0,E⟩).i = 0 ∧ (product ⟨0,0,0,0,0,e⟩ ⟨0,0,0,0,0,E⟩).a = 0 ∧ (product ⟨0,0,0,0,0,e⟩ ⟨0,0,0,0,0,E⟩).b = 0 ∧ (product ⟨0,0,0,0,0,e⟩ ⟨0,0,0,0,0,E⟩).c = 0 ∧ (product ⟨0,0,0,0,0,e⟩ ⟨0,0,0,0,0,E⟩).d = 0
    simp [product, digit, binom, carry]
  inv_mem' := by
    intro x hx
    obtain ⟨i,a,b,c,d,e⟩ := x
    change i = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 at hx
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hx
    change (inverse ⟨0,0,0,0,0,e⟩).i = 0 ∧ (inverse ⟨0,0,0,0,0,e⟩).a = 0 ∧ (inverse ⟨0,0,0,0,0,e⟩).b = 0 ∧ (inverse ⟨0,0,0,0,0,e⟩).c = 0 ∧ (inverse ⟨0,0,0,0,0,e⟩).d = 0
    simp [inverse, digit, binom, carry]

def F : Subgroup G.{u} where
  carrier := {x | x.i = 0 ∧ x.a = 0}
  one_mem' := by decide
  mul_mem' := by
    intro x y hx hy
    obtain ⟨i,a,b,c,d,e⟩ := x
    obtain ⟨j,A,B,C,D,E⟩ := y
    change i = 0 ∧ a = 0 at hx
    change j = 0 ∧ A = 0 at hy
    obtain ⟨rfl,rfl⟩ := hx
    obtain ⟨rfl,rfl⟩ := hy
    change (product ⟨0,0,b,c,d,e⟩ ⟨0,0,B,C,D,E⟩).i = 0 ∧ (product ⟨0,0,b,c,d,e⟩ ⟨0,0,B,C,D,E⟩).a = 0
    simp [product, digit, binom, carry]
  inv_mem' := by
    intro x hx
    obtain ⟨i,a,b,c,d,e⟩ := x
    change i = 0 ∧ a = 0 at hx
    obtain ⟨rfl,rfl⟩ := hx
    change (inverse ⟨0,0,b,c,d,e⟩).i = 0 ∧ (inverse ⟨0,0,b,c,d,e⟩).a = 0
    simp [inverse, digit, binom, carry]

def U : Subgroup G.{u} where
  carrier := {x | x.i = 0 ∧ x.a = 0 ∧ x.b = 0}
  one_mem' := by decide
  mul_mem' := by
    intro x y hx hy
    obtain ⟨i,a,b,c,d,e⟩ := x
    obtain ⟨j,A,B,C,D,E⟩ := y
    change i = 0 ∧ a = 0 ∧ b = 0 at hx
    change j = 0 ∧ A = 0 ∧ B = 0 at hy
    obtain ⟨rfl,rfl,rfl⟩ := hx
    obtain ⟨rfl,rfl,rfl⟩ := hy
    change (product ⟨0,0,0,c,d,e⟩ ⟨0,0,0,C,D,E⟩).i = 0 ∧ (product ⟨0,0,0,c,d,e⟩ ⟨0,0,0,C,D,E⟩).a = 0 ∧ (product ⟨0,0,0,c,d,e⟩ ⟨0,0,0,C,D,E⟩).b = 0
    simp [product, digit, binom, carry]
  inv_mem' := by
    intro x hx
    obtain ⟨i,a,b,c,d,e⟩ := x
    change i = 0 ∧ a = 0 ∧ b = 0 at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    change (inverse ⟨0,0,0,c,d,e⟩).i = 0 ∧ (inverse ⟨0,0,0,c,d,e⟩).a = 0 ∧ (inverse ⟨0,0,0,c,d,e⟩).b = 0
    simp [inverse, digit, binom, carry]

theorem comm_D (x y : G.{u}) : ⁅x,y⁆ ∈ D := by
  rw [comm_def]
  exact ⟨rfl, rfl, rfl⟩

theorem comm_L (x y : G.{u}) (hx : x ∈ D) : ⁅x,y⁆ ∈ L := by
  rw [comm_def]
  obtain ⟨i,a,b,c,d,e⟩ := x
  change i = 0 ∧ a = 0 ∧ c = 0 at hx
  obtain ⟨rfl,rfl,rfl⟩ := hx
  obtain ⟨j,A,B,C,D,E⟩ := y
  fin_cases j <;> simp [bracket, product, digit, binom, carry, L] <;> ring

theorem comm_Z (x y : G.{u}) (hx : x ∈ U) : ⁅x,y⁆ ∈ Z := by
  rw [comm_def]
  obtain ⟨i,a,b,c,d,e⟩ := x
  change i = 0 ∧ a = 0 ∧ b = 0 at hx
  obtain ⟨rfl,rfl,rfl⟩ := hx
  obtain ⟨j,A,B,C,D,E⟩ := y
  fin_cases j <;> simp [bracket, product, digit, binom, carry, Z] <;> ring

theorem Z_comm (x y : G.{u}) (hx : x ∈ Z) : x * y = y * x := by
  obtain ⟨i,a,b,c,d,e⟩ := x
  change i = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 at hx
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hx
  obtain ⟨j,A,B,C,D,E⟩ := y
  fin_cases j <;> simp [mul_def, product, digit, binom, carry, add_comm]

theorem L_le_U : L ≤ U := fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩

theorem derived_le : commutator G.{u} ≤ D :=
  Subgroup.commutator_le.mpr fun x _ y _ => comm_D x y

theorem lower_two : (⊤ : Subgroup G.{u}).lowerCentralSeries 2 ≤ L :=
  Subgroup.commutator_le.mpr fun x hx y _ => comm_L x y (derived_le hx)

theorem lower_three : (⊤ : Subgroup G.{u}).lowerCentralSeries 3 ≤ Z :=
  Subgroup.commutator_le.mpr fun x hx y _ => comm_Z x y (L_le_U (lower_two hx))

theorem lower_four : (⊤ : Subgroup G.{u}).lowerCentralSeries 4 = ⊥ := by
  apply le_antisymm _ bot_le
  exact Subgroup.commutator_le.mpr fun x hx y _ =>
    Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (Z_comm x y (lower_three hx)))

theorem class_eq : Group.nilpotencyClass G.{u} = 4 := by
  haveI : Group.IsNilpotent G.{u} := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨4, lower_four⟩
  have hle := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp lower_four
  have hn : ¬ Group.nilpotencyClass G.{u} ≤ 3 := by
    intro h
    have he := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h
    have hm : ⁅⁅⁅f2.{u},f1.{u}⁆,f1.{u}⁆,f1.{u}⁆ ∈ (⊤ : Subgroup G.{u}).lowerCentralSeries 3 :=
      commutator_mem_commutator
        (commutator_mem_commutator
          (commutator_mem_commutator (mem_top f2.{u}) (mem_top f1.{u})) (mem_top f1.{u})) (mem_top f1.{u})
    rw [he, mem_bot] at hm
    exact (by decide : ⁅⁅⁅f2.{u},f1.{u}⁆,f1.{u}⁆,f1.{u}⁆ ≠ 1) hm
  omega

theorem not_regular : ¬ OMA.S_mo_165301.HallRegularAt 3 G.{u} := by
  intro h
  obtain ⟨c, hc, he⟩ := h f1.{u} f2.{u}
  have hD : c ∈ D := derived_le (commutator_mono le_top le_top hc)
  rw [cube_of_first_zero c hD.1, mul_one] at he
  exact (by decide : f1.{u} ^ 3 * f2.{u} ^ 3 ≠ (f1.{u} * f2.{u}) ^ 3) he

theorem not_powerful : ¬ OMA.S_mo_165301.PowerfulAtOddPrime 3 G.{u} := by
  intro h
  have hU : closure (Set.range fun g : G.{u} => g ^ 3) ≤ U :=
    (Subgroup.closure_le U).mpr (by rintro _ ⟨g,rfl⟩; exact cube_first g)
  have hm : ⁅f2.{u},f1.{u}⁆ ∈ commutator G.{u} := commutator_mem_commutator (mem_top f2.{u}) (mem_top f1.{u})
  have hu := hU (h hm)
  exact (by decide : (⁅f2.{u},f1.{u}⁆ : G.{u}).b ≠ 0) hu.2.2

theorem U_le_upper_two : U ≤ Subgroup.upperCentralSeries G.{u} 2 := by
  intro x hx
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  rw [Subgroup.upperCentralSeries_one, mem_center_iff]
  intro z
  exact (Z_comm _ z (comm_Z x y hx)).symm

theorem rejects_conclusion :
    ¬ closure {g : G.{u} | g ∈ Subgroup.upperCentralSeries G.{u} 2 ∧ g ^ 3 = 1} ≤
        (⊤ : Subgroup G.{u}).lowerCentralSeries 2 := by
  intro h
  have hf : f4.{u} ∈ Subgroup.upperCentralSeries G.{u} 2 := U_le_upper_two (show f4.{u} ∈ U from ⟨rfl,rfl,rfl⟩)
  have hm := lower_two (h (subset_closure (show f4.{u} ∈ {g : G.{u} |
      g ∈ Subgroup.upperCentralSeries G.{u} 2 ∧ g ^ 3 = 1} from ⟨hf, by decide⟩)))
  exact (by decide : f4.{u}.c ≠ 0) hm.2.2.2

theorem upper_two_eq : Subgroup.upperCentralSeries G.{u} 2 = U := by
  refine le_antisymm (fun x hx => ?_) U_le_upper_two
  have h (y : G.{u}) : ⁅x,y⁆ ∈ center G.{u} := by
    rw [← Subgroup.upperCentralSeries_one]
    exact Subgroup.mem_upperCentralSeries_succ_iff.mp hx y
  have center_b (z : G.{u}) (hz : z ∈ center G.{u}) : z.b = 0 := by
    have he := congrArg G.d (mem_center_iff.mp hz f1.{u})
    have ha := congrArg G.b (mem_center_iff.mp hz f1.{u})
    obtain ⟨i,a,b,c,d,e⟩ := z
    fin_cases i <;> simp [mul_def, f1, product, digit, binom, carry] at ha he ⊢ <;>
      exact he
  have center_d (z : G.{u}) (hz : z ∈ center G.{u}) : z.d = 0 := by
    have hb := center_b z hz
    have he := congrArg G.e (mem_center_iff.mp hz f1.{u})
    obtain ⟨i,a,b,c,d,e⟩ := z
    change b = 0 at hb
    subst b
    fin_cases i <;> simpa [mul_def, f1, product, digit, binom, carry] using he
  have hi := center_b _ (h f2.{u})
  have ha := center_b _ (h f1.{u})
  have hb := center_d _ (h f1.{u})
  rw [comm_def] at hi ha hb
  obtain ⟨i,a,b,c,d,e⟩ := x
  have hi' : i = 0 := by
    fin_cases i
    · rfl
    · exact False.elim ((by decide : (-1 : ZMod 3) ≠ 0)
        (by simpa [bracket, product, f2, digit, binom, carry] using hi))
    · exact False.elim ((by decide : (-2 : ZMod 3) ≠ 0)
        (by simpa [bracket, product, f2, digit, binom, carry] using hi))
  subst i
  have ha' : a = 0 := by simpa [bracket, product, f1, digit, binom, carry] using ha
  subst a
  have hb' : b = 0 := by simpa [bracket, product, f1, digit, binom, carry] using hb
  exact ⟨rfl,rfl,hb'⟩

theorem center_eq : center G.{u} = Z := by
  apply le_antisymm _ (fun x hx => mem_center_iff.mpr fun y => (Z_comm x y hx).symm)
  intro x hx
  have hu : x ∈ U := by
    rw [← upper_two_eq]
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hx y).symm]
    exact one_mem _
  obtain ⟨i,a,b,c,d,e⟩ := x
  change i = 0 ∧ a = 0 ∧ b = 0 at hu
  obtain ⟨rfl,rfl,rfl⟩ := hu
  have hc := congrArg G.e (mem_center_iff.mp hx f2.{u})
  have hd := congrArg G.e (mem_center_iff.mp hx f1.{u})
  simp [mul_def, product, f1, f2, digit, binom, carry] at hc hd
  exact ⟨rfl,rfl,rfl,hc.resolve_left (by decide),hd⟩

def projectUpper : U.{u} →* (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) where
  toFun x := (Multiplicative.ofAdd x.val.c, Multiplicative.ofAdd x.val.d)
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨⟨i,a,b,c,d,e⟩, hx⟩ := x
    obtain ⟨⟨j,A,B,C,D,E⟩, hy⟩ := y
    change i = 0 ∧ a = 0 ∧ b = 0 at hx
    change j = 0 ∧ A = 0 ∧ B = 0 at hy
    obtain ⟨rfl,rfl,rfl⟩ := hx
    obtain ⟨rfl,rfl,rfl⟩ := hy
    apply Prod.ext
    · change (product.{u} ⟨0,0,0,c,d,e⟩ ⟨0,0,0,C,D,E⟩).c = c + C
      simp [product, carry]
    · change (product.{u} ⟨0,0,0,c,d,e⟩ ⟨0,0,0,C,D,E⟩).d = d + D
      simp [product, digit, binom]

theorem upper_quotient :
    Nonempty (((Subgroup.upperCentralSeries G.{u} 2).map (QuotientGroup.mk' (center G.{u}))) ≃*
      (Multiplicative (ZMod 3) × Multiplicative (ZMod 3))) := by
  rw [upper_two_eq]
  let q := (QuotientGroup.mk' (center G.{u})).comp U.subtype
  have hk : q.ker = projectUpper.ker := by
    ext x
    have hx : x.val.i = 0 ∧ x.val.a = 0 ∧ x.val.b = 0 := x.property
    change QuotientGroup.mk' (center G.{u}) x.val = 1 ↔ projectUpper x = 1
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk', center_eq]
    change (_ ∧ _ ∧ _ ∧ x.val.c = 0 ∧ x.val.d = 0) ↔ projectUpper x = 1
    change (_ ∧ _ ∧ _ ∧ x.val.c = 0 ∧ x.val.d = 0) ↔ (x.val.c, x.val.d) = (0,0)
    simp [hx, Prod.ext_iff]
  have hs : Function.Surjective projectUpper := by
    rintro ⟨c,d⟩
    exact ⟨⟨⟨0,0,0,c.toAdd,d.toAdd,0⟩,rfl,rfl,rfl⟩,rfl⟩
  have hr : q.range = U.map (QuotientGroup.mk' (center G.{u})) := by
    simp only [q, MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← hr]
  exact ⟨(QuotientGroup.quotientKerEquivRange q).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective projectUpper hs))⟩

theorem coordinate_powers (j : Fin 3) :
    f1.{u} ^ j.val = ⟨j,0,0,0,0,0⟩ ∧
    f2.{u} ^ j.val = ⟨0,j,0,0,0,0⟩ ∧
    f3.{u} ^ j.val = ⟨0,0,j,0,0,0⟩ ∧
    f4.{u} ^ j.val = ⟨0,0,0,j,0,0⟩ ∧
    f5.{u} ^ j.val = ⟨0,0,0,0,j,0⟩ ∧
    f6.{u} ^ j.val = ⟨0,0,0,0,0,j⟩ := by
  fin_cases j <;> decide

theorem normal_form (x : G.{u}) :
    f1.{u} ^ x.i.val * f2.{u} ^ x.a.val * f3.{u} ^ x.b.val * f4.{u} ^ x.c.val *
      f5.{u} ^ x.d.val * f6.{u} ^ x.e.val = x := by
  obtain ⟨i,a,b,c,d,e⟩ := x
  have h2 : f2.{u} ^ a.val = ⟨0,a,0,0,0,0⟩ := (coordinate_powers a).2.1
  have h3 : f3.{u} ^ b.val = ⟨0,0,b,0,0,0⟩ := (coordinate_powers b).2.2.1
  have h4 : f4.{u} ^ c.val = ⟨0,0,0,c,0,0⟩ := (coordinate_powers c).2.2.2.1
  have h5 : f5.{u} ^ d.val = ⟨0,0,0,0,d,0⟩ := (coordinate_powers d).2.2.2.2.1
  have h6 : f6.{u} ^ e.val = ⟨0,0,0,0,0,e⟩ := (coordinate_powers e).2.2.2.2.2
  change f1.{u} ^ i.val * f2.{u} ^ a.val * f3.{u} ^ b.val * f4.{u} ^ c.val *
    f5.{u} ^ d.val * f6.{u} ^ e.val = _
  rw [(coordinate_powers i).1, h2, h3, h4, h5, h6]
  fin_cases i <;> simp [mul_def, product, carry, digit, binom]

theorem rank_eq : Group.rank G.{u} = 2 := by
  let s : Finset G.{u} := {f1.{u},f2.{u}}
  let K := closure (s : Set G.{u})
  have h1 : f1.{u} ∈ K := subset_closure (by simp [s])
  have h2 : f2.{u} ∈ K := subset_closure (by simp [s])
  have cm (x y : G.{u}) (hx : x ∈ K) (hy : y ∈ K) : ⁅x,y⁆ ∈ K :=
    K.commutator_le_self (commutator_mem_commutator hx hy)
  have h4 : f4.{u} ∈ K := (by decide : f1.{u} ^ 3 = f4.{u}) ▸ K.pow_mem h1 3
  have t := cm f2.{u} f1.{u} h2 h1
  have u := cm _ f1.{u} t h1
  have v := cm _ f1.{u} u h1
  have h6 : f6.{u} ∈ K := (by decide : ⁅⁅⁅f2.{u},f1.{u}⁆,f1.{u}⁆,f1.{u}⁆ = f6.{u}) ▸ v
  have h5 : f5.{u} ∈ K := (by decide : ⁅⁅f2.{u},f1.{u}⁆,f1.{u}⁆ * f6.{u}⁻¹ = f5.{u}) ▸ K.mul_mem u (K.inv_mem h6)
  have h3 : f3.{u} ∈ K := (by decide : ⁅f2.{u},f1.{u}⁆ * f5.{u} * f6.{u}⁻¹ = f3.{u}) ▸
    K.mul_mem (K.mul_mem t h5) (K.inv_mem h6)
  have full : K = ⊤ := by
    apply top_unique
    intro x _
    rw [← normal_form x]
    exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.pow_mem h1 _) (K.pow_mem h2 _))
      (K.pow_mem h3 _)) (K.pow_mem h4 _)) (K.pow_mem h5 _)) (K.pow_mem h6 _)
  have hle := Group.rank_le full
  have hs : s.card = 2 := by decide
  rw [hs] at hle
  have hn : Group.rank G.{u} ≠ 0 := by
    intro h
    exact (by decide : f1.{u} ≠ f2.{u}) ((Group.rank_eq_zero_iff.mp h).allEq f1.{u} f2.{u})
  have hn' : Group.rank G.{u} ≠ 1 := by
    intro h
    obtain ⟨S,hS,hgen⟩ := Group.rank_spec G.{u}
    rw [h, Finset.card_eq_one] at hS
    obtain ⟨g,rfl⟩ := hS
    letI hc : IsCyclic G.{u} := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, by
      rw [zpowers_eq_closure]
      simpa using hgen⟩
    exact (by decide : f1.{u} * f2.{u} ≠ f2.{u} * f1.{u}) (IsMulCommutative.is_comm.comm f1.{u} f2.{u})
  omega

theorem F_comm (x y : G.{u}) (hx : x ∈ F) (hy : y ∈ F) : x * y = y * x := by
  obtain ⟨i,a,b,c,d,e⟩ := x
  obtain ⟨j,A,B,C,D,E⟩ := y
  change i = 0 ∧ a = 0 at hx
  change j = 0 ∧ A = 0 at hy
  obtain ⟨rfl,rfl⟩ := hx
  obtain ⟨rfl,rfl⟩ := hy
  simp [mul_def, product, carry, digit, binom, add_comm]

theorem F_centralizer : centralizer (F : Set G.{u}) = F := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [mem_centralizer_iff] at hx
    have hd := congrArg G.d (hx f3.{u} (show f3.{u} ∈ F from ⟨rfl,rfl⟩))
    have he := congrArg G.e (hx f4.{u} (show f4.{u} ∈ F from ⟨rfl,rfl⟩))
    obtain ⟨i,a,b,c,d,e⟩ := x
    have hi : i = 0 := by
      fin_cases i
      · rfl
      · exact False.elim ((by decide : (1 : ZMod 3) ≠ 0)
          (by simpa [mul_def, product, f3, carry, digit, binom] using hd))
      · exact False.elim ((by decide : (2 : ZMod 3) ≠ 0)
          (by simpa [mul_def, product, f3, carry, digit, binom] using hd))
    subst i
    refine ⟨rfl, ?_⟩
    have hz : (2 : ZMod 3) * a = 0 := by
      simpa [mul_def, product, f4, carry, digit, binom] using he
    exact (mul_eq_zero.mp hz).resolve_left (by decide)
  · exact mem_centralizer_iff.mpr fun y hy => F_comm y x hy hx

def firstCoordinate : G.{u} →* Multiplicative (ZMod 3) where
  toFun x := Multiplicative.ofAdd x.i
  map_one' := rfl
  map_mul' _ _ := rfl

def secondCoordinate : G.{u} →* Multiplicative (ZMod 3) where
  toFun x := Multiplicative.ofAdd x.a
  map_one' := rfl
  map_mul' _ _ := rfl

theorem frattini_le_F : frattini G.{u} ≤ F := by
  haveI : Fact (Nat.card (Multiplicative (ZMod 3))).Prime := ⟨by
    change (Nat.card (ZMod 3)).Prime
    rw [Nat.card_zmod]
    exact Nat.prime_three⟩
  have hb : IsCoatom (⊥ : Subgroup (Multiplicative (ZMod 3))) := by
    refine ⟨bot_ne_top, fun K hK => ?_⟩
    exact K.eq_bot_or_eq_top_of_prime_card.resolve_left (ne_of_gt hK)
  have hi : Function.Surjective firstCoordinate :=
    fun z => ⟨⟨z.toAdd,0,0,0,0,0⟩, rfl⟩
  have ha : Function.Surjective secondCoordinate :=
    fun z => ⟨⟨0,z.toAdd,0,0,0,0⟩, rfl⟩
  intro x hx
  have hxi := frattini_le_coatom (isCoatom_comap_of_surjective hi hb) hx
  have hxa := frattini_le_coatom (isCoatom_comap_of_surjective ha hb) hx
  change firstCoordinate x ∈ (⊥ : Subgroup (Multiplicative (ZMod 3))) at hxi
  change secondCoordinate x ∈ (⊥ : Subgroup (Multiplicative (ZMod 3))) at hxa
  exact ⟨Subgroup.mem_bot.mp hxi, Subgroup.mem_bot.mp hxa⟩

theorem F_le_maximal (M : Subgroup G.{u}) (hM : IsCoatom M) : F ≤ M := by
  letI : Group.IsNilpotent G.{u} := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨4, lower_four⟩
  letI : M.Normal := NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  let q := QuotientGroup.mk' M
  have qsurj : Function.Surjective q := QuotientGroup.mk'_surjective M
  have qker : q.ker = M := QuotientGroup.ker_mk' M
  haveI : Nontrivial (G.{u} ⧸ M) := not_subsingleton_iff_nontrivial.mp fun h =>
    hM.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h)
  letI : IsSimpleGroup (G.{u} ⧸ M) := by
    constructor
    intro N _
    have hl : M ≤ N.comap q := (le_of_eq qker.symm).trans (N.ker_le_comap q)
    rcases eq_or_lt_of_le hl with he | ht
    · left
      apply comap_injective qsurj
      rw [← he]
      ext x
      exact (QuotientGroup.eq_one_iff x).symm.trans Subgroup.mem_bot.symm
    · right
      apply comap_injective qsurj
      rw [comap_top]
      exact hM.2 _ ht
  have hprime : (Nat.card (G.{u} ⧸ M)).Prime := IsSimpleGroup.prime_card
  have hdvd := Subgroup.card_quotient_dvd_card M
  rw [card] at hdvd
  have hcard := Nat.prime_eq_prime_of_dvd_pow hprime Nat.prime_three hdvd
  have hcomm (x y : G.{u}) : ⁅x,y⁆ ∈ M := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅x,y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have h4 : f4.{u} ∈ M := by
    rw [← (show f1.{u} ^ 3 = f4.{u} by decide)]
    apply (QuotientGroup.eq_one_iff _).mp
    change q (f1.{u} ^ 3) = 1
    rw [map_pow, ← hcard]
    exact pow_card_eq_one'
  have h6 : f6.{u} ∈ M := (by decide : ⁅⁅⁅f2.{u},f1.{u}⁆,f1.{u}⁆,f1.{u}⁆ = f6.{u}) ▸ hcomm _ _
  have h5 : f5.{u} ∈ M := (by decide : ⁅⁅f2.{u},f1.{u}⁆,f1.{u}⁆ * f6.{u}⁻¹ = f5.{u}) ▸
    M.mul_mem (hcomm _ _) (M.inv_mem h6)
  have h3 : f3.{u} ∈ M := (by decide : ⁅f2.{u},f1.{u}⁆ * f5.{u} * f6.{u}⁻¹ = f3.{u}) ▸
    M.mul_mem (M.mul_mem (hcomm _ _) h5) (M.inv_mem h6)
  intro x hx
  have hform := normal_form x
  have hx' : x.i = 0 ∧ x.a = 0 := hx
  rw [hx'.1, hx'.2] at hform
  simp at hform
  rw [← hform]
  exact M.mul_mem (M.mul_mem (M.mul_mem (M.pow_mem h3 _) (M.pow_mem h4 _))
    (M.pow_mem h5 _)) (M.pow_mem h6 _)

theorem frattini_eq : frattini G.{u} = F := by
  refine le_antisymm frattini_le_F ?_
  simp only [frattini, Order.radical, le_iInf_iff, Set.mem_ofPred_eq]
  exact F_le_maximal

theorem frattini_centralizer (he : frattini G.{u} = F) :
    centralizer (((center (frattini G.{u})).map (frattini G.{u}).subtype : Subgroup G.{u}) : Set G.{u}) =
      frattini G.{u} := by
  rw [he]
  have ht : center F = ⊤ := by
    apply top_unique
    exact fun x _ => mem_center_iff.mpr fun y =>
      Subtype.ext (F_comm y.val x.val y.property x.property)
  rw [ht, ← MonoidHom.range_eq_map, Subgroup.range_subtype, F_centralizer]

end Mo165301

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165301.main) := by
  intro h
  exact Mo165301.rejects_conclusion
    (h 3 6 (by decide) (by decide) Mo165301.G Mo165301.card Mo165301.rank_eq
      (by rw [Mo165301.class_eq]) Mo165301.not_regular Mo165301.not_powerful
      (Mo165301.frattini_centralizer Mo165301.frattini_eq) Mo165301.upper_quotient).1
