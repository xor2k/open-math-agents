import OMAStatements.S_mo_377107

open OMA.S_mo_377107

namespace OMA_mo_377107_helpers

theorem unit_ext {n : Nat} {a b : UnitMod n} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

theorem mul_comm (n : Nat) (a b : UnitMod n) : UnitMod.mul a b = UnitMod.mul b a := by
  apply unit_ext
  change (a.val * b.val) % n = (b.val * a.val) % n
  rw [Nat.mul_comm]

theorem mul_assoc (n : Nat) (a b c : UnitMod n) :
    UnitMod.mul (UnitMod.mul a b) c = UnitMod.mul a (UnitMod.mul b c) := by
  apply unit_ext
  change ((a.val * b.val) % n * c.val) % n = (a.val * ((b.val * c.val) % n)) % n
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem one_mul_and_mul_one (n : Nat) (hn : 1 < n) (a : UnitMod n) :
    UnitMod.mul (UnitMod.one hn) a = a ∧ UnitMod.mul a (UnitMod.one hn) = a := by
  constructor
  · apply unit_ext
    change (1 * a.val) % n = a.val
    rw [Nat.one_mul, Nat.mod_eq_of_lt a.lt]
  · apply unit_ext
    change (a.val * 1) % n = a.val
    rw [Nat.mul_one, Nat.mod_eq_of_lt a.lt]

theorem inj_hom_comm (n : Nat) (G : Type) (g : Grp G) (φ : G → UnitMod n)
    (hhom : ∀ x y, φ (g.mul x y) = UnitMod.mul (φ x) (φ y))
    (hinj : ∀ x y, φ x = φ y → x = y)
    (x y : G) : g.mul x y = g.mul y x := by
  apply hinj
  rw [hhom, hhom, mul_comm]

end OMA_mo_377107_helpers

theorem OMA.solution : type_of% @OMA.S_mo_377107.main :=
  ⟨OMA_mo_377107_helpers.mul_comm,
   OMA_mo_377107_helpers.mul_assoc,
   OMA_mo_377107_helpers.one_mul_and_mul_one,
   OMA_mo_377107_helpers.inj_hom_comm⟩
