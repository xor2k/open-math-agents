import OMAStatements.S_mo_290410
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290410.main) := by
  intro h
  let f : ℤ →+ ℤ :=
    { toFun := fun a => 2 * a
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  let g : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)
  have hf : Function.Injective f := by
    intro a b hab
    change 2 * a = 2 * b at hab
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hab
  have hg : Function.Surjective g := ZMod.intCast_surjective
  have hexact : ∀ b : ℤ, g b = 0 ↔ ∃ a : ℤ, f a = b := by
    intro b
    change (b : ZMod 2) = 0 ↔ ∃ a : ℤ, 2 * a = b
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun a => eq_comm
  have ht : ∀ (n : ℕ), n ≠ 0 → ∀ x : ℤ, n • x = 0 → x = 0 := by
    intro n hn x hx
    rw [Int.nsmul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left (Int.natCast_ne_zero.mpr hn)
  have hz : (2 : ℕ) • (1 : ZMod 2) = 0 := by decide
  exact (by decide : (1 : ZMod 2) ≠ 0)
    (h ℤ ℤ (ZMod 2) f g hf hg hexact ht ht 2 (by decide) 1 hz)
