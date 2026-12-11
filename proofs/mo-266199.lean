import OMAStatements.S_mo_266199
import Mathlib

namespace OMA.H266199
open OMA.S_mo_266199

def qData : FieldData ℚ where
  zero := 0
  one := 1
  add x y := x + y
  neg x := -x
  mul x y := x * y
  inv x := x⁻¹
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  mul_inv := fun _ h => mul_inv_cancel₀ h
  one_ne_zero := one_ne_zero

variable {K : Type} (F : FieldData K)

theorem add_zero' (x : K) : F.add x F.zero = x := by rw [F.add_comm, F.zero_add]
theorem mul_one' (x : K) : F.mul x F.one = x := by rw [F.mul_comm, F.one_mul]
theorem right_distrib' (x y z : K) : F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]
theorem cancel' (m : K) (h : m = F.add m m) : m = F.zero := by
  have : F.add m (F.neg m) = F.add (F.add m m) (F.neg m) := by rw [← h]
  rw [F.add_assoc, F.add_neg, add_zero'] at this
  exact this.symm
theorem mul_zero' (x : K) : F.mul x F.zero = F.zero := by
  apply cancel'
  conv_lhs => rw [← F.zero_add F.zero]
  rw [F.left_distrib]
theorem zero_mul' (x : K) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm, mul_zero']

noncomputable def toCR : CommRing K where
  zero := F.zero
  one := F.one
  add := F.add
  neg := F.neg
  mul := F.mul
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := add_zero' F
  add_comm := F.add_comm
  neg_add_cancel := fun x => by
    show F.add (F.neg x) x = F.zero
    rw [F.add_comm, F.add_neg]
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := mul_one' F
  mul_comm := F.mul_comm
  left_distrib := F.left_distrib
  right_distrib := right_distrib' F
  zero_mul := zero_mul' F
  mul_zero := mul_zero' F
  nsmul := fun n x => nsmul F x n
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun n x => zsmul F x n
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem isField : letI := toCR F; IsField K := by
  let _ := toCR F
  exact ⟨⟨F.zero, F.one, fun h => F.one_ne_zero h.symm⟩, F.mul_comm,
    fun {x} hx => ⟨F.inv x, F.mul_inv x hx⟩⟩

noncomputable def toField : Field K := @IsField.toField K (toCR F).toRing (isField F)

section
variable [inst : Field K] (hF : inst = toField F)
include hF

theorem e_zero : F.zero = 0 := by subst hF; rfl
theorem e_one : F.one = 1 := by subst hF; rfl
theorem e_add (x y : K) : F.add x y = x + y := by subst hF; rfl
theorem e_mul (x y : K) : F.mul x y = x * y := by subst hF; rfl
theorem e_neg (x : K) : F.neg x = -x := by subst hF; rfl
theorem e_sub (x y : K) : F.sub x y = x - y := by
  rw [sub_eq_add_neg]; subst hF; rfl
theorem e_inv (x : K) (hx : x ≠ 0) : F.inv x = x⁻¹ := by
  symm; apply inv_eq_of_mul_eq_one_right
  rw [← e_mul F hF, ← e_one F hF]; exact F.mul_inv x (by rw [e_zero F hF]; exact hx)
theorem e_npow (x : K) (n : ℕ) : npow F x n = x ^ n := by
  induction n with
  | zero => simp [npow, e_one F hF]
  | succ n ih => rw [npow, ih, pow_succ', e_mul F hF]
theorem e_zpow (x : K) (hx : x ≠ 0) (n : ℤ) : zpow F x n = x ^ n := by
  cases n with
  | ofNat n => rw [zpow, e_npow F hF]; simp
  | negSucc n => rw [zpow, e_npow F hF, e_inv F hF x hx, zpow_negSucc, inv_pow]
theorem e_nsmul (x : K) (n : ℕ) : nsmul F x n = (n : K) * x := by
  induction n with
  | zero => simp [nsmul, e_zero F hF]
  | succ n ih => rw [nsmul, ih, e_add F hF]; push_cast; ring
theorem e_zsmul (x : K) (n : ℤ) : zsmul F x n = (n : K) * x := by
  cases n with
  | ofNat n => rw [zsmul, e_nsmul F hF]; simp
  | negSucc n => rw [zsmul, e_nsmul F hF, e_neg F hF, Int.cast_negSucc]; ring
end

theorem symSum_lin (f g : ℤ → K) (c d : K) (h : ∀ n, F.mul c (f n) = F.mul d (g n)) (N : ℕ) :
    F.mul c (symSum F f N) = F.mul d (symSum F g N) := by
  induction N with
  | zero => exact h 0
  | succ N ih => simp only [symSum, F.left_distrib, h, ih]

end OMA.H266199

open OMA.S_mo_266199 OMA.H266199 in
theorem OMA.solution : type_of% @OMA.S_mo_266199.main := by
  refine ⟨⟨ℚ, ⟨qData⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro K F r w zeta theta hr hw hz ht
    let inst : Field K := toField F
    have hF : inst = toField F := rfl
    dsimp only
    rw [e_zero F hF] at hr hw hz ht
    have key : ∀ n : ℤ, F.sub F.one (F.mul (F.mul w w) (zpow F (F.mul r r) n)) ≠ F.zero →
        F.mul (F.mul w (F.inv theta)) (zwegTerm F r (F.mul w w) zeta n) =
        F.mul (F.neg (F.mul (F.inv w) (F.inv theta)))
          (polTerm F r (F.inv (F.mul w w)) (F.neg (F.mul r zeta)) n) := by
      intro n hn
      have hrr : r * r ≠ 0 := mul_ne_zero hr hr
      have hww : w * w ≠ 0 := mul_ne_zero hw hw
      have hrz : -(r*zeta) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hr hz)
      have h1 : (-1 : K) ≠ 0 := by norm_num
      simp only [zwegTerm, polTerm, e_sub F hF, e_mul F hF, e_one F hF, e_neg F hF,
        e_zero F hF, e_zpow F hF _ hrr, e_zpow F hF _ hr, e_zpow F hF _ hz,
        e_zpow F hF _ h1, e_zpow F hF _ hrz, e_inv F hF _ hww, e_inv F hF _ hw,
        e_inv F hF _ ht] at hn ⊢
      have hE : (r * r) ^ n - (w * w)⁻¹ = -((w*w)⁻¹ * (1 - w * w * (r * r) ^ n)) := by
        field_simp; ring
      have hE0 : (r * r) ^ n - (w * w)⁻¹ ≠ 0 := by
        rw [hE]; exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hww) hn)
      rw [e_inv F hF _ hn, e_inv F hF _ hE0, hE]
      rw [mul_add, mul_one, zpow_add₀ hr, neg_eq_neg_one_mul (r * zeta), mul_zpow, mul_zpow]
      rw [mul_zpow] at hn ⊢
      field_simp
    refine ⟨key, ?_⟩
    intro N hall
    exact symSum_lin F _ _ _ _ (fun n => key n (hall n)) N
  · intro K G F op M hd hM g1 g2
    let inst : Field K := toField F
    have hF : inst = toField F := rfl
    have h1 := hd g1
    have h2 := hd g2
    rw [e_zero F hF] at h1 h2
    rw [hM]
    simp only [ratioChar, shadowVal, utMul, e_mul F hF, e_add F hF]
    rw [e_inv F hF _ (mul_ne_zero h1 h2), e_inv F hF _ h1, e_inv F hF _ h2]
    constructor
    · field_simp
    · field_simp
  · intro K F M κ θ κ' θ' hd hθ hact
    let inst : Field K := toField F
    have hF : inst = toField F := rfl
    simp only [utAct, Prod.mk.injEq] at hact
    obtain ⟨h1, h2⟩ := hact
    subst h1 h2
    simp only [ratioChar, shadowVal, e_mul F hF, e_add F hF, e_zero F hF] at hd hθ ⊢
    refine ⟨mul_ne_zero hd hθ, ?_⟩
    rw [e_inv F hF _ (mul_ne_zero hd hθ), e_inv F hF _ hd, e_inv F hF _ hθ]
    field_simp
  · intro K F M mu mu' R R' hd hmu
    let inst : Field K := toField F
    have hF : inst = toField F := rfl
    subst hmu
    rw [e_zero F hF] at hd
    simp only [ratioChar, shadowVal, utMul, utUnip, utDiag, e_mul F hF, e_add F hF,
      e_sub F hF, e_neg F hF, e_one F hF, e_zero F hF, UTMat.mk.injEq, e_inv F hF _ hd]
    have hdd : M.d * M.d⁻¹ = 1 := mul_inv_cancel₀ hd
    constructor
    · constructor <;> intro h <;> linear_combination h
    · constructor
      · intro h
        refine ⟨by ring, ?_, by ring⟩
        linear_combination M.d * h + (M.a * R - M.c) * hdd
      · rintro ⟨-, h, -⟩
        linear_combination M.d⁻¹ * h - R' * hdd
  · intro K F b0 hb
    let inst : Field K := toField F
    have hF : inst = toField F := rfl
    dsimp only
    constructor
    · rintro ⟨R, hinv, hs⟩
      have h := hs 0
      rw [hinv] at h
      simp only [utMul, utUnip, utDiag, UTMat.mk.injEq, e_mul F hF, e_add F hF,
        e_neg F hF, e_one F hF, e_zero F hF] at h
      apply hb
      rw [e_zero F hF]
      linear_combination h.2.1
    · intro n
      simp only [utMul, utUnip, utDiag, UTMat.mk.injEq, e_mul F hF, e_add F hF,
        e_neg F hF, e_one F hF, e_zero F hF, e_zsmul F hF]
      push_cast
      refine ⟨by ring, by ring, by ring⟩
