import OMAStatements.S_mo_71029
import Mathlib.Tactic

namespace OMA.PuiseuxProof

open OMA.S_mo_71029
open AddMonoidAlgebra (single)

private abbrev E := ℚ × ℚ
private abbrev A (K : Type*) [Field K] := AddMonoidAlgebra K E

variable {K : Type*} [Field K]

private noncomputable def deriv (w : E →+ ℚ) (s : E) : A K →+ A K where
  toFun F := F.coeff.sum fun e c => single (e - s) ((w e : K) * c)
  map_zero' := by simp
  map_add' F G := by
    change (F.coeff + G.coeff).sum _ = _
    apply Finsupp.sum_add_index'
    · intro e
      simp
    · intro e a b
      rw [mul_add, AddMonoidAlgebra.single_add]

private def wx : E →+ ℚ where
  toFun := Prod.fst
  map_zero' := rfl
  map_add' _ _ := rfl

private def wy : E →+ ℚ where
  toFun := Prod.snd
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem dx (F : A K) : dX F = deriv wx (1, 0) F := by
  simp [dX, deriv, wx, Prod.sub_def]

private theorem dy (F : A K) : dY F = deriv wy (0, 1) F := by
  simp [dY, deriv, wy, Prod.sub_def]

private theorem deriv_single (w : E →+ ℚ) (s e : E) (c : K) :
    deriv w s (single e c) = single (e - s) ((w e : K) * c) := by
  change (Finsupp.single e c).sum (fun a b => (single (a - s) ((w a : K) * b) : A K)) = _
  rw [Finsupp.sum_single_index]
  simp

private theorem dx_single (p q : ℚ) (c : K) :
    dX (single (p, q) c) = single (p - 1, q) ((p : K) * c) := by
  rw [dx, deriv_single]
  simp [wx, Prod.sub_def]

private theorem dy_single (p q : ℚ) (c : K) :
    dY (single (p, q) c) = single (p, q - 1) ((q : K) * c) := by
  rw [dy, deriv_single]
  simp [wy, Prod.sub_def]

variable [CharZero K]

private theorem deriv_mul (w : E →+ ℚ) (s : E) (F G : A K) :
    deriv w s (F * G) = deriv w s F * G + F * deriv w s G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F H hF hH =>
    simp only [add_mul, map_add, hF, hH]
    abel
  | single e c =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add G H hG hH =>
      simp only [mul_add, map_add, hG, hH]
      abel
    | single f b =>
      simp only [AddMonoidAlgebra.single_mul_single, deriv_single, map_add, Rat.cast_add]
      rw [show e + f - s = (e - s) + f by abel,
        show e + (f - s) = (e - s) + f by abel, ← AddMonoidAlgebra.single_add]
      congr 1
      ring

private theorem dx_mul (F G : A K) : dX (F * G) = dX F * G + F * dX G := by
  simpa only [dx] using deriv_mul wx (1, 0) F G

private theorem dy_mul (F G : A K) : dY (F * G) = dY F * G + F * dY G := by
  simpa only [dy] using deriv_mul wy (0, 1) F G

omit [CharZero K] in
private theorem commute (F : A K) : dX (dY F) = dY (dX F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dx, dy]
  | add F G hF hG => simpa only [dx, dy, map_add] using congrArg₂ (· + ·) hF hG
  | single e c =>
    rcases e with ⟨p, q⟩
    simp only [dx_single, dy_single, mul_left_comm]

omit [CharZero K] in
private theorem deriv_res (w : E →+ ℚ) (s t : E) (h : w (t + s) = 0) (F : A K) :
    (deriv w s F).coeff t = 0 := by
  classical
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F G hF hG => simp [map_add, AddMonoidAlgebra.coeff_add, hF, hG]
  | single e c =>
    rw [deriv_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · rename_i he
      rw [sub_eq_iff_eq_add.mp he, h, Rat.cast_zero, zero_mul]
    · rfl

omit [CharZero K] in
private theorem dx_res (F : A K) : (dX F).coeff (-1, -1) = 0 := by
  rw [dx]
  apply deriv_res
  norm_num [wx, Prod.fst_add]

omit [CharZero K] in
private theorem dy_res (F : A K) : (dY F).coeff (-1, -1) = 0 := by
  rw [dy]
  apply deriv_res
  norm_num [wy, Prod.snd_add]

private theorem jac_div (F G : A K) : jac F G = dX (F * dY G) - dY (F * dX G) := by
  rw [dx_mul, dy_mul, commute G, jac]
  ring

omit [CharZero K] in
private theorem jac_shift (F G : A K) (c : K) : jac (F - single (0, 0) c) G = jac F G := by
  have hx : dX (F - single (0, 0) c) = dX F - dX (single (0, 0) c) := by
    simp only [dx, map_sub]
  have hy : dY (F - single (0, 0) c) = dY F - dY (single (0, 0) c) := by
    simp only [dy, map_sub]
  simp [jac, hx, hy, dx_single, dy_single]

private theorem jac_res (F G : A K) : (jac F G).coeff (-1, -1) = 0 := by
  rw [jac_div]
  change (dX (F * dY G)).coeff (-1, -1) - (dY (F * dX G)).coeff (-1, -1) = 0
  rw [dx_res, dy_res, sub_zero]

private theorem chain (F G P Q : A K) (hJ : jac F G = 1)
    (hX : dX Q = P * dX F) (hY : dY Q = P * dY F) :
    P * jac F G = dX (Q * dY G) - dY (Q * dX G) ∧ P.coeff (-1, -1) = 0 := by
  have h : P * jac F G = jac Q G := by
    simp only [jac, hX, hY]
    ring
  refine ⟨h.trans (jac_div Q G), ?_⟩
  rw [hJ, mul_one] at h
  rw [h, jac_res]

private theorem deriv_pow (w : E →+ ℚ) (s : E) (H : A K) (n : ℕ) :
    deriv w s (H ^ (n + 1)) = ((n + 1 : ℕ) : A K) * H ^ n * deriv w s H := by
  induction n with
  | zero => simp
  | succ n ih =>
    change deriv w s (H ^ ((n + 1) + 1)) =
      (((n + 1) + 1 : ℕ) : A K) * H ^ (n + 1) * deriv w s H
    rw [pow_succ H (n + 1), deriv_mul, ih, Nat.cast_succ, pow_succ H n]
    push_cast
    ring

private theorem power_res (F G : A K) (hJ : jac F G = 1) (c : K) (n : ℕ) :
    ((F - single (0, 0) c) ^ n).coeff (-1, -1) = 0 := by
  let H := F - single (0, 0) c
  let L : A K := single 0 (((n + 1 : ℕ) : K)⁻¹)
  let Q := L * H ^ (n + 1)
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hL : L * ((n + 1 : ℕ) : A K) = 1 := by
    dsimp only [L]
    rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.single_mul_single, add_zero, inv_mul_cancel₀ hn]
  have h (w : E →+ ℚ) (s : E) : deriv w s Q = H ^ n * deriv w s H := by
    have hz : deriv w s L = 0 := by simp [L, deriv_single]
    dsimp only [Q]
    rw [deriv_mul, hz, zero_mul, zero_add, deriv_pow, ← mul_assoc, ← mul_assoc, hL, one_mul]
  have hx : dX H = dX F := by
    simp [H, dx, map_sub, deriv_single, wx]
  have hy : dY H = dY F := by
    simp [H, dy, map_sub, deriv_single, wy]
  refine (chain F G (H ^ n) Q hJ ?_ ?_).2
  · rw [← hx, dx, dx]
    exact h wx (1, 0)
  · rw [← hy, dy, dy]
    exact h wy (0, 1)

omit [CharZero K] in
private theorem jac_single (p q r s : ℚ) (c b : K) :
    jac (single (p, q) c) (single (r, s) b) =
      single (p + r - 1, q + s - 1) (((p : K) * (s : K) - (q : K) * (r : K)) * c * b) := by
  simp only [jac, dx_single, dy_single, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk]
  rw [show p - 1 + r = p + r - 1 by abel, show q + (s - 1) = q + s - 1 by abel,
    show p + (r - 1) = p + r - 1 by abel, show q - 1 + s = q + s - 1 by abel,
    ← AddMonoidAlgebra.single_sub]
  congr 1
  ring

omit [CharZero K] in
private theorem jac_add_right (F G H : A K) : jac F (G + H) = jac F G + jac F H := by
  simp only [jac, dx, dy, map_add]
  ring

omit [CharZero K] in
private theorem diagonal (p : ℚ) (c : K) (G : A K) :
    (jac (single (p, p) c) G).coeff (0, 0) = 0 := by
  classical
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp [jac, dx, dy]
  | add G H hG hH => simp [jac_add_right, AddMonoidAlgebra.coeff_add, hG, hH]
  | single e b =>
    rcases e with ⟨r, s⟩
    rw [jac_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · rename_i he
      have hr := congrArg Prod.fst he
      have hs := congrArg Prod.snd he
      have hrs : r = s := by
        dsimp at hr hs
        linarith
      simp [hrs]
    · rfl

private theorem monomial (p q : ℚ) (c : K) (hc : c ≠ 0) :
    (∃ G : A K, jac (single (p, q) c) G = 1) ↔ p ≠ q := by
  constructor
  · rintro ⟨G, hG⟩ rfl
    have h := diagonal p c G
    rw [hG] at h
    change (1 : A K).coeff 0 = 0 at h
    exact one_ne_zero (by simpa only [AddMonoidAlgebra.coeff_one_zero] using h)
  · intro hpq
    have hne : ((p : K) - (q : K)) * c ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (fun h => hpq (Rat.cast_injective h))) hc
    refine ⟨single (1 - p, 1 - q) ((((p : K) - (q : K)) * c)⁻¹), ?_⟩
    rw [jac_single, AddMonoidAlgebra.one_def]
    have hdet : (p : K) * ((1 - q : ℚ) : K) - (q : K) * ((1 - p : ℚ) : K) =
        (p : K) - (q : K) := by
      push_cast
      ring
    rw [hdet, mul_inv_cancel₀ hne]
    congr 1
    change (p + (1 - p) - 1, q + (1 - q) - 1) = (0, 0)
    congr 1 <;> ring

private theorem rational (p q : ℚ) (h : (p, q) ≠ (0, 0)) :
    p ≠ q ↔ ∀ a : ℚ, (a * p, a * q) ≠ (-1, -1) := by
  constructor
  · intro hpq a ha
    have hp : a * p = -1 := congrArg Prod.fst ha
    have hq : a * q = -1 := congrArg Prod.snd ha
    have hn : a ≠ 0 := by
      rintro rfl
      norm_num at hp
    exact hpq (mul_left_cancel₀ hn (hp.trans hq.symm))
  · intro ha he
    subst q
    have hp : p ≠ 0 := by
      rintro rfl
      exact h rfl
    apply ha (-p⁻¹)
    simp [neg_mul, inv_mul_cancel₀ hp]

end OMA.PuiseuxProof

open OMA.S_mo_71029 OMA.PuiseuxProof in
theorem OMA.solution : type_of% @OMA.S_mo_71029.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ F G c
    refine ⟨dx_mul F G, dy_mul F G, commute F, dx_res F, dy_res F,
      jac_div F G, jac_res F G, ?_, jac_shift F G c⟩
    simp only [jac]
    ring
  · intro K _ _ F G P Q
    exact chain F G P Q
  · intro K _ _ F G hJ c n
    exact power_res F G hJ c n
  · intro K _ _ p q c hc h
    exact ⟨monomial p q c hc, rational p q h⟩
