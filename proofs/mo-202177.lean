import OMAStatements.S_mo_202177
import Mathlib

namespace OMA.Mo202177Proof

open OMA.S_mo_202177

local instance (C : CommRingData) : CommRing C.R where
  zero := C.zero
  one := C.one
  add := C.add
  neg := C.neg
  mul := C.mul
  add_assoc := C.add_assoc
  add_comm := C.add_comm
  zero_add := C.zero_add
  add_zero a := (C.add_comm a C.zero).trans (C.zero_add a)
  neg_add_cancel := C.add_left_neg
  mul_assoc := C.mul_assoc
  mul_comm := C.mul_comm
  one_mul := C.one_mul
  mul_one a := (C.mul_comm a C.one).trans (C.one_mul a)
  left_distrib := C.left_distrib
  right_distrib a b c := by
    change C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c)
    rw [C.mul_comm (C.add a b) c, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
  zero_mul a := by
    have H := C.left_distrib a C.zero C.zero
    rw [C.zero_add] at H
    have K := congrArg (C.add (C.neg (C.mul a C.zero))) H
    rw [C.add_left_neg, ← C.add_assoc, C.add_left_neg, C.zero_add] at K
    exact (C.mul_comm _ _).trans K.symm
  mul_zero a := by
    have H := C.left_distrib a C.zero C.zero
    rw [C.zero_add] at H
    have K := congrArg (C.add (C.neg (C.mul a C.zero))) H
    rw [C.add_left_neg, ← C.add_assoc, C.add_left_neg, C.zero_add] at K
    exact K.symm
  nsmul := fun n a => Nat.rec C.zero (fun _ b => C.add b a) n
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul := fun n a =>
    match n with
    | .ofNat k => Nat.rec C.zero (fun _ b => C.add b a) k
    | .negSucc k => C.neg (Nat.rec C.zero (fun _ b => C.add b a) (k + 1))
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl

private theorem data_mul (C : CommRingData) (a b : C.R) : C.mul a b = a * b := rfl
private theorem data_add (C : CommRingData) (a b : C.R) : C.add a b = a + b := rfl
private theorem data_one (C : CommRingData) : C.one = (1 : C.R) := rfl

private theorem sum_eq (C : CommRingData) {k : Nat} (v : Fin k → C.R) :
    finSumR C v = ∑ i, v i := by
  induction k with
  | zero => simp [finSumR]; rfl
  | succ k ih => rw [finSumR, data_add, ih, Fin.sum_univ_castSucc]

private theorem npow_eq (C : CommRingData) (t : C.R) (n : Nat) :
    rNPow C t n = t ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rNPow, data_mul, ih, pow_succ]

private theorem zpow_eq (C : CommRingData) (u : C.Rˣ) (n : Int) :
    rZPow C (u : C.R) (↑(u⁻¹) : C.R) n = (↑(u ^ n) : C.R) := by
  cases n with
  | ofNat n => simp [rZPow, npow_eq]
  | negSucc n => simp [rZPow, npow_eq, zpow_negSucc]

private theorem overlap_inv (C : CommRingData) {h hinv a ainv : C.R}
    (hh : h * hinv = 1) (ha : a * ainv = 1) :
    (h * ainv) * (hinv * a) = 1 := by
  calc
    _ = (h * hinv) * (a * ainv) := by ring
    _ = 1 := by rw [hh, ha, one_mul]

private theorem overlap_dvd (C : CommRingData) {h hinv f x : C.R}
    (hh : h * hinv = 1) : Divides C (h * f) x ↔ Divides C f x := by
  change (h * f) ∣ x ↔ f ∣ x
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨h * q, hq.trans (by ring)⟩
  · rintro ⟨q, hq⟩
    refine ⟨hinv * q, hq.trans ?_⟩
    calc
      f * q = (h * hinv) * (f * q) := by rw [hh, one_mul]
      _ = (h * f) * (hinv * q) := by ring

private theorem first_column (C : CommRingData) {n : Nat}
    (f b a q : C.R) (g : Fin (n + 1) → Fin (n + 1) → C.R)
    (top ψ : Fin (n + 1) → C.R) :
    matTransposeMulVec C (kernelTransMatrix C f b a q g top) ψ 0 =
      (b * a) * ψ 0 + f * (q * ψ 0 + ∑ i : Fin n, g i.succ 0 * ψ i.succ) := by
  unfold matTransposeMulVec
  rw [sum_eq, Fin.sum_univ_succ]
  simp only [kernelTransMatrix, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero,
    if_true, if_false, data_mul, data_add]
  rw [mul_add, Finset.mul_sum, add_mul, add_assoc]
  apply congrArg ((b * a) * ψ 0 + ·)
  apply congrArg₂ (· + ·)
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

private theorem mo_solution : type_of% @OMA.S_mo_202177.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C f hf
    refine ⟨?_, ?_⟩
    · intro φ hlin hvan x
      apply hf
      change f * φ x = f * (0 : C.R)
      rw [mul_zero]
      exact (hlin f x).symm.trans (hvan x)
    · intro r hr
      let z : Fin r := ⟨0, hr⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro φ₁ φ₂ h
        funext k
        have hk := congrFun h k
        by_cases H : k.val = 0
        · exact hf _ _ (by simpa only [elemModDual, H, if_true] using hk)
        · simpa only [elemModDual, H, if_false] using hk
      · intro u
        exact ⟨fun _ => u, rfl⟩
      · intro ψ
        constructor
        · rintro ⟨φ, hφ⟩
          exact ⟨φ z, (congrFun hφ z).symm.trans (by simp [elemModDual, z])⟩
        · rintro ⟨q, hq⟩
          refine ⟨fun k => if k.val = 0 then q else ψ k, ?_⟩
          funext k
          by_cases H : k.val = 0
          · have hk : k = z := Fin.ext H
            subst k
            simpa only [elemModDual, z, if_true] using hq.symm
          · simp [elemModDual, H]
      · intro φ w
        congr 1
        funext k
        by_cases H : k.val = 0
        · simp only [elemModIncl, elemModDual, H, if_true, data_mul]
          ring
        · simp [elemModIncl, elemModDual, H]
  · intro C fα fβ h hinv a ainv hf hh ha he
    change h * hinv = 1 at hh
    change a * ainv = 1 at ha
    change fα = h * fβ at he
    subst fα
    have H := overlap_inv C hh ha
    refine ⟨?_, ?_, fun _ => overlap_dvd C hh, ?_⟩
    · intro wα wβ hw
      change (h * fβ) * wα = a * (fβ * wβ) at hw
      have hw' : h * wα = a * wβ := hf _ _ (show
        fβ * (h * wα) = fβ * (a * wβ) by
          calc
            _ = (h * fβ) * wα := by ring
            _ = a * (fβ * wβ) := hw
            _ = _ := by ring)
      change wα = (hinv * a) * wβ
      calc
        wα = hinv * (h * wα) := by rw [← mul_assoc, mul_comm hinv h, hh, one_mul]
        _ = _ := by rw [hw', mul_assoc]
    · intro ψα ψβ hψ
      have hψ' : ψα * (hinv * a) = ψβ := by
        simpa only [data_mul, mul_one] using hψ (1 : C.R)
      change ψα = (h * ainv) * ψβ
      calc
        ψα = (h * ainv) * (ψα * (hinv * a)) := by
          rw [mul_comm ψα, ← mul_assoc, H, one_mul]
        _ = _ := by rw [hψ']
    · intro x y hm
      unfold ModEq
      rw [overlap_dvd C hh]
      change fβ ∣ (h * ainv) * x - (h * ainv) * y
      obtain ⟨q, hq⟩ := hm
      change x - y = fβ * q at hq
      refine ⟨(h * ainv) * q, ?_⟩
      rw [← mul_sub, hq]
      ring
  · intro C fα fβ h hinv a ainv q0 r hr g top hh ha he hg htop
    change h * hinv = 1 at hh
    change a * ainv = 1 at ha
    change fα = h * fβ at he
    subst fα
    dsimp only
    constructor
    · intro i j
      by_cases hi : i.val = 0
      · have hi' : i = ⟨0, hr⟩ := Fin.ext hi
        subst i
        by_cases hj : j.val = 0
        · have hj' : j = ⟨0, hr⟩ := Fin.ext hj
          subst j
          simp only [kernelTransMatrix, if_true, data_add, data_mul] at hg ⊢
          rw [hg]
          calc
            _ = (h * hinv) * (a * fβ) + (h * fβ * q0) * fβ := by ring
            _ = _ := by rw [hh, one_mul, add_mul]
        · have hj' := htop j hj
          simp [kernelTransMatrix, hj, hj', data_one, data_mul]
      · by_cases hj : j.val = 0 <;>
          simp [kernelTransMatrix, hi, hj, data_one, data_mul]
    · intro ψα ψβ hψ
      have H := overlap_inv C hh ha
      suffices hm : ModEq C fβ (ψα ⟨0, hr⟩) (C.mul (C.mul h ainv) (ψβ ⟨0, hr⟩)) by
        exact ⟨hm, (overlap_dvd C hh).2 hm⟩
      cases r with
      | zero => omega
      | succ n =>
        let s := q0 * ψα 0 + ∑ i : Fin n, g i.succ 0 * ψα i.succ
        have hc : ψβ 0 = (hinv * a) * ψα 0 + fβ * s :=
          (congrFun hψ 0).symm.trans (first_column C fβ hinv a q0 g top ψα)
        change fβ ∣ ψα 0 - (h * ainv) * ψβ 0
        refine ⟨-(h * ainv) * s, ?_⟩
        rw [hc, mul_add, ← mul_assoc, H, one_mul]
        ring
  · intro C t tinv ht
    change t * tinv = 1 at ht
    let u : C.Rˣ := ⟨t, tinv, ht, by rw [mul_comm, ht]⟩
    have hu (n : Int) : rZPow C t tinv n = (↑(u ^ n) : C.R) := zpow_eq C u n
    constructor
    · intro d m
      simp only [data_mul, hu]
      change (↑(u ^ d * u ^ (-m)) : C.R) = (↑(u ^ (d - m)) : C.R)
      rw [← zpow_add, sub_eq_add_neg]
    · change rNPow C t 1 * rNPow C tinv 0 = t
      simp [npow_eq]

end OMA.Mo202177Proof

theorem OMA.solution : type_of% @OMA.S_mo_202177.main := OMA.Mo202177Proof.mo_solution
