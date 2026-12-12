import OMAStatements.S_mo_258493
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

namespace OMA.S_mo_258493_Aux

open OMA.S_mo_258493

private lemma natSum_cast_zmod (p n : Nat) (f : Nat → Int) :
    ((natSum n f : Int) : ZMod p) = ∑ i ∈ Finset.range n, ((f i : Int) : ZMod p) := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp [natSum, ih, Finset.sum_range_succ]

private lemma natSum_neg (n : Nat) (f : Nat → Int) :
    natSum n (fun i => -f i) = -natSum n f := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp [natSum, ih]; ring

private noncomputable def toPS (p : Nat) (f : Poly) : PowerSeries (ZMod p) :=
  PowerSeries.mk (fun n => (f n : ZMod p))

private lemma toPS_pConst (p : Nat) (c : Int) : toPS p (pConst c) = PowerSeries.C (c : ZMod p) := by
  ext n
  simp only [toPS, PowerSeries.coeff_mk, PowerSeries.coeff_C, pConst]
  split <;> simp

private lemma toPS_pSub (p : Nat) (f g : Poly) : toPS p (pSub f g) = toPS p f - toPS p g := by
  ext n
  simp [toPS, pSub]

private lemma toPS_pMul (p : Nat) (f g : Poly) : toPS p (pMul f g) = toPS p f * toPS p g := by
  ext n
  simp only [toPS, PowerSeries.coeff_mk, PowerSeries.coeff_mul, pMul, natSum_cast_zmod]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (f i : ZMod p) * (g j : ZMod p)) n]
  simp

private lemma toPS_pPow (p : Nat) (f : Poly) (n : Nat) : toPS p (pPow f n) = (toPS p f) ^ n := by
  induction n with
  | zero => simp [pPow, toPS_pConst]
  | succ n ih => simp [pPow, toPS_pMul, ih, pow_succ]

private lemma pModEq_iff_toPS (p : Nat) (f g : Poly) :
    pModEq (p : Int) f g ↔ toPS p f = toPS p g := by
  simp only [pModEq, PowerSeries.ext_iff, toPS, PowerSeries.coeff_mk]
  constructor
  · intro h k
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h k
  · intro h k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact h k

private lemma pMul_neg_left (f g : Poly) :
    pMul (fun k => -f k) g = fun k => -pMul f g k := by
  funext n
  simp only [pMul, neg_mul, natSum_neg]

private lemma pMul_neg_right (f g : Poly) :
    pMul f (fun k => -g k) = fun k => -pMul f g k := by
  funext n
  simp only [pMul, mul_neg, natSum_neg]

private lemma pPow_neg (f : Poly) (n : Nat) :
    pPow (fun k => -f k) n = if n % 2 = 0 then pPow f n else fun k => -pPow f n k := by
  induction n with
  | zero => simp [pPow]
  | succ n ih =>
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      simp [pPow, ih, hn, hn1, pMul_neg_right]
    · have hn1 : (n + 1) % 2 = 0 := by omega
      simp [pPow, ih, hn, hn1, pMul_neg_left, pMul_neg_right]

private lemma pMul_eval0 (f g : Poly) : pMul f g 0 = f 0 * g 0 := by
  simp [pMul, natSum]

private lemma pMul_eval1 (f g : Poly) : pMul f g 1 = f 0 * g 1 + f 1 * g 0 := by
  simp [pMul, natSum]

private lemma pPow_eval0 (f : Poly) (n : Nat) : pPow f n 0 = f 0 ^ n := by
  induction n with
  | zero => simp [pPow, pConst]
  | succ n ih => simp [pPow, pMul_eval0, ih, pow_succ]

private lemma mPow_cox2 (k : Nat) :
    mPow (cox 2) k = (1 + 2 * (k : Int), -(2 * (k : Int)), 2 * (k : Int), 1 - 2 * (k : Int)) := by
  induction k with
  | zero => simp [mPow, mId]
  | succ k ih =>
    rw [mPow, ih]
    simp only [mMul, cox, s1, s2]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> push_cast <;> ring

private lemma mPow_cox3_inv (k : Nat) (hk : 1 ≤ k) :
    (mPow (cox 3) k).2.1 < 0 ∧ 0 ≤ (mPow (cox 3) k).1 + 2 * (mPow (cox 3) k).2.1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp [mPow, mMul, mId, cox, s1, s2]
    · obtain ⟨hb, hab⟩ := ih (by omega)
      simp only [mPow, mMul, cox, s1, s2] at *
      omega

private lemma part1 :
    ∀ m : Int,
      mMul (s1 m) (s1 m) = mId ∧
      mMul (s2 m) (s2 m) = mId ∧
      mDet (s1 m) = -1 ∧ mDet (s2 m) = -1 ∧ mDet (cox m) = 1 ∧
      mMul (mMul (s1 m) (cox m)) (s1 m) = mMul (s2 m) (s1 m) ∧
      mMul (cox m) (mMul (s2 m) (s1 m)) = mId ∧
      (∀ v : Int × Int, cartanForm m (actVec (s1 m) v) = cartanForm m v) ∧
      (∀ v : Int × Int, cartanForm m (actVec (s2 m) v) = cartanForm m v) := by
  intro m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mMul, s1, mId]
  · simp [mMul, s2, mId]
  · simp [mDet, s1]
  · simp [mDet, s2]
  · simp [mDet, cox, mMul, s1, s2]
  · simp [mMul, cox, s1, s2]
  · simp [mMul, cox, s1, s2, mId]
    ring
  · rintro ⟨x, y⟩
    simp [cartanForm, actVec, s1]
    ring
  · rintro ⟨x, y⟩
    simp [cartanForm, actVec, s2]
    ring

private lemma part2 :
    (∀ k : Nat, mPow (cox 2) k = (1 + 2 * (k : Int), -(2 * (k : Int)), 2 * (k : Int), 1 - 2 * (k : Int))) ∧
    (∀ k : Nat, 1 ≤ k → mPow (cox 2) k ≠ mId) ∧
    (matModEq 2 (s1 2) mId ∧ matModEq 2 (s2 2) mId) ∧
    (∀ p : Nat, 3 ≤ p → p % 2 = 1 →
      ∀ k : Nat, matModEq (p : Int) (mPow (cox 2) k) mId ↔ p ∣ k) := by
  refine ⟨mPow_cox2, ?_, ?_, ?_⟩
  · intro k hk h
    rw [mPow_cox2] at h
    have h1 := congrArg (fun x : Mat2 => x.2.2.1) h
    simp [mId] at h1
    omega
  · simp [matModEq, s1, s2, mId]
  · intro p _ hodd k
    rw [mPow_cox2]
    simp only [matModEq, mId]
    have hcop : Nat.Coprime p 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]
      exact hodd
    have hcopZ : IsCoprime (p : Int) 2 := hcop.isCoprime
    constructor
    · rintro ⟨_, _, h21, _⟩
      have hd : (p : Int) ∣ 2 * (k : Int) := by simpa using h21
      exact Int.ofNat_dvd.mp (hcopZ.dvd_of_dvd_mul_left hd)
    · intro hpk
      obtain ⟨j, hj⟩ := Int.ofNat_dvd.mpr hpk
      refine ⟨⟨2 * j, ?_⟩, ⟨-2 * j, ?_⟩, ⟨2 * j, ?_⟩, ⟨-2 * j, ?_⟩⟩ <;>
        simp only [hj] <;> ring

private lemma part3 :
    ∀ p : Nat, IsPrimeNat p → p % 2 = 1 →
      pModEq (p : Int) (affineInv p (pSub (pConst 2) pVar) (pConst 1))
        (affineInv p pVar (pConst 1)) ∧
      affineInv p pVar (pSub (pAdd pVar pVar) (pConst 1)) =
        affineInv p pVar (pConst 1) ∧
      ¬ pModEq (p : Int) (affineInv p pVar (pConst 1)) pZero ∧
      affineInv p (pSub (pConst 2) pVar) (pConst 1) ≠ affineInv p pVar (pConst 1) := by
  intro p hp hodd
  have hpPrime : Nat.Prime p := Nat.prime_def.mpr hp
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have heven : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : Fact p.Prime := ⟨hpPrime⟩
    have : CharP (PowerSeries (ZMod p)) p :=
      charP_of_injective_ringHom (f := PowerSeries.C) (by
        intro a b h
        simpa only [PowerSeries.constantCoeff_C] using congrArg PowerSeries.constantCoeff h) p
    rw [pModEq_iff_toPS]
    simp only [affineInv, toPS_pSub, toPS_pMul, toPS_pPow, toPS_pConst,
      Int.cast_ofNat, Int.cast_one, map_ofNat, map_one]
    set T : PowerSeries (ZMod p) := toPS p pVar
    set u : PowerSeries (ZMod p) := 1 - T
    have h2T : 2 - T = 1 + u := by dsimp [u]; ring
    have hT : T = 1 - u := by dsimp [u]; ring
    have hu_pow : u * u ^ (p - 1) = u ^ p := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hadd : (1 + u) ^ p = 1 ^ p + u ^ p := add_pow_char ..
    have hsub : (1 - u) ^ p = 1 ^ p - u ^ p := sub_pow_char ..
    rw [h2T]
    calc
      (1 + u) ^ p - (1 + u) * (1 + u - 1) ^ (p - 1) = 1 - u ^ (p - 1) := by
        rw [show 1 + u - 1 = u by ring, hadd, one_pow, ← hu_pow]
        ring
      _ = T ^ p - T * (T - 1) ^ (p - 1) := by
        rw [hT, show 1 - u - 1 = -u by ring, heven.neg_pow, hsub, one_pow, ← hu_pow]
        ring
  · simp only [affineInv]
    have hsub : pSub pVar (pSub (pAdd pVar pVar) (pConst 1)) = fun k => -(pSub pVar (pConst 1) k) := by
      funext k
      simp [pSub, pAdd]
      ring
    rw [hsub, pPow_neg]
    have hmod : (p - 1) % 2 = 0 := by omega
    simp [hmod]
  · intro h
    have h1 := h 1
    simp only [affineInv, pSub, pZero, sub_zero] at h1
    have hpVar0 : pPow pVar (p - 1) 0 = 0 := by
      rw [pPow_eval0]
      simp [pVar, zero_pow (by omega : p - 1 ≠ 0)]
    have hpow1 : pPow pVar p 1 = 0 := by
      have hp_eq : p = (p - 1) + 1 := by omega
      rw [hp_eq, pPow, pMul_eval1, hpVar0]
      simp [pVar]
    have hmul1 : pMul pVar (pPow (pSub pVar (pConst 1)) (p - 1)) 1 = 1 := by
      rw [pMul_eval1, pPow_eval0]
      simpa [pVar, pSub, pConst] using (heven.neg_one_pow : (-1 : Int) ^ (p - 1) = 1)
    rw [hpow1, hmul1, zero_sub, dvd_neg] at h1
    have hle := Int.le_of_dvd (by norm_num) h1
    omega
  · intro h
    have h0 := congrFun h 0
    simp only [affineInv, pSub, pMul_eval0, pPow_eval0] at h0
    change (2 : Int) ^ p - 2 * (2 - 1) ^ (p - 1) =
      0 ^ p - 0 * (0 - 1) ^ (p - 1) at h0
    have hp0 : p ≠ 0 := by omega
    norm_num [zero_pow hp0] at h0
    have h2p : (2 : Int) ^ 3 ≤ (2 : Int) ^ p := pow_le_pow_right₀ (by norm_num) hp3
    norm_num at h2p
    omega

private lemma part4 :
    (∀ k : Nat, 1 ≤ k → mPow (cox 3) k ≠ mId) ∧
    (matModEq 3 (mMul (s1 3) (s2 3)) (mMul (s2 3) (s1 3)) ∧
     matModEq 3 (mPow (cox 3) 2) mId ∧ ¬ matModEq 3 (cox 3) mId) ∧
    (matModEq 5 (mPow (cox 3) 5) mId ∧
     ∀ k : Nat, 1 ≤ k → k < 5 → ¬ matModEq 5 (mPow (cox 3) k) mId) ∧
    (matModEq 7 (mPow (cox 3) 4) mId ∧
     ∀ k : Nat, 1 ≤ k → k < 4 → ¬ matModEq 7 (mPow (cox 3) k) mId) ∧
    (matModEq 11 (mPow (cox 3) 5) mId ∧
     ∀ k : Nat, 1 ≤ k → k < 5 → ¬ matModEq 11 (mPow (cox 3) k) mId) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk h
    have hneg := (mPow_cox3_inv k hk).1
    rw [h] at hneg
    simp [mId] at hneg
  · simp [matModEq, mMul, mPow, cox, s1, s2, mId]
  · refine ⟨by simp [matModEq, mMul, mPow, cox, s1, s2, mId], ?_⟩
    intro k hk1 hk5
    rcases k with _ | _ | _ | _ | _ | k <;> try omega
    all_goals (simp [matModEq, mMul, mPow, cox, s1, s2, mId])
  · refine ⟨by simp [matModEq, mMul, mPow, cox, s1, s2, mId], ?_⟩
    intro k hk1 hk4
    rcases k with _ | _ | _ | _ | k <;> try omega
    all_goals (simp [matModEq, mMul, mPow, cox, s1, s2, mId])
  · refine ⟨by simp [matModEq, mMul, mPow, cox, s1, s2, mId], ?_⟩
    intro k hk1 hk5
    rcases k with _ | _ | _ | _ | _ | k <;> try omega
    all_goals (simp [matModEq, mMul, mPow, cox, s1, s2, mId])

private lemma part5 :
    (pModEq 3 (pPow (pSub (pConst 3) pVar) 2) (pPow pVar 2) ∧
     pModEq 3 (pPow (pSub (pMul (pConst 3) pVar) (pConst 1)) 2) (pPow (pConst 1) 2) ∧
     pPow (pSub (pConst 3) pVar) 2 ≠ pPow pVar 2) ∧
    ((∀ v : Int × Int, (5 : Int) ∣ (cartanForm 3 v - (v.1 + v.2) * (v.1 + v.2))) ∧
     (∀ v : Int × Int, (5 : Int) ∣ ((actVec (s1 3) v).1 + (actVec (s1 3) v).2 + (v.1 + v.2))) ∧
     (∀ v : Int × Int, (5 : Int) ∣ ((actVec (s2 3) v).1 + (actVec (s2 3) v).2 + (v.1 + v.2)))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · refine (pModEq_iff_toPS 3 _ _).mpr ?_
    simp only [toPS_pPow, toPS_pSub, toPS_pConst]
    have h3 : PowerSeries.C ((3 : Int) : ZMod 3) = 0 := by
      rw [Int.cast_ofNat, show (3 : ZMod 3) = 0 from ZMod.natCast_self 3, map_zero]
    rw [h3]
    ring
  · refine (pModEq_iff_toPS 3 _ _).mpr ?_
    simp only [toPS_pPow, toPS_pSub, toPS_pMul, toPS_pConst]
    have h3 : PowerSeries.C ((3 : Int) : ZMod 3) = 0 := by
      rw [Int.cast_ofNat, show (3 : ZMod 3) = 0 from ZMod.natCast_self 3, map_zero]
    have h1 : PowerSeries.C ((1 : Int) : ZMod 3) = 1 := by rw [Int.cast_one, map_one]
    rw [h3, h1]
    ring
  · intro h
    have h0 := congrFun h 0
    revert h0
    simp [pPow, pMul, pSub, pConst, pVar, natSum]
  · rintro ⟨x, y⟩
    refine ⟨-(x * y), ?_⟩
    simp [cartanForm]
    ring
  · rintro ⟨x, y⟩
    refine ⟨y, ?_⟩
    simp [actVec, s1]
    ring
  · rintro ⟨x, y⟩
    refine ⟨x, ?_⟩
    simp [actVec, s2]
    ring

end OMA.S_mo_258493_Aux

theorem OMA.solution : type_of% @OMA.S_mo_258493.main :=
  ⟨OMA.S_mo_258493_Aux.part1,
   OMA.S_mo_258493_Aux.part2,
   OMA.S_mo_258493_Aux.part3,
   OMA.S_mo_258493_Aux.part4,
   OMA.S_mo_258493_Aux.part5⟩
