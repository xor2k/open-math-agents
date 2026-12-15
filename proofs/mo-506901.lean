import OMAStatements.S_mo_506901
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_506901

namespace EulerProof

private lemma intSum (n : Nat) (f : Fin n → Int) :
    sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, ih, Fin.sum_univ_castSucc f]

private lemma natSum (n : Nat) (f : Fin n → Nat) :
    sumFinNat n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => rw [sumFinNat, ih, Fin.sum_univ_castSucc f]

private lemma ringSum {A : Type} [CommRing A] (n : Nat) (f : Fin n → A) :
    sumFinR n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinR]
  | succ n ih => rw [sumFinR, ih, Fin.sum_univ_castSucc f]

private lemma degree {n : Nat} (e : Fin n → Nat) (r : Fin n) (hr : e r ≠ 0) :
    sumFinNat n (fun j => if j = r then e r - 1 else e j) + 1 = sumFinNat n e := by
  rw [natSum, natSum]
  calc
    _ = ∑ j, ((if j = r then e r - 1 else e j) + if j = r then 1 else 0) := by
      simp [Finset.sum_add_distrib]
    _ = ∑ j, e j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = r
      · subst j
        simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr)]
      · simp [h]

private lemma basis {A : Type} [CommRing A] {d : Nat} (u : Fin (d + 1) → A)
    {r j : Fin (d + 1)} (hj : j ≠ r) (k : Fin (d + 1)) :
    cotangentBasis u r j k =
      (if k = j then 1 else 0) - (if k = r then u j else 0) := by
  by_cases h : k = j
  · subst k
    simp [cotangentBasis, hj]
  · by_cases hk : k = r <;> simp [cotangentBasis, h, hk, hj.symm]

private lemma expansion {A : Type} [CommRing A] {d : Nat}
    (u a : Fin (d + 1) → A) (r : Fin (d + 1)) (hu : u r = 1)
    (ha : chartEuler u a = 0) (k : Fin (d + 1)) :
    a k = sumFinR (d + 1) (fun j => if j = r then 0 else a j * cotangentBasis u r j k) := by
  rw [chartEuler, ringSum] at ha
  rw [ringSum]
  symm
  calc
    _ = ∑ j, ((if k = j then a j else 0) - (u j * a j) * (if k = r then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = r
      · subst j
        by_cases hk : k = r <;> simp [hu, hk]
      · rw [if_neg hj, basis u hj, mul_sub]
        simp [mul_ite, mul_comm]
    _ = a k := by
      simp [Finset.sum_sub_distrib, ← Finset.sum_mul, ha]

private lemma obstruction {d : Nat} (a : Fin d → Int)
    (h : sumFinInt d a = -((d : Int) + 1))
    (h' : twiceElemSym2 d a = (d : Int) * ((d : Int) + 1)) : False := by
  rw [twiceElemSym2, h, intSum] at h'
  rw [intSum] at h
  have hn : 0 ≤ ∑ i, (a i * a i + 2 * a i + 1) := by
    apply Finset.sum_nonneg
    intro i _
    rw [show a i * a i + 2 * a i + 1 = (a i + 1) * (a i + 1) by ring]
    exact mul_self_nonneg _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hn
  linarith

end EulerProof

open EulerProof

theorem OMA.solution : type_of% @OMA.S_mo_506901.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro d lam mu r s t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [intSum, lineBundleCocycle, Finset.sum_sub_distrib]
    · funext j
      simp [lineBundleCocycle]
    · funext j
      simp only [laurentMul, lineBundleCocycle]
      omega
    · funext j
      simp only [laurentInv, lineBundleCocycle]
      omega
    · funext j
      by_cases hr : j = r <;> by_cases hs : j = s <;>
        simp [laurentMul, lineBundleCocycle, hr, hs] <;> omega
  · intro R _ d φ w v
    by_cases hw : w = 1
    · subst w
      have : Subsingleton ((gradedPow (weightRep R 0) (d + 1)).space 1) := by
        simp only [gradedPow, weightRep, show (1 : Int) ≠ 0 by decide, ↓reduceIte]
        infer_instance
      rw [Subsingleton.elim v ((gradedPow (weightRep R 0) (d + 1)).zero 1)]
      exact φ.map_zero 1
    · have : Subsingleton ((weightRep R 1).space w) := by
        simp only [weightRep, hw, ↓reduceIte]
        infer_instance
      exact Subsingleton.elim _ _
  · intro R _ d m f hf e he
    rw [eulerMap, ringSum]
    apply Finset.sum_eq_zero
    intro r _
    unfold mulVar
    split
    · rfl
    · rename_i hr
      apply hf r
      have := degree e r hr
      omega
  · intro R _ d h10
    refine ⟨fun _ => polyOne d, ?_, ?_⟩
    · intro r e he
      exact if_neg (show sumFinNat (d + 1) e ≠ 0 by omega)
    · intro hz
      let r : Fin (d + 1) := 0
      let e : Fin (d + 1) → Nat := fun j => if j = r then 1 else 0
      have he := congrFun hz e
      rw [eulerMap, ringSum, Finset.sum_eq_single r] at he
      · apply h10
        have hdeg := degree e r (by simp [e])
        have hone : sumFinNat (d + 1) e = 1 := by simp [natSum, e]
        have hzero := Nat.add_right_cancel (hdeg.trans hone)
        simpa only [mulVar, if_neg (show e r ≠ 0 by simp [e]), polyOne,
          if_pos hzero] using he
      · intro j _ hj
        simp [mulVar, e, hj]
      · simp
  · intro R _ d h10 ⟨f, hf⟩
    apply h10
    simpa [eulerMap, ringSum, mulVar, polyOne, natSum] using
      (congrFun hf (fun _ => 0)).symm
  · intro A _ d u r hu
    refine ⟨?_, ?_, fun a ha k => expansion u a r hu ha k⟩
    · intro c
      simp [chartEuler, ringSum, chartSection, mul_ite, hu]
    · intro j hj
      simp [chartEuler, ringSum, basis u hj, mul_sub, mul_ite,
        Finset.sum_sub_distrib, hu]
  · intro A _ d u v r s hrs _ _ hinv hv
    constructor
    · intro j hjr hjs
      funext k
      simp only [vecScale, vecSub, cotangentBasis]
      by_cases hk : k = j
      · subst k
        simp [hjr, hjs]
      by_cases hr : k = r
      · subst k
        simp [hk, hrs]
      by_cases hs : k = s
      · subst k
        simp only [hk, hr, ↓reduceIte, hv j]
        ring
      · simp [hk, hr, hs]
    · funext k
      simp only [vecScale, cotangentBasis]
      by_cases hs : k = s
      · subst k
        simp only [hrs.symm, ↓reduceIte]
        calc
          u s * 1 = u s * (u s * v r) := by rw [hinv]
          _ = -(u s * u s) * -v r := by ring
      by_cases hr : k = r
      · subst k
        simp [hrs]
      · simp [hs, hr]
  · intro d _ ⟨a, h, h'⟩
    exact obstruction a h h'
  · exact ⟨fun _ => -2, by decide⟩
