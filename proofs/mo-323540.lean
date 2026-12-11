import OMAStatements.S_mo_323540
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_323540_Helpers

open OMA.S_mo_323540
open scoped BigOperators

theorem lc_sum {K : Type} [CommRing K] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K) :
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (leviCivita4 i j k l : K) * f i j k l =
    f 0 1 2 3 - f 0 1 3 2 - f 0 2 1 3 + f 0 2 3 1 + f 0 3 1 2 - f 0 3 2 1 - f 1 0 2 3 + f 1 0 3 2 + f 1 2 0 3 - f 1 2 3 0 - f 1 3 0 2 + f 1 3 2 0 + f 2 0 1 3 - f 2 0 3 1 - f 2 1 0 3 + f 2 1 3 0 + f 2 3 0 1 - f 2 3 1 0 - f 3 0 1 2 + f 3 0 2 1 + f 3 1 0 2 - f 3 1 2 0 - f 3 2 0 1 + f 3 2 1 0 := by
  simp [Fin.sum_univ_four, leviCivita4]
  ring

theorem euler_identity {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K) :
    eulerForm4 T = 4 * (normCurvSq4 T - 4 * normRicciSq4 T + (scalar4 T) ^ 2) := by
  have d1 : ∀ i k l, T.R i i k l = 0 := by
    intro i k l
    have h := T.skew_left i i k l
    have : (2 : K) * T.R i i k l = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2
  have d2 : ∀ i j k, T.R i j k k = 0 := by
    intro i j k
    have h := T.skew_right i j k k
    have : (2 : K) * T.R i j k k = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2
  have sL : ∀ i j k l : Fin 4, j < i → T.R i j k l = -T.R j i k l :=
    fun i j k l _ => T.skew_left j i k l
  have sR : ∀ i j k l : Fin 4, l < k → T.R i j k l = -T.R i j l k :=
    fun i j k l _ => T.skew_right i j l k
  have pS : ∀ i j k l : Fin 4, (k < i ∨ (k = i ∧ l < j)) → T.R i j k l = T.R k l i j :=
    fun i j k l _ => (T.pair_symm i j k l).symm
  have e : eulerForm4 T = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      (leviCivita4 i j k l : K) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (leviCivita4 a b c d : K) * (T.R i j a b * T.R k l c d) := by
    unfold eulerForm4
    simp only [Finset.mul_sum, mul_assoc]
  rw [e]
  simp only [lc_sum]
  simp only [normCurvSq4, normRicciSq4, scalar4, ricci4, Fin.sum_univ_four]
  simp [d1, d2, sL, sR, pS]
  ring

def reflectT {K : Type} [CommRing K] (T : AlgCurv4 K) : AlgCurv4 K where
  R i j k l :=
    (reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) * (reflectSign l : K) *
      T.R i j k l
  skew_left i j k l := by rw [T.skew_left]; ring
  skew_right i j k l := by rw [T.skew_right]; ring
  pair_symm i j k l := by rw [T.pair_symm]; ring
  bianchi i j k l := by
    have hb := T.bianchi i j k l
    linear_combination ((reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) *
      (reflectSign l : K)) * hb

theorem rs_sq {K : Type} [CommRing K] (i : Fin 4) :
    (reflectSign i : K) * (reflectSign i : K) = 1 := by
  fin_cases i <;> simp [reflectSign]

theorem lc_mul_reflect {K : Type} [CommRing K] (i j k l : Fin 4) :
    (leviCivita4 i j k l : K) *
      ((reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) * (reflectSign l : K)) =
      -(leviCivita4 i j k l : K) := by
  have hz : leviCivita4 i j k l *
      (reflectSign i * reflectSign j * reflectSign k * reflectSign l) =
      -leviCivita4 i j k l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [leviCivita4, reflectSign]
  have := congrArg (Int.cast : ℤ → K) hz
  push_cast at this
  exact this

theorem reflect_dichotomy {K : Type} [CommRing K] (T : AlgCurv4 K) :
    ∃ T' : AlgCurv4 K, IsReflected4 T T' ∧
      normCurvSq4 T' = normCurvSq4 T ∧
      normRicciSq4 T' = normRicciSq4 T ∧
      scalar4 T' = scalar4 T ∧
      eulerForm4 T' = eulerForm4 T ∧
      pontForm4 T' = -pontForm4 T := by
  have hric : ∀ i j : Fin 4,
      ricci4 (reflectT T) i j = (reflectSign i : K) * (reflectSign j : K) * ricci4 T i j := by
    intro i j
    unfold ricci4 reflectT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination ((reflectSign i : K) * (reflectSign j : K) * T.R k i k j) * rs_sq (K := K) k
  refine ⟨reflectT T, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold normCurvSq4 reflectT
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only
    have hi := rs_sq (K := K) i
    have hj := rs_sq (K := K) j
    have hk := rs_sq (K := K) k
    have hl := rs_sq (K := K) l
    set x := T.R i j k l
    set si := (reflectSign i : K)
    set sj := (reflectSign j : K)
    set sk := (reflectSign k : K)
    set sl := (reflectSign l : K)
    calc si * sj * sk * sl * x * (si * sj * sk * sl * x)
        = (si * si) * (sj * sj) * (sk * sk) * (sl * sl) * (x * x) := by ring
      _ = x * x := by rw [hi, hj, hk, hl]; ring
  · unfold normRicciSq4
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hric]
    have hi := rs_sq (K := K) i
    have hj := rs_sq (K := K) j
    set x := ricci4 T i j
    set si := (reflectSign i : K)
    set sj := (reflectSign j : K)
    calc si * sj * x * (si * sj * x) = (si * si) * (sj * sj) * (x * x) := by ring
      _ = x * x := by rw [hi, hj]; ring
  · unfold scalar4
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hric, rs_sq, one_mul]
  · unfold eulerForm4 reflectT
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only
    have h1 := lc_mul_reflect (K := K) i j k l
    have h2 := lc_mul_reflect (K := K) a b c d
    set e1 := (leviCivita4 i j k l : K)
    set e2 := (leviCivita4 a b c d : K)
    calc e1 * e2 * ((reflectSign i : K) * (reflectSign j : K) * (reflectSign a : K) *
            (reflectSign b : K) * T.R i j a b) *
          ((reflectSign k : K) * (reflectSign l : K) * (reflectSign c : K) *
            (reflectSign d : K) * T.R k l c d)
        = (e1 * ((reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) *
            (reflectSign l : K))) * (e2 * ((reflectSign a : K) * (reflectSign b : K) *
            (reflectSign c : K) * (reflectSign d : K))) * T.R i j a b * T.R k l c d := by ring
      _ = e1 * e2 * T.R i j a b * T.R k l c d := by rw [h1, h2]; ring
  · unfold pontForm4 reflectT
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hi := rs_sq (K := K) i
    have hj := rs_sq (K := K) j
    have h1 := lc_mul_reflect (K := K) k l a b
    set e1 := (leviCivita4 k l a b : K)
    calc e1 * ((reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) *
            (reflectSign l : K) * T.R i j k l) *
          ((reflectSign i : K) * (reflectSign j : K) * (reflectSign a : K) *
            (reflectSign b : K) * T.R i j a b)
        = ((reflectSign i : K) * (reflectSign i : K)) * ((reflectSign j : K) * (reflectSign j : K)) *
          (e1 * ((reflectSign k : K) * (reflectSign l : K) * (reflectSign a : K) *
            (reflectSign b : K))) * T.R i j k l * T.R i j a b := by ring
      _ = -(e1 * T.R i j k l * T.R i j a b) := by rw [hi, hj, h1]; ring

def dl {K : Type} [CommRing K] (a b : Fin 4) : K := if a = b then 1 else 0

def diagCurv {K : Type} [CommRing K] (w : Fin 4 → Fin 4 → K)
    (hw : ∀ i j, w i j = w j i) : AlgCurv4 K where
  R i j k l := w i j * (dl i k * dl j l - dl i l * dl j k)
  skew_left i j k l := by rw [hw j i]; ring
  skew_right i j k l := by ring
  pair_symm i j k l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [dl] <;> exact hw _ _
  bianchi i j k l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [dl]

theorem zA {K : Type} [CommRing K] (i k l a b : Fin 4) :
    (leviCivita4 k l a b : K) * (dl i k * dl i a) = 0 := by
  by_cases h1 : i = k
  · by_cases h2 : i = a
    · subst h1 h2; simp [leviCivita4]
    · simp [dl, h2]
  · simp [dl, h1]

theorem zB {K : Type} [CommRing K] (i k l a b : Fin 4) :
    (leviCivita4 k l a b : K) * (dl i k * dl i b) = 0 := by
  by_cases h1 : i = k
  · by_cases h2 : i = b
    · subst h1 h2; simp [leviCivita4]
    · simp [dl, h2]
  · simp [dl, h1]

theorem zC {K : Type} [CommRing K] (i k l a b : Fin 4) :
    (leviCivita4 k l a b : K) * (dl i l * dl i a) = 0 := by
  by_cases h1 : i = l
  · by_cases h2 : i = a
    · subst h1 h2; simp [leviCivita4]
    · simp [dl, h2]
  · simp [dl, h1]

theorem zD {K : Type} [CommRing K] (i k l a b : Fin 4) :
    (leviCivita4 k l a b : K) * (dl i l * dl i b) = 0 := by
  by_cases h1 : i = l
  · by_cases h2 : i = b
    · subst h1 h2; simp [leviCivita4]
    · simp [dl, h2]
  · simp [dl, h1]

theorem diag_pont {K : Type} [CommRing K] (w : Fin 4 → Fin 4 → K)
    (hw : ∀ i j, w i j = w j i) : pontForm4 (diagCurv w hw) = 0 := by
  unfold pontForm4
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  show (leviCivita4 k l a b : K) * (w i j * (dl i k * dl j l - dl i l * dl j k)) *
    (w i j * (dl i a * dl j b - dl i b * dl j a)) = 0
  linear_combination (w i j * w i j * (dl j l * dl j b)) * zA (K := K) i k l a b
    - (w i j * w i j * (dl j l * dl j a)) * zB (K := K) i k l a b
    - (w i j * w i j * (dl j k * dl j b)) * zC (K := K) i k l a b
    + (w i j * w i j * (dl j k * dl j a)) * zD (K := K) i k l a b

def wW (K : Type) [CommRing K] (i j : Fin 4) : K :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 2
  else -1

def wA (K : Type) [CommRing K] (i j : Fin 4) : K :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

def wB (K : Type) [CommRing K] (i j : Fin 4) : K :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

theorem wW_sym (K : Type) [CommRing K] (i j : Fin 4) : wW K i j = wW K j i := by
  fin_cases i <;> fin_cases j <;> rfl
theorem wA_sym (K : Type) [CommRing K] (i j : Fin 4) : wA K i j = wA K j i := by
  fin_cases i <;> fin_cases j <;> rfl
theorem wB_sym (K : Type) [CommRing K] (i j : Fin 4) : wB K i j = wB K j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem TW (K : Type) [CommRing K] :
    normCurvSq4 (diagCurv (wW K) (wW_sym K)) = 48 ∧
    normRicciSq4 (diagCurv (wW K) (wW_sym K)) = 0 ∧
    scalar4 (diagCurv (wW K) (wW_sym K)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [normCurvSq4, diagCurv, dl, wW, Fin.sum_univ_four]; norm_num
  · simp [normRicciSq4, ricci4, diagCurv, dl, wW, Fin.sum_univ_four]; norm_num
  · simp [scalar4, ricci4, diagCurv, dl, wW, Fin.sum_univ_four]; norm_num

theorem TA (K : Type) [CommRing K] :
    normCurvSq4 (diagCurv (wA K) (wA_sym K)) = 4 ∧
    normRicciSq4 (diagCurv (wA K) (wA_sym K)) = 2 ∧
    scalar4 (diagCurv (wA K) (wA_sym K)) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [normCurvSq4, diagCurv, dl, wA, Fin.sum_univ_four]; norm_num
  · simp [normRicciSq4, ricci4, diagCurv, dl, wA, Fin.sum_univ_four]; norm_num
  · simp [scalar4, ricci4, diagCurv, dl, wA, Fin.sum_univ_four]; norm_num

theorem TB (K : Type) [CommRing K] :
    normCurvSq4 (diagCurv (wB K) (wB_sym K)) = 8 ∧
    normRicciSq4 (diagCurv (wB K) (wB_sym K)) = 4 ∧
    scalar4 (diagCurv (wB K) (wB_sym K)) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [normCurvSq4, diagCurv, dl, wB, Fin.sum_univ_four]; norm_num
  · simp [normRicciSq4, ricci4, diagCurv, dl, wB, Fin.sum_univ_four]; norm_num
  · simp [scalar4, ricci4, diagCurv, dl, wB, Fin.sum_univ_four]; norm_num

theorem cw_iff {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a b c d : K) :
    (∃ c₁ c₂ : K, ∀ T : AlgCurv4 K,
      a * normCurvSq4 T + b * normRicciSq4 T + c * (scalar4 T) ^ 2 + d * pontForm4 T =
        c₁ * eulerForm4 T + c₂ * pontForm4 T) ↔
    (b = -4 * a ∧ c = a) := by
  constructor
  · rintro ⟨c₁, c₂, hT⟩
    have hW := hT (diagCurv (wW K) (wW_sym K))
    have hA := hT (diagCurv (wA K) (wA_sym K))
    have hB := hT (diagCurv (wB K) (wB_sym K))
    rw [euler_identity h2] at hW hA hB
    obtain ⟨w1, w2, w3⟩ := TW K
    obtain ⟨a1, a2, a3⟩ := TA K
    obtain ⟨b1, b2, b3⟩ := TB K
    rw [w1, w2, w3, diag_pont] at hW
    rw [a1, a2, a3, diag_pont] at hA
    rw [b1, b2, b3, diag_pont] at hB
    have h48 : (48 : K) ≠ 0 := by
      have : (48 : K) = 2 * 2 * 2 * 2 * 3 := by norm_num
      rw [this]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2) h3
    have ha : a - 4 * c₁ = 0 := by
      have : (48 : K) * (a - 4 * c₁) = 0 := by linear_combination hW
      exact (mul_eq_zero.mp this).resolve_left h48
    have h8 : (8 : K) ≠ 0 := by
      have : (8 : K) = 2 * 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero (mul_ne_zero h2 h2) h2
    have hca : c = a := by
      have : (8 : K) * (c - a) = 0 := by linear_combination hB - 2 * hA - 8 * ha
      have := (mul_eq_zero.mp this).resolve_left h8
      linear_combination this
    have hba : (2 : K) * (b + 4 * a) = 0 := by linear_combination hA - 4 * hca
    exact ⟨by linear_combination (mul_eq_zero.mp hba).resolve_left h2, hca⟩
  · rintro ⟨hb, hc⟩
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    refine ⟨a / 4, d, fun T => ?_⟩
    rw [euler_identity h2]
    have : a / 4 * 4 = a := div_mul_cancel₀ a h4
    linear_combination normRicciSq4 T * hb + scalar4 T ^ 2 * hc
      + (-(normCurvSq4 T - 4 * normRicciSq4 T + scalar4 T ^ 2)) * this

end OMA.S_mo_323540_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_323540.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h2 T
    exact OMA.S_mo_323540_Helpers.euler_identity h2 T
  · intro K _ T
    exact OMA.S_mo_323540_Helpers.reflect_dichotomy T
  · intro K _ h2 h3 a b c d
    exact OMA.S_mo_323540_Helpers.cw_iff h2 h3 a b c d
  · intro K _ h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨c₁, c₂, hT⟩
      have hiff := (OMA.S_mo_323540_Helpers.cw_iff h2 h3 1 0 0 0).mp
        ⟨c₁, c₂, fun T => by linear_combination hT T⟩
      exact one_ne_zero hiff.2.symm
    · rintro ⟨c₁, c₂, hT⟩
      have hiff := (OMA.S_mo_323540_Helpers.cw_iff h2 h3 0 1 0 0).mp
        ⟨c₁, c₂, fun T => by linear_combination hT T⟩
      have h1 := hiff.1
      simp at h1
    · rintro ⟨c₁, c₂, hT⟩
      have hiff := (OMA.S_mo_323540_Helpers.cw_iff h2 h3 0 0 1 0).mp
        ⟨c₁, c₂, fun T => by linear_combination hT T⟩
      exact one_ne_zero hiff.2
