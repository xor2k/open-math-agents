import OMAStatements.S_mo_93888
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_93888
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]

lemma pd_coord (k i : I) (x : I → ℝ) :
    pd k (fun z : I → ℝ => z i) x = if k = i then 1 else 0 := by
  have h : HasFDerivAt (fun z : I → ℝ => z i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).hasFDerivAt
  unfold pd
  rw [h.fderiv]
  simp [Pi.single_apply, eq_comm]

lemma pd_add_const (k i : I) (x y : I → ℝ) :
    pd k (fun z : I → ℝ => (z + y) i) x = if k = i then 1 else 0 := by
  rw [← pd_coord k i x]
  unfold pd
  simp only [Pi.add_apply]
  rw [fderiv_add_const]

lemma pd_const_add (k i : I) (x y : I → ℝ) :
    pd k (fun z : I → ℝ => (y + z) i) x = if k = i then 1 else 0 := by
  rw [← pd_coord k i x]
  unfold pd
  simp only [Pi.add_apply]
  rw [fderiv_const_add]

lemma pd_lin (l : I) (a : I → ℝ) (x : I → ℝ) :
    pd l (fun y : I → ℝ => ∑ k, a k * y k) x = a l := by
  have h : HasFDerivAt (fun y : I → ℝ => ∑ k, a k * y k)
      (∑ k, a k • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k)) x := by
    apply HasFDerivAt.fun_sum
    intro k _
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).hasFDerivAt).const_mul (a k)
  unfold pd
  rw [h.fderiv]
  simp [Pi.single_apply]

lemma delta_sum (i j : I) (f : I → I → ℝ) :
    (∑ k, ∑ l, (if k = i then (1:ℝ) else 0) * (if l = j then 1 else 0) * f k l) = f i j := by
  simp [ite_mul, Finset.sum_ite_eq']

lemma mult_add_iff (P : (I → ℝ) → I → I → ℝ) :
    IsMultiplicative (fun x y => x + y) P ↔ ∀ x y i j, P (x + y) i j = P x i j + P y i j := by
  unfold IsMultiplicative
  simp only [pd_add_const, pd_const_add, delta_sum]

lemma jac_lin (c : I → I → I → ℝ) (x : I → ℝ) (i j k : I) :
    ∑ l, (linPoisson c x i l * pd l (fun y => linPoisson c y j k) x
      + linPoisson c x j l * pd l (fun y => linPoisson c y k i) x
      + linPoisson c x k l * pd l (fun y => linPoisson c y i j) x)
    = ∑ m, (∑ l, (c j k l * c i l m + c k i l * c j l m + c i j l * c k l m)) * x m := by
  unfold linPoisson
  simp only [pd_lin, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

lemma part1 (P : (I → ℝ) → I → I → ℝ) :
    (IsPoisson P ∧ IsMultiplicative (fun x y => x + y) P) ↔ ∃ c, IsLieConst c ∧ P = linPoisson c := by
  rw [mult_add_iff]
  constructor
  · rintro ⟨⟨hs, ha, hj⟩, hadd⟩
    have hP : P = linPoisson (fun i j k => P (Pi.single k 1) i j) := by
      funext x i j
      let f : (I → ℝ) →+ ℝ := AddMonoidHom.mk' (fun x => P x i j) (fun x y => hadd x y i j)
      let g : (I → ℝ) →L[ℝ] ℝ := f.toRealLinearMap (hs i j).continuous
      have hg : ∀ x, g x = P x i j := fun _ => rfl
      unfold linPoisson
      rw [← hg]
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    refine ⟨fun i j k => P (Pi.single k 1) i j,
      ⟨fun i j k => ha _ i j, fun i j k m => ?_⟩, hP⟩
    have h := hj (Pi.single m 1) i j k
    rw [hP, jac_lin] at h
    simpa [Pi.single_apply] using h
  · rintro ⟨c, ⟨ha, hj⟩, rfl⟩
    refine ⟨⟨fun i j => ?_, fun x i j => ?_, fun x i j k => ?_⟩, fun x y i j => ?_⟩
    · unfold linPoisson
      fun_prop
    · unfold linPoisson
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ha i j k]; ring
    · rw [jac_lin]
      simp [hj]
    · simp [linPoisson, mul_add, Finset.sum_add_distrib]

lemma part2 (P : (I → ℝ) → I → I → ℝ) (m : (I → ℝ) → (I → ℝ) → I → ℝ) (e : I → ℝ)
    (h1 : ∀ x, m e x = x) (h2 : ∀ x, m x e = x) (h : IsMultiplicative m P) : P e = 0 := by
  funext i j
  have := h e e i j
  simp only [h1, h2, pd_coord, delta_sum] at this
  simp only [Pi.zero_apply]
  linarith

def cc (w : I → I → ℝ) : Option I → Option I → Option I → ℝ
  | some i, some j, none => w i j
  | _, _, _ => 0

lemma part3 (w : I → I → ℝ) (hw : ∀ i j, w i j = - w j i) :
    ∃ c : Option I → Option I → Option I → ℝ, IsLieConst c ∧
        (∀ x i, linPoisson c x none i = 0) ∧
        ∀ x : Option I → ℝ, x none = 1 → ∀ i j, linPoisson c x (some i) (some j) = w i j := by
  refine ⟨cc w, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro (_ | i) (_ | j) (_ | k) <;> simp [cc]
    exact hw i j
  · intro i j k m
    refine Finset.sum_eq_zero fun l _ => ?_
    have a : ∀ i m, cc w i none m = 0 := by rintro (_ | i) (_ | m) <;> rfl
    have b : ∀ i j l, cc w i j (some l) = 0 := by rintro (_ | i) (_ | j) l <;> rfl
    rcases l with _ | l <;> simp [a, b]
  · intro x i
    simp [linPoisson, cc]
  · intro x hx i j
    simp [linPoisson, cc, hx]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_93888.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I _ _ P
    exact OMA_Helpers.part1 P
  · intro I _ _ P m e h1 h2 h
    exact OMA_Helpers.part2 P m e h1 h2 h
  · intro I _ _ w hw
    exact OMA_Helpers.part3 w hw
