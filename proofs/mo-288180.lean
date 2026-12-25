import OMAStatements.S_mo_288180
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_288180

lemma ld (f : (Fin 7 → ℝ) → (Fin 7 → ℝ)) (x v a b : Fin 7 → ℝ)
    (h : ∀ t : ℝ, f (x + t • v) = a + t • b) : lineDeriv ℝ f x v = b := by
  have h1 : HasDerivAt (fun t : ℝ => f (x + t • v)) b 0 := by
    have h2 : HasDerivAt (fun t : ℝ => a + t • b) ((1 : ℝ) • b) 0 :=
      ((hasDerivAt_id (0:ℝ)).smul_const b).const_add a
    rw [one_smul] at h2
    rw [funext h]
    exact h2
  exact h1.deriv

lemma alg (x v : Fin 7 → ℝ) : dot x (cross x v) = 0 ∧
    cross x (cross x v) = dot x v • x - dot x x • v ∧
      dot (cross x v) (cross x v) = dot x x * dot v v - dot x v ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [dot, cross, Fin.sum_univ_succ, Fin.reduceAdd, Fin.reduceSucc]
    ring
  · funext i
    fin_cases i <;> simp [dot, cross, Fin.sum_univ_succ, Fin.reduceAdd, Fin.reduceSucc] <;> ring
  · simp [dot, cross, Fin.sum_univ_succ, Fin.reduceAdd, Fin.reduceSucc]
    ring

def X (x : Fin 7 → ℝ) : Fin 7 → ℝ := ![-x 1, x 0, 0, 0, 0, 0, 0]
def Y (x : Fin 7 → ℝ) : Fin 7 → ℝ := ![-x 2, 0, x 0, 0, 0, 0, 0]
def e : Fin 7 → ℝ := ![1, 0, 0, 0, 0, 0, 0]

lemma he : (Pi.single 0 1 : Fin 7 → ℝ) = e := by
  funext i; fin_cases i <;> simp [e, Pi.single_apply]

lemma vX : X e = ![0, 1, 0, 0, 0, 0, 0] := by
  funext i; fin_cases i <;> simp [X, e]
lemma vY : Y e = ![0, 0, 1, 0, 0, 0, 0] := by
  funext i; fin_cases i <;> simp [Y, e]
lemma vJX : Jf X e = ![0, 0, 0, 1, 0, 0, 0] := by
  funext i; fin_cases i <;> simp [Jf, cross, X, e]
lemma vJY : Jf Y e = ![0, 0, 0, 0, 0, 0, 1] := by
  funext i; fin_cases i <;> simp [Jf, cross, Y, e]

lemma d1 : lineDeriv ℝ (Jf Y) e (Jf X e) = ![0, 0, 0, 0, 0, -1, 0] := by
  apply ld _ _ _ (Jf Y e); intro t; rw [vJX, vJY]
  funext i; fin_cases i <;> simp [Jf, cross, Y, e]
lemma d2 : lineDeriv ℝ (Jf X) e (Jf Y e) = ![0, 0, 0, 0, 0, 1, 0] := by
  apply ld _ _ _ (Jf X e); intro t; rw [vJX, vJY]
  funext i; fin_cases i <;> simp [Jf, cross, X, e]
lemma d3 : lineDeriv ℝ Y e (Jf X e) = 0 := by
  apply ld _ _ _ (Y e); intro t; rw [vJX, vY]
  funext i; fin_cases i <;> simp [Y, e]
lemma d4 : lineDeriv ℝ (Jf X) e (Y e) = ![0, 0, 0, 0, -1, 0, 0] := by
  apply ld _ _ _ (Jf X e); intro t; rw [vJX, vY]
  funext i; fin_cases i <;> simp [Jf, cross, X, e]
lemma d5 : lineDeriv ℝ (Jf Y) e (X e) = ![0, 0, 0, 0, 1, 0, 0] := by
  apply ld _ _ _ (Jf Y e); intro t; rw [vJY, vX]
  funext i; fin_cases i <;> simp [Jf, cross, Y, e]
lemma d6 : lineDeriv ℝ X e (Jf Y e) = 0 := by
  apply ld _ _ _ (X e); intro t; rw [vJY, vX]
  funext i; fin_cases i <;> simp [X, e]
lemma d7 : lineDeriv ℝ Y e (X e) = 0 := by
  apply ld _ _ _ (Y e); intro t; rw [vX, vY]
  funext i; fin_cases i <;> simp [Y, e]
lemma d8 : lineDeriv ℝ X e (Y e) = 0 := by
  apply ld _ _ _ (X e); intro t; rw [vX, vY]
  funext i; fin_cases i <;> simp [X, e]

lemma c1 : cross e (0 - ![0, 0, 0, 0, -1, 0, 0]) = ![0, 0, 0, 0, 0, 1, 0] := by
  funext i; fin_cases i <;> simp [cross, e]
lemma c2 : cross e (![0, 0, 0, 0, 1, 0, 0] - 0) = ![0, 0, 0, 0, 0, 1, 0] := by
  funext i; fin_cases i <;> simp [cross, e]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_288180.main := by
  refine ⟨alg, X, Y, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [OMA.S_mo_288180.dot, X, Fin.sum_univ_succ]
    ring
  · intro x
    simp [OMA.S_mo_288180.dot, Y, Fin.sum_univ_succ]
    ring
  · rw [he, vX]
    funext i; fin_cases i <;> simp [Pi.single_apply]
  · rw [he, vY]
    funext i; fin_cases i <;> simp [Pi.single_apply]
  · rw [he]
    unfold OMA.S_mo_288180.nijenhuis OMA.S_mo_288180.bracket
    rw [d1, d2, d3, d4, d5, d6, d7, d8, c1, c2]
    funext i
    fin_cases i <;> simp [Pi.single_apply] <;> norm_num
