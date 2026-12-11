import OMAStatements.S_mo_468184
import Mathlib
open Real OMA.S_mo_468184
private def s (x : V) := x 1 + x 2
private noncomputable def h (i : Fin 4) (x : V) := if i = 0 then exp (s x) else if i = 1 then exp (-s x) else 1
private lemma p (x : V) : pd (h 0) 1 x = exp (s x) := by
  unfold pd
  have e : (fun t : ℝ => h 0 (x + t • Pi.single (1 : Fin 4) 1)) = fun t => exp (s x + t) := by
    funext t
    simp [h,s,Pi.add_apply,Pi.smul_apply]
    ring_nf
  rw [e]
  convert (((hasDerivAt_const (0 : ℝ) (s x)).add (hasDerivAt_id 0)).exp.deriv) using 1 <;> simp
private lemma a0 (x : V) : A h 0 x = exp (2 * s x) := by
  simp [A,spin,p,h,exp_neg,← exp_add,two_mul]
private lemma pc (i : Fin 4) (c : ℝ) (x : V) : pd (fun _ => c) i x = 0 := by simp [pd]
private lemma a2 : A h 2 = fun _ => 0 := by
  funext x
  simp [A,spin,h,pd]
private lemma a3 : A h 3 = fun _ => 0 := by
  funext x
  simp [A,spin,h,pd]
private lemma p3 (x : V) : pd (A h 1) 3 x = 0 := by
  have z : ∀ y, pd (h 1) 0 y = 0 := by
    intro y
    simp [pd,h,s,Pi.add_apply,Pi.smul_apply]
  have a : A h 1 = fun _ => 0 := by funext y; simp [A,spin,z]
  rw [a,pc]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468184.main) := by
  intro H
  have k := H h (by intro i; change ContDiff _ _ (fun x => h i x); fin_cases i <;> simp [h,s] <;> fun_prop) (by intro i x; fin_cases i <;> simp [h,exp_pos]) (by intro x; simp [h,exp_neg]) 0
  have q : pd (A h 0) 2 0 = 2 := by
    unfold pd
    have e : (fun t : ℝ => A h 0 (0 + t • Pi.single (2 : Fin 4) 1)) = fun t => exp (2*t) := by
      funext t
      simp [a0,s,Pi.smul_apply]
    rw [e]
    convert (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp.deriv) using 1 <;> norm_num
  simp [F,a2,a3,pc,p3,q,h,s] at k

