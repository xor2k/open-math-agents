import OMAStatements.S_mo_250715
import Mathlib

namespace OMA.P_mo_250715

open OMA.S_mo_250715

private lemma qa_re_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := by
  rw [QuaternionAlgebra.re_mul]; ring
private lemma qa_imI_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := by
  rw [QuaternionAlgebra.imI_mul]; ring
private lemma qa_imJ_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := by
  rw [QuaternionAlgebra.imJ_mul]; ring
private lemma qa_imK_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := by
  rw [QuaternionAlgebra.imK_mul]; ring
private lemma q_re_mul (a b : Quaternion ℝ) : (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := qa_re_mul_ a b
private lemma q_imI_mul (a b : Quaternion ℝ) : (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := qa_imI_mul_ a b
private lemma q_imJ_mul (a b : Quaternion ℝ) : (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := qa_imJ_mul_ a b
private lemma q_imK_mul (a b : Quaternion ℝ) : (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := qa_imK_mul_ a b
private lemma q_re_star (a : Quaternion ℝ) : (star a).re = a.re := by simp
private lemma q_imI_star (a : Quaternion ℝ) : (star a).imI = -a.imI := by simp
private lemma q_imJ_star (a : Quaternion ℝ) : (star a).imJ = -a.imJ := by simp
private lemma q_imK_star (a : Quaternion ℝ) : (star a).imK = -a.imK := by simp
private lemma q_re_neg (a : Quaternion ℝ) : (-a).re = -a.re := rfl
private lemma q_imI_neg (a : Quaternion ℝ) : (-a).imI = -a.imI := rfl
private lemma q_imJ_neg (a : Quaternion ℝ) : (-a).imJ = -a.imJ := rfl
private lemma q_imK_neg (a : Quaternion ℝ) : (-a).imK = -a.imK := rfl
private lemma q_re_add (a b : Quaternion ℝ) : (a + b).re = a.re + b.re := rfl
private lemma q_imI_add (a b : Quaternion ℝ) : (a + b).imI = a.imI + b.imI := rfl
private lemma q_imJ_add (a b : Quaternion ℝ) : (a + b).imJ = a.imJ + b.imJ := rfl
private lemma q_imK_add (a b : Quaternion ℝ) : (a + b).imK = a.imK + b.imK := rfl
private lemma q_re_sub (a b : Quaternion ℝ) : (a - b).re = a.re - b.re := rfl
private lemma q_imI_sub (a b : Quaternion ℝ) : (a - b).imI = a.imI - b.imI := rfl
private lemma q_imJ_sub (a b : Quaternion ℝ) : (a - b).imJ = a.imJ - b.imJ := rfl
private lemma q_imK_sub (a b : Quaternion ℝ) : (a - b).imK = a.imK - b.imK := rfl
private lemma q_re_smul (r : ℝ) (a : Quaternion ℝ) : (r • a).re = r * a.re := rfl
private lemma q_imI_smul (r : ℝ) (a : Quaternion ℝ) : (r • a).imI = r * a.imI := rfl
private lemma q_imJ_smul (r : ℝ) (a : Quaternion ℝ) : (r • a).imJ = r * a.imJ := rfl
private lemma q_imK_smul (r : ℝ) (a : Quaternion ℝ) : (r • a).imK = r * a.imK := rfl
private lemma q_re_one : (1 : Quaternion ℝ).re = 1 := rfl
private lemma q_imI_one : (1 : Quaternion ℝ).imI = 0 := rfl
private lemma q_imJ_one : (1 : Quaternion ℝ).imJ = 0 := rfl
private lemma q_imK_one : (1 : Quaternion ℝ).imK = 0 := rfl
private lemma q_re_zero : (0 : Quaternion ℝ).re = 0 := rfl
private lemma q_imI_zero : (0 : Quaternion ℝ).imI = 0 := rfl
private lemma q_imJ_zero : (0 : Quaternion ℝ).imJ = 0 := rfl
private lemma q_imK_zero : (0 : Quaternion ℝ).imK = 0 := rfl

private lemma qnorm_def (q : Quaternion ℝ) :
    Quaternion.normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  simp [Quaternion.normSq_def']

private lemma q_re_qc (a : Quaternion ℝ) : (quatCycle a).re = a.re := rfl
private lemma q_imI_qc (a : Quaternion ℝ) : (quatCycle a).imI = a.imK := rfl
private lemma q_imJ_qc (a : Quaternion ℝ) : (quatCycle a).imJ = a.imI := rfl
private lemma q_imK_qc (a : Quaternion ℝ) : (quatCycle a).imK = a.imJ := rfl
private lemma oct_ext {x y : Oct}
    (h0 : x.1.re = y.1.re) (h1 : x.1.imI = y.1.imI) (h2 : x.1.imJ = y.1.imJ) (h3 : x.1.imK = y.1.imK)
    (h4 : x.2.re = y.2.re) (h5 : x.2.imI = y.2.imI) (h6 : x.2.imJ = y.2.imJ) (h7 : x.2.imK = y.2.imK) :
    x = y :=
  Prod.ext (QuaternionAlgebra.ext h0 h1 h2 h3) (QuaternionAlgebra.ext h4 h5 h6 h7)

private lemma oct_norm_eq (x : Oct) :
    octNormSq x = x.1.re ^ 2 + x.1.imI ^ 2 + x.1.imJ ^ 2 + x.1.imK ^ 2 +
                  x.2.re ^ 2 + x.2.imI ^ 2 + x.2.imJ ^ 2 + x.2.imK ^ 2 := by
  unfold octNormSq; rw [qnorm_def, qnorm_def]; ring

private lemma oct_norm_pos_iff (x : Oct) : octNormSq x = 0 ↔ x = 0 := by
  rcases x with ⟨a, b⟩
  rw [oct_norm_eq]
  constructor
  · intro h
    dsimp only at h
    exact oct_ext
      (by change a.re = 0; nlinarith) (by change a.imI = 0; nlinarith)
      (by change a.imJ = 0; nlinarith) (by change a.imK = 0; nlinarith)
      (by change b.re = 0; nlinarith) (by change b.imI = 0; nlinarith)
      (by change b.imJ = 0; nlinarith) (by change b.imK = 0; nlinarith)
  · rintro h
    have ha : a = 0 := congrArg Prod.fst h
    have hb : b = 0 := congrArg Prod.snd h
    subst ha hb; simp [q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]

private lemma oct_conj_conj (x : Oct) : octConj (octConj x) = x := by
  apply Prod.ext <;> simp [octConj]

private lemma oct_conj_mul (x y : Oct) :
    octConj (octMul x y) = octMul (octConj y) (octConj x) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext
  · simp [octConj, octMul, star_sub, star_mul, sub_eq_add_neg]
  · simp [octConj, octMul, mul_neg, neg_mul, add_comm]

private lemma oct_norm_mul (x y : Oct) :
    octNormSq (octMul x y) = octNormSq x * octNormSq y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  rw [oct_norm_eq, oct_norm_eq, oct_norm_eq]
  simp only [octMul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_sub,
    q_imI_sub, q_imJ_sub, q_imK_sub,
    q_re_add, q_imI_add, q_imJ_add,
    q_imK_add, q_re_mul, q_imI_mul,
    q_imJ_mul, q_imK_mul]
  ring

private lemma oct_mul_left_alt (x y : Oct) :
    octMul x (octMul x y) = octMul (octMul x x) y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  apply oct_ext <;>
    (simp only [octMul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_sub,
      q_imI_sub, q_imJ_sub, q_imK_sub,
      q_re_add, q_imI_add, q_imJ_add,
      q_imK_add, q_re_mul, q_imI_mul,
      q_imJ_mul, q_imK_mul]; ring)

private lemma oct_mul_right_alt (x y : Oct) :
    octMul (octMul x y) y = octMul x (octMul y y) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  apply oct_ext <;>
    (simp only [octMul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_sub,
      q_imI_sub, q_imJ_sub, q_imK_sub,
      q_re_add, q_imI_add, q_imJ_add,
      q_imK_add, q_re_mul, q_imI_mul,
      q_imJ_mul, q_imK_mul]; ring)

private lemma oct_flex (x y : Oct) :
    octMul x (octMul y x) = octMul (octMul x y) x := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  apply oct_ext <;>
    (simp only [octMul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_sub,
      q_imI_sub, q_imJ_sub, q_imK_sub,
      q_re_add, q_imI_add, q_imJ_add,
      q_imK_add, q_re_mul, q_imI_mul,
      q_imJ_mul, q_imK_mul]; ring)

private lemma oct_mul_conj_self (x : Oct) :
    octMul x (octConj x) = octSmul (octNormSq x) octOne := by
  rcases x with ⟨a, b⟩
  rw [oct_norm_eq]
  apply oct_ext <;>
    (simp only [octMul, octConj, octSmul, octOne, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
      q_re_sub, q_imI_sub, q_imJ_sub,
      q_imK_sub, q_re_add, q_imI_add,
      q_imJ_add, q_imK_add, q_re_mul,
      q_imI_mul, q_imJ_mul, q_imK_mul,
      q_re_neg, q_imI_neg, q_imJ_neg,
      q_imK_neg, q_re_smul, q_imI_smul,
      q_imJ_smul, q_imK_smul,
      q_re_one, q_imI_one, q_imJ_one, q_imK_one,
      q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero,
      smul_eq_mul]; ring)

private lemma oct_conj_mul_self (x : Oct) :
    octMul (octConj x) x = octSmul (octNormSq x) octOne := by
  have h := oct_mul_conj_self (octConj x)
  rw [oct_conj_conj] at h
  have hn : octNormSq (octConj x) = octNormSq x := by
    rcases x with ⟨a, b⟩
    rw [oct_norm_eq, oct_norm_eq]
    simp only [octConj, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
      q_re_neg, q_imI_neg, q_imJ_neg,
      q_imK_neg]; ring
  rwa [hn] at h

private lemma oct_sq_eq (x : Oct) :
    octMul x x = octSmul (2 * x.1.re) x + octSmul (-octNormSq x) octOne := by
  rcases x with ⟨a, b⟩
  rw [oct_norm_eq]
  apply oct_ext <;>
    (simp only [octMul, octSmul, octOne, Prod.fst_add, Prod.snd_add, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
      q_re_sub, q_imI_sub, q_imJ_sub,
      q_imK_sub, q_re_add, q_imI_add,
      q_imJ_add, q_imK_add, q_re_mul,
      q_imI_mul, q_imJ_mul, q_imK_mul,
      q_re_smul, q_imI_smul, q_imJ_smul,
      q_imK_smul, q_re_one, q_imI_one, q_imJ_one,
      q_imK_one, q_re_zero, q_imI_zero, q_imJ_zero,
      q_imK_zero, smul_eq_mul]; ring)

private lemma oct_aut_props (f : Oct → Oct) (hf : IsOctAut f) :
    (∀ r : ℝ, f (octSmul r octOne) = octSmul r octOne) ∧
    (∀ x : Oct, isImagOct x → isImagOct (f x)) ∧
    (∀ x : Oct, f (octConj x) = octConj (f x)) ∧
    (∀ x : Oct, octNormSq (f x) = octNormSq x) := by
  obtain ⟨hbij, h1, hadd, hsmul, hmul⟩ := hf
  have hfix : ∀ r : ℝ, f (octSmul r octOne) = octSmul r octOne := fun r => by
    rw [hsmul, h1]
  have him : ∀ x : Oct, isImagOct x → isImagOct (f x) := by
    intro x hx
    have hsq : octMul x x = octSmul (-octNormSq x) octOne := by
      rw [oct_sq_eq, show 2 * x.1.re = 0 by rw [hx]; ring]
      have hz : octSmul 0 x = 0 := by apply Prod.ext <;> simp [octSmul]
      rw [hz, zero_add]
    have hfsq : octMul (f x) (f x) = octSmul (-octNormSq x) octOne := by
      rw [← hmul, hsq, hfix]
    have hfx := oct_sq_eq (f x)
    rw [hfsq] at hfx
    -- Equate imaginary parts: 2 * (f x).1.re * (f x).imag = 0
    by_cases hr : (f x).1.re = 0
    · exact hr
    · exfalso
      have hc : octSmul (2 * (f x).1.re) (f x) = octSmul (octNormSq (f x) - octNormSq x) octOne := by
        apply Prod.ext
        · have := congrArg Prod.fst hfx
          simp only [octSmul, Prod.fst_add] at this ⊢
          exact QuaternionAlgebra.ext (by
            have h0 := congrArg QuaternionAlgebra.re this
            simp only [q_re_add, q_re_smul,
              q_re_one, smul_eq_mul, mul_one] at h0 ⊢; linarith)
            (by have h0 := congrArg QuaternionAlgebra.imI this
                simp only [q_imI_add, q_imI_smul,
                  q_imI_one, smul_eq_mul, mul_zero, add_zero] at h0 ⊢; linarith)
            (by have h0 := congrArg QuaternionAlgebra.imJ this
                simp only [q_imJ_add, q_imJ_smul,
                  q_imJ_one, smul_eq_mul, mul_zero, add_zero] at h0 ⊢; linarith)
            (by have h0 := congrArg QuaternionAlgebra.imK this
                simp only [q_imK_add, q_imK_smul,
                  q_imK_one, smul_eq_mul, mul_zero, add_zero] at h0 ⊢; linarith)
        · have := congrArg Prod.snd hfx
          simp only [octSmul, Prod.snd_add, smul_zero, add_zero] at this ⊢
          exact QuaternionAlgebra.ext
            (by have h0 := congrArg QuaternionAlgebra.re this
                simp only [octOne, q_re_add, q_re_smul, q_re_zero, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add] at h0 ⊢; exact h0.symm)
            (by have h0 := congrArg QuaternionAlgebra.imI this
                simp only [octOne, q_imI_add, q_imI_smul, q_imI_zero, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add] at h0 ⊢; exact h0.symm)
            (by have h0 := congrArg QuaternionAlgebra.imJ this
                simp only [octOne, q_imJ_add, q_imJ_smul, q_imJ_zero, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add] at h0 ⊢; exact h0.symm)
            (by have h0 := congrArg QuaternionAlgebra.imK this
                simp only [octOne, q_imK_add, q_imK_smul, q_imK_zero, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add] at h0 ⊢; exact h0.symm)
      have h2ne : (2 * (f x).1.re : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hr
      set s := (octNormSq (f x) - octNormSq x) / (2 * (f x).1.re)
      have hf_sc : f x = octSmul s octOne := by
        have := congrArg (octSmul (2 * (f x).1.re)⁻¹) hc
        have hinv : ∀ z : Oct, octSmul (2 * (f x).1.re)⁻¹ (octSmul (2 * (f x).1.re) z) = z := fun z => by
          apply Prod.ext <;> (simp only [octSmul]; rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul])
        rw [hinv] at this
        rw [this]; apply Prod.ext <;> simp [octSmul, smul_smul, s, div_eq_inv_mul]
      have hx_sc : x = octSmul s octOne := hbij.1 (by rw [hf_sc, hfix])
      have hsr : s = 0 := by
        have := congrArg (fun z : Oct => z.1.re) hx_sc
        have hx0 : x.1.re = 0 := hx; simpa [hx0, octSmul, octOne, q_re_smul, q_re_one] using this.symm
      rw [hsr] at hf_sc
      rw [show octSmul 0 octOne = 0 by apply Prod.ext <;> simp [octSmul]] at hf_sc
      exact hr (by rw [hf_sc]; simp [q_re_zero])
  have hdecomp : ∀ x : Oct, x = octSmul x.1.re octOne + (x + octSmul (-x.1.re) octOne) := fun x => by
    apply oct_ext <;> simp [octSmul, octOne, q_re_add, q_imI_add, q_imJ_add, q_imK_add, q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul, q_re_one, q_imI_one, q_imJ_one, q_imK_one, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]
  have hconj : ∀ x : Oct, f (octConj x) = octConj (f x) := by
    intro x
    set y := x + octSmul (-x.1.re) octOne
    have hy : isImagOct y := by simp [isImagOct, y, octSmul, octOne, q_re_add, q_re_smul, q_re_one]
    have hfy : isImagOct (f y) := him y hy
    have hcx : octConj x = octSmul x.1.re octOne + octSmul (-1) y := by
      apply oct_ext <;> simp [octConj, octSmul, octOne, y, q_re_add, q_imI_add, q_imJ_add, q_imK_add, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg, q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul, q_re_one, q_imI_one, q_imJ_one, q_imK_one, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero] <;> ring
    have hfx : f x = octSmul x.1.re octOne + f y := by
      conv_lhs => rw [hdecomp x]
      rw [hadd, hfix]
    have hfcx : f (octConj x) = octSmul x.1.re octOne + octSmul (-1) (f y) := by
      rw [hcx, hadd, hfix, hsmul]
    rw [hfcx, hfx]
    apply oct_ext <;>
      simp [octConj, octSmul, octOne, q_re_add, q_imI_add, q_imJ_add, q_imK_add,
        q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg,
        q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul, q_re_one, q_imI_one, q_imJ_one, q_imK_one, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero, (hfy : (f y).1.re = 0)] <;> (try rw [show (f y).1.re = 0 from hfy]; try norm_num)
  have hnorm : ∀ x : Oct, octNormSq (f x) = octNormSq x := by
    intro x
    have h := oct_mul_conj_self x
    have hf1 := congrArg f h
    rw [hmul, hconj, oct_mul_conj_self, hfix] at hf1
    have := congrArg (fun z : Oct => z.1.re) hf1
    have h1 := this; simp only [octSmul, octOne, q_re_smul, q_re_one, smul_eq_mul, mul_one] at h1; exact h1
  exact ⟨hfix, him, hconj, hnorm⟩

end OMA.P_mo_250715

open OMA.P_mo_250715 OMA.S_mo_250715 in
theorem OMA.solution : type_of% @OMA.S_mo_250715.main := by
  refine ⟨oct_conj_conj, oct_conj_mul, oct_norm_mul, ?_, ?_,
    fun x y => ⟨oct_mul_left_alt x y, oct_mul_right_alt x y, oct_flex x y⟩,
    ?_, oct_aut_props, ?_, ?_, ?_⟩
  · intro x y h0
    have hn : octNormSq x * octNormSq y = 0 := by rw [← oct_norm_mul, h0, (oct_norm_eq 0)]; simp [q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((oct_norm_pos_iff x).mp hx)
    · exact Or.inr ((oct_norm_pos_iff y).mp hy)
  · intro x hx
    dsimp only
    have hne : octNormSq x ≠ 0 := fun h => hx ((oct_norm_pos_iff x).mp h)
    have hsmul_r : ∀ r : ℝ, ∀ a b : Oct, octMul a (octSmul r b) = octSmul r (octMul a b) := by
      intro r a b; apply Prod.ext <;> simp [octMul, octSmul, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
    have hsmul_l : ∀ r : ℝ, ∀ a b : Oct, octMul (octSmul r a) b = octSmul r (octMul a b) := by
      intro r a b; apply Prod.ext <;> simp [octMul, octSmul, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
    constructor
    · rw [hsmul_r, oct_mul_conj_self]; apply Prod.ext <;> simp [octSmul, smul_smul, inv_mul_cancel₀ hne]
    · rw [hsmul_l, oct_conj_mul_self]; apply Prod.ext <;> simp [octSmul, smul_smul, inv_mul_cancel₀ hne]
  · dsimp only
    intro h
    have := congrArg (fun z : Oct => z.2.imK) h
    let e1 : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let e2 : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    have hL : (octMul (octMul (e1, 0) (e2, 0)) (0, 1)).2.imK = (e1 * e2).imK := by
      simp [octMul, q_imK_add, q_imK_zero]
    have hR : (octMul (e1, 0) (octMul (e2, 0) (0, 1))).2.imK = (e2 * e1).imK := by
      simp [octMul, q_imK_add, q_imK_zero]
    have h1 : (e1 * e2).imK = (e2 * e1).imK := by rw [← hL, ← hR]; exact this
    have he1 : e1.re = 0 ∧ e1.imI = 1 ∧ e1.imJ = 0 ∧ e1.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have he2 : e2.re = 0 ∧ e2.imI = 0 ∧ e2.imJ = 1 ∧ e2.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    simp only [q_imK_mul, he1.1, he1.2.1, he1.2.2.1, he1.2.2.2, he2.1, he2.2.1, he2.2.2.1, he2.2.2.2] at h1
    norm_num at h1
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · refine ⟨fun x y h => Prod.ext (by simpa [cdFlip] using congrArg Prod.fst h) (neg_injective (by simpa [cdFlip] using congrArg Prod.snd h)),
        fun x => ⟨cdFlip x, by apply Prod.ext <;> simp [cdFlip]⟩⟩
    · apply Prod.ext <;> simp [cdFlip, octOne]
    · intro x y; apply Prod.ext <;> simp [cdFlip, neg_add, add_comm]
    · intro r x; apply Prod.ext <;> simp [cdFlip, octSmul, smul_neg]
    · intro x y; apply Prod.ext <;> simp [octMul, cdFlip, neg_mul, mul_neg, add_comm]
    · funext x; apply Prod.ext <;> simp [cdFlip]
    · intro h
      have := congrArg (fun f : Oct → Oct => (f (0, 1)).2.re) h
      simp [cdFlip, q_re_neg, q_re_one] at this; norm_num at this
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · have hinv : ∀ x : Oct, octCycle (octCycle (octCycle x)) = x := fun ⟨⟨a0,a1,a2,a3⟩,⟨b0,b1,b2,b3⟩⟩ => rfl
      exact ⟨fun x y h => by have := congrArg (octCycle ∘ octCycle) h; simpa [hinv] using this,
        fun x => ⟨octCycle (octCycle x), hinv x⟩⟩
    · apply oct_ext <;> simp [octCycle, octOne, q_re_qc, q_imI_qc, q_imJ_qc, q_imK_qc, q_re_one, q_imI_one, q_imJ_one, q_imK_one, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]
    · intro ⟨a, b⟩ ⟨c, d⟩; apply oct_ext <;> simp [octCycle, q_re_add, q_imI_add, q_imJ_add, q_imK_add, q_re_qc, q_imI_qc, q_imJ_qc, q_imK_qc]
    · intro r ⟨a, b⟩; apply oct_ext <;> simp [octCycle, octSmul, q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul, q_re_qc, q_imI_qc, q_imJ_qc, q_imK_qc]
    · intro ⟨a, b⟩ ⟨c, d⟩
      apply oct_ext <;>
        (simp only [octCycle, octMul, q_re_qc, q_imI_qc, q_imJ_qc, q_imK_qc, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
          q_re_sub, q_imI_sub, q_imJ_sub,
          q_imK_sub, q_re_add, q_imI_add,
          q_imJ_add, q_imK_add, q_re_mul,
          q_imI_mul, q_imJ_mul, q_imK_mul]; ring)
    · funext ⟨⟨a0,a1,a2,a3⟩,⟨b0,b1,b2,b3⟩⟩; rfl
    · intro h
      have := congrArg (fun f : Oct → Oct => (f (⟨0, 1, 0, 0⟩, 0)).1.imJ) h
      simp [octCycle, quatCycle] at this
    · funext ⟨a, b⟩
      apply oct_ext <;> simp [cdFlip, octCycle, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg, q_re_qc, q_imI_qc, q_imJ_qc, q_imK_qc]
  · intro u hu
    have hun : u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
      rw [← qnorm_def u]; exact hu
    have hu_mul : u * star u = 1 := by
      apply QuaternionAlgebra.ext <;>
        (simp only [q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul,
           q_re_star, q_imI_star, q_imJ_star, q_imK_star,
           q_re_one, q_imI_one, q_imJ_one, q_imK_one]; linarith [hun])
    have hstar_mul : star u * u = 1 := by
      apply QuaternionAlgebra.ext <;>
        (simp only [q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul,
           q_re_star, q_imI_star, q_imJ_star, q_imK_star,
           q_re_one, q_imI_one, q_imJ_one, q_imK_one]; linarith [hun])
    have hinv : ∀ x : Oct, octInner (star u) (octInner u x) = x := fun ⟨a, b⟩ => by
      apply Prod.ext <;> (dsimp only [octInner]; simp only [star_star, ← mul_assoc, hstar_mul, one_mul]; rw [mul_assoc, hstar_mul, mul_one])
    have hinv' : ∀ x : Oct, octInner u (octInner (star u) x) = x := fun ⟨a, b⟩ => by
      apply Prod.ext <;> (dsimp only [octInner]; simp only [star_star, ← mul_assoc, hu_mul, one_mul]; rw [mul_assoc, hu_mul, mul_one])
    refine ⟨⟨Function.LeftInverse.injective hinv, Function.RightInverse.surjective hinv'⟩,
      ?_, ?_, ?_, ?_⟩
    · apply Prod.ext <;> simp [octInner, octOne, hu_mul]
    · intro ⟨a, b⟩ ⟨c, d⟩; apply Prod.ext <;> simp [octInner, mul_add, add_mul]
    · intro r ⟨a, b⟩; apply Prod.ext <;> simp [octInner, octSmul, mul_smul_comm, smul_mul_assoc]
    · intro ⟨a, b⟩ ⟨c, d⟩
      apply Prod.ext
      · simp only [octInner, octMul, mul_sub, sub_mul, star_mul, star_star]
        congr 1
        · calc u * (a * c) * star u = u * a * (star u * u) * c * star u := by
                rw [hstar_mul]; simp [mul_assoc]
            _ = (u * a * star u) * (u * c * star u) := by simp only [mul_assoc]
        · calc u * (star d * b) * star u = u * (star d * (1 * (b * star u))) := by simp only [mul_assoc, one_mul]
            _ = u * (star d * ((star u * u) * (b * star u))) := by rw [hstar_mul]
            _ = (u * (star d * star u)) * (u * b * star u) := by simp only [mul_assoc]
      · simp only [octInner, octMul, mul_add, add_mul, star_mul, star_star]
        congr 1
        · calc u * (d * a) * star u = u * (d * (1 * (a * star u))) := by simp only [mul_assoc, one_mul]
            _ = u * (d * ((star u * u) * (a * star u))) := by rw [hstar_mul]
            _ = (u * d * star u) * (u * a * star u) := by simp only [mul_assoc]
        · calc u * (b * star c) * star u = u * (b * (1 * (star c * star u))) := by simp only [mul_assoc, one_mul]
            _ = u * (b * ((star u * u) * (star c * star u))) := by rw [hstar_mul]
            _ = (u * b * star u) * (u * (star c * star u)) := by simp only [mul_assoc]
