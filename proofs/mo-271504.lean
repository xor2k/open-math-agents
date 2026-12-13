import OMAStatements.S_mo_271504
import Mathlib.Tactic.LinearCombination

open scoped Matrix
open Matrix
open OMA.S_mo_271504

namespace OMA.CayleyProof

private theorem ext₂ {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h10, h11]

private noncomputable def cayley (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let x := A 0 0
  let y := A 0 1
  let z := A 1 0
  let w := A 1 1
  !![⟨(x + w) / 2, (z - y) / 2⟩, ⟨(x - w) / 2, (z + y) / 2⟩;
     ⟨(x - w) / 2, -(z + y) / 2⟩, ⟨(x + w) / 2, -(z - y) / 2⟩]

private def recover (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := B 0 0
  let b := B 0 1
  !![a.re + b.re, b.im - a.im; a.im + b.im, a.re - b.re]

private theorem cayley_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    cayley (A * B) = cayley A * cayley B := by
  apply ext₂ <;> apply Complex.ext <;>
    simp [cayley, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

private theorem cayley_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (cayley A).det = (A.det : ℂ) := by
  apply Complex.ext <;>
    simp [cayley, Matrix.det_fin_two, sub_eq_add_neg, Complex.mul_re, Complex.mul_im] <;> ring

private theorem recover_cayley (A : Matrix (Fin 2) (Fin 2) ℝ) :
    recover (cayley A) = A := by
  apply ext₂ <;> simp [recover, cayley] <;> ring

private theorem cayley_recover (B : Matrix (Fin 2) (Fin 2) ℂ)
    (h₁ : star (B 0 0) = B 1 1) (h₂ : star (B 0 1) = B 1 0) :
    cayley (recover B) = B := by
  apply ext₂
  all_goals
    try rw [← h₁]
    try rw [← h₂]
    apply Complex.ext <;> simp [recover, cayley, Complex.star_def]
    ring

private theorem cayley_star (A : Matrix (Fin 2) (Fin 2) ℝ) :
    star (cayley A 0 0) = cayley A 1 1 ∧ star (cayley A 0 1) = cayley A 1 0 := by
  constructor <;> apply Complex.ext <;> simp [cayley, Complex.star_def] <;> ring

private def adj (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![B 1 1, -B 0 1; -B 1 0, B 0 0]

private theorem mul_adj (B : Matrix (Fin 2) (Fin 2) ℂ) (h : B.det = 1) :
    B * adj B = 1 := by
  rw [Matrix.det_fin_two] at h
  apply ext₂ <;> simp [adj, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | (ring; done) | linear_combination h

private theorem adj_mul (B : Matrix (Fin 2) (Fin 2) ℂ) (h : B.det = 1) :
    adj B * B = 1 := by
  rw [Matrix.det_fin_two] at h
  apply ext₂ <;> simp [adj, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | (ring; done) | linear_combination h

private theorem preserves_iff (B : Matrix (Fin 2) (Fin 2) ℂ) (h : B.det = 1) :
    Bᴴ * hermForm * B = hermForm ↔
      star (B 0 0) = B 1 1 ∧ star (B 0 1) = B 1 0 := by
  constructor
  · intro hp
    have he : Bᴴ * hermForm = hermForm * adj B := by
      calc
        Bᴴ * hermForm = (Bᴴ * hermForm * B) * adj B := by
          rw [Matrix.mul_assoc, mul_adj B h, Matrix.mul_one]
        _ = hermForm * adj B := by rw [hp]
    constructor
    · simpa [adj, hermForm, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) he
    · simpa [adj, hermForm, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) he
  · rintro ⟨h₁, h₂⟩
    have he : Bᴴ * hermForm = hermForm * adj B := by
      apply ext₂ <;> simp [adj, hermForm, Matrix.mul_apply, Fin.sum_univ_two, ← h₁, ← h₂]
    rw [he, Matrix.mul_assoc, adj_mul B h, Matrix.mul_one]

private noncomputable def forward (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : SU11 := by
  have hd : (cayley A.1).det = 1 := by rw [cayley_det, A.2, Complex.ofReal_one]
  exact ⟨⟨cayley A.1, hd⟩, (preserves_iff _ hd).2 (cayley_star _)⟩

private def backward (B : SU11) : Matrix.SpecialLinearGroup (Fin 2) ℝ := by
  have hs := (preserves_iff B.1.1 B.1.2).1 B.2
  refine ⟨recover B.1.1, Complex.ofReal_injective ?_⟩
  rw [← cayley_det, cayley_recover _ hs.1 hs.2, B.1.2, Complex.ofReal_one]

end OMA.CayleyProof

theorem OMA.solution : type_of% @OMA.S_mo_271504.main := by
  open OMA.CayleyProof in
  refine ⟨{ toFun := forward
            invFun := backward
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ }⟩
  · intro A
    apply Subtype.ext
    exact recover_cayley A.1
  · intro B
    apply Subtype.ext
    apply Subtype.ext
    have hs := (preserves_iff B.1.1 B.1.2).1 B.2
    exact cayley_recover _ hs.1 hs.2
  · intro A B
    apply Subtype.ext
    apply Subtype.ext
    exact cayley_mul A.1 B.1
