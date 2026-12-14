import OMAStatements.S_mo_112241
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Tactic.Ring

open Polynomial Matrix
namespace Nagao
variable {F : Type} [Field F]

abbrev G (R : Type) [CommRing R] := GeneralLinearGroup (Fin 2) R

def Good (d : ℕ) (A : G F[X]) : Prop :=
  ∀ j, (A 0 j).natDegree ≤ (A 1 j).natDegree + d

lemma step (d : ℕ) (A B : G F[X]) (ha : Good d A)
    (hb : ∀ i j, (B i j).natDegree ≤ d) : Good d (A * B) := by
  have hu : IsUnit A.val.det := (GeneralLinearGroup.det A).isUnit
  obtain ⟨k, hk⟩ : ∃ k, A 1 k ≠ 0 := by
    by_contra! h
    apply hu.ne_zero
    rw [det_fin_two]
    simp [h]
  intro j
  have hc : ((A * B) 0 j * A 1 k - (A * B) 1 j * A 0 k).natDegree ≤ d := by
    have hd := natDegree_eq_zero_of_isUnit hu
    change ((A.val * B.val) 0 j * A.val 1 k - (A.val * B.val) 1 j * A.val 0 k).natDegree ≤ d
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [show (A.val * B.val) 0 j * A.val 1 0 - (A.val * B.val) 1 j * A.val 0 0 =
          -(A.val.det * B.val 1 j) by
            simp only [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
            ring, natDegree_neg]
      exact natDegree_mul_le.trans (by rw [hd, zero_add]; exact hb 1 j)
    · rw [show (A.val * B.val) 0 j * A.val 1 1 - (A.val * B.val) 1 j * A.val 0 1 =
          A.val.det * B.val 0 j by
            simp only [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
            ring]
      exact natDegree_mul_le.trans (by rw [hd, zero_add]; exact hb 0 j)
  by_cases hz : (A * B) 0 j = 0
  · simp [hz]
  have hl := natDegree_add_le ((A * B) 0 j * A 1 k - (A * B) 1 j * A 0 k)
    ((A * B) 1 j * A 0 k)
  rw [sub_add_cancel, natDegree_mul hz hk] at hl
  have hm := natDegree_mul_le (p := (A * B) 1 j) (q := A 0 k)
  have := ha k
  omega

end Nagao

open Nagao

theorem OMA.solution : type_of% @OMA.S_mo_112241.main := by
  intro F _ m hm h
  classical
  obtain ⟨s, hs⟩ := Monoid.fg_def.mp (Group.fg_iff_monoid_fg.mp h)
  let f : MvPolynomial (Fin m) F →+* F[X] :=
    (MvPolynomial.aeval (fun _ : Fin m => (X : F[X]))).toRingHom
  let φ : G (MvPolynomial (Fin m) F) →* G F[X] := GeneralLinearGroup.map f
  let D := fun g : G (MvPolynomial (Fin m) F) =>
    Finset.univ.sup fun i => Finset.univ.sup fun j => (φ g i j).natDegree
  let d := s.sup D
  have hall : ∀ g, Good d (φ g) := by
    intro g
    have hg : g ∈ Submonoid.closure (↑s : Set (G (MvPolynomial (Fin m) F))) := by
      rw [hs]
      trivial
    induction hg using Submonoid.closure_induction_right with
    | one =>
      rw [map_one]
      intro j
      change ((1 : Matrix (Fin 2) (Fin 2) F[X]) 0 j).natDegree ≤ _
      simp [Matrix.one_apply]
      split <;> simp
    | mul_right x hx y hy ih =>
      rw [map_mul]
      apply step d _ _ ih
      intro i j
      exact le_trans (Finset.le_sup (f := fun j => (φ y i j).natDegree) (Finset.mem_univ j))
        (le_trans (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (φ y i j).natDegree)
          (Finset.mem_univ i)) (Finset.le_sup (f := D) (show y ∈ s from hy)))
  let t : MvPolynomial (Fin m) F := MvPolynomial.X ⟨0, hm⟩
  let u : G (MvPolynomial (Fin m) F) :=
    GeneralLinearGroup.mk'' !![1, t ^ (d + 1); 0, 1] (by simp [det_fin_two])
  have hu := hall u 1
  change (f (t ^ (d + 1))).natDegree ≤ (f 1).natDegree + d at hu
  have ht : f t = X := MvPolynomial.aeval_X _ _
  simp [map_pow, ht] at hu
