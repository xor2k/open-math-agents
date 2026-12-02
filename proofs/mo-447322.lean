import OMAStatements.S_mo_447322
import Mathlib

open scoped ContDiff
open Matrix

namespace OMA

private noncomputable def schur {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ

private lemma completeSquare {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hA : A.IsHermitian) (ha : A 0 0 ≠ 0) (x : Fin (m + 1) → ℝ) :
    x ⬝ᵥ (A *ᵥ x) =
      A 0 0 * (x 0 + (∑ j : Fin m, A 0 j.succ * x j.succ) / A 0 0) ^ 2 +
      (fun i : Fin m => x i.succ) ⬝ᵥ (schur A *ᵥ (fun i => x i.succ)) := by
  let s := ∑ j : Fin m, A 0 j.succ * x j.succ
  let t (i : Fin m) := ∑ j : Fin m, A i.succ j.succ * x j.succ
  have hsym (i : Fin m) : A i.succ 0 = A 0 i.succ := by
    simpa using hA.apply 0 i.succ
  have hs : ∑ i : Fin m, x i.succ * A i.succ 0 = s := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hsym, mul_comm]
  have hrow (i : Fin (m + 1)) :
      (A *ᵥ x) i = A i 0 * x 0 + ∑ j : Fin m, A i j.succ * x j.succ := by
    exact Fin.sum_univ_succ (fun j => A i j * x j)
  have hschur (i : Fin m) :
      (schur A *ᵥ (fun j => x j.succ)) i = t i - A i.succ 0 / A 0 0 * s := by
    simp only [mulVec, dotProduct, schur, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, Finset.mul_sum, s, t]
  have hfull : x ⬝ᵥ (A *ᵥ x) =
      x 0 * (A 0 0 * x 0 + s) + (s * x 0 + ∑ i : Fin m, x i.succ * t i) := by
    rw [dotProduct, Fin.sum_univ_succ, hrow 0]
    change x 0 * (A 0 0 * x 0 + s) + ∑ i : Fin m, x i.succ * (A *ᵥ x) i.succ = _
    simp only [hrow, t, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hs]
  have hrest : (fun i : Fin m => x i.succ) ⬝ᵥ (schur A *ᵥ (fun i => x i.succ)) =
      (∑ i : Fin m, x i.succ * t i) - s / A 0 0 * s := by
    simp only [dotProduct, hschur, mul_sub, Finset.sum_sub_distrib, div_eq_mul_inv,
      ← mul_assoc, ← Finset.sum_mul, hs]
  rw [hfull, hrest]
  change x 0 * (A 0 0 * x 0 + s) + (s * x 0 + ∑ i : Fin m, x i.succ * t i) =
    A 0 0 * (x 0 + s / A 0 0) ^ 2 + ((∑ i : Fin m, x i.succ * t i) - s / A 0 0 * s)
  field_simp
  ring

private lemma schur_posDef {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosDef) : (schur A).PosDef := by
  have ha : A 0 0 ≠ 0 := hA.diag_pos.ne'
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext ?_) ?_
  · intro i j
    rw [star_trivial, schur, schur]
    have hsym (k l : Fin (m + 1)) : A k l = A l k := by
      simpa using hA.isHermitian.apply l k
    rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
    ring
  · intro v hv
    let x : Fin (m + 1) → ℝ := Fin.cons (-(∑ j : Fin m, A 0 j.succ * v j) / A 0 0) v
    have hx : x ≠ 0 := by
      intro hx
      apply hv
      funext i
      simpa [x] using congrFun hx i.succ
    have hp := hA.dotProduct_mulVec_pos hx
    rw [star_trivial, completeSquare A hA.isHermitian ha] at hp
    simpa [x, neg_div] using hp

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_447322.main := by
  intro n m
  induction m with
  | zero =>
    intro u H hu hH hp
    refine ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun z => ?_⟩
    simp [dotProduct]
  | succ m ih =>
    intro u H hu hH hp
    let a (z : Fin n → ℝ) := H z 0 0
    let s (z : Fin n → ℝ) := ∑ j : Fin m, H z 0 j.succ * u z j.succ
    let v (z : Fin n → ℝ) (i : Fin m) := u z i.succ
    have ha (z : Fin n → ℝ) : 0 < a z := (hp z).diag_pos
    have ha' (z : Fin n → ℝ) : a z ≠ 0 := (ha z).ne'
    have hS (i j : Fin m) : ContDiff ℝ ω (fun z => schur (H z) i j) :=
      (hH i.succ j.succ).sub (((hH i.succ 0).div (hH 0 0) ha').mul (hH 0 j.succ))
    obtain ⟨g, hg, hq⟩ := ih v (fun z => schur (H z)) (fun i => hu i.succ)
      hS (fun z => schur_posDef (hp z))
    let g₀ (z : Fin n → ℝ) := Real.sqrt (a z) * (u z 0 + s z / a z)
    have hs : ContDiff ℝ ω s := ContDiff.sum (fun j _ => (hH 0 j.succ).mul (hu j.succ))
    have hg₀ : ContDiff ℝ ω g₀ :=
      ((hH 0 0).sqrt ha').mul ((hu 0).add (hs.div (hH 0 0) ha'))
    refine ⟨Fin.cons g₀ g, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun i => ?_) k
      · simpa using hg₀
      · simpa using hg i
    · intro z
      rw [completeSquare (H z) (hp z).isHermitian (ha' z) (u z), hq z, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, g₀, mul_pow, Real.sq_sqrt (ha z).le, a, s]
