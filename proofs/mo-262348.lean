import OMAStatements.S_mo_262348
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open OMA.S_mo_262348

/-- A finite-order complex matrix of determinant one that fixes a nonzero vector in
dimension two is the identity. -/
private theorem eq_one_of_finite_order_of_fixed_vector
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (hg : IsOfFinOrder g)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) (hfix : (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = v) :
    g = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := g
  have hdet : A.det = 1 := g.det_coe
  have hroot : A.charpoly.eval 1 = 0 := by
    rw [Matrix.eval_charpoly, map_one]
    exact Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨v, hv, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]⟩
  have htrace : A.trace = 2 := by
    rw [Matrix.charpoly_fin_two, hdet] at hroot
    simp at hroot
    linear_combination -hroot
  have hchar : A.charpoly = (Polynomial.X - 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two, hdet, htrace, map_one, Polynomial.C_ofNat]
    ring
  let N := A - 1
  have hN : N * N = 0 := by
    have h := A.aeval_self_charpoly
    rw [hchar] at h
    simpa [N, pow_two] using h
  have hA : A = 1 + N := by simp [N]
  have hpow (k : ℕ) : A ^ k = 1 + (k : ℂ) • N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, hA]
      simp [add_mul, mul_add, hN, Nat.cast_succ, add_smul, add_comm, add_left_comm]
  obtain ⟨n, hn, hgn⟩ := hg.exists_pow_eq_one
  have hnA : A ^ n = 1 := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ =>
    (x : Matrix (Fin 2) (Fin 2) ℂ)) hgn
  have hsmul : (n : ℂ) • N = 0 := by
    rw [hpow n] at hnA
    exact add_left_cancel (hnA.trans (add_zero 1).symm)
  have hzero : N = 0 := (smul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  exact Subtype.ext (sub_eq_zero.mp hzero)

theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  intro G hG hnontrivial
  let : Finite G := hG
  rintro ⟨S, hreflection, hclosure⟩
  have hempty : S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hsG : s ∈ G := by
      rw [← hclosure]
      exact Subgroup.subset_closure hs
    let t : G := ⟨s, hsG⟩
    have htOrder : IsOfFinOrder t := isOfFinOrder_of_finite t
    have hsOrder : IsOfFinOrder s := by
      change IsOfFinOrder (G.subtype t)
      exact G.subtype.isOfFinOrder htOrder
    obtain ⟨hne, v, hv, hfix⟩ := hreflection s hs
    exact hne (eq_one_of_finite_order_of_fixed_vector s hsOrder hv hfix)
  apply hnontrivial
  rw [← hclosure, hempty, Subgroup.closure_empty]
