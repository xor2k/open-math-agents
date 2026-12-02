import OMAStatements.S_mo_495297
import Mathlib

namespace OMA.H495297
open OMA.S_mo_495297 Polynomial Complex

noncomputable def P : ℚ[X] := X ^ 2

lemma evP (z : ℂ) : (pc P).eval z = z ^ 2 := by simp [pc, P]

noncomputable def negσ : Equiv.Perm (Fiber P 1) where
  toFun z := ⟨-z.1, by rw [evP, neg_sq, ← evP]; exact z.2⟩
  invFun z := ⟨-z.1, by rw [evP, neg_sq, ← evP]; exact z.2⟩
  left_inv z := by simp
  right_inv z := by simp

noncomputable def loop : Path (1 : ℂ) 1 where
  toFun t := exp (2 * Real.pi * I * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    simp only [Set.Icc.coe_one, ofReal_one, mul_one]
    exact exp_two_pi_mul_I

noncomputable def lift (z : ℂ) : Path z (-z) where
  toFun t := z * exp (Real.pi * I * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [exp_pi_mul_I]

lemma isMon : IsMonodromy P 1 negσ := by
  refine ⟨loop, ?_, fun z => ⟨lift z.1, fun t => ?_⟩⟩
  · intro t ⟨w, hw, hv⟩
    have h0 : w = 0 := by
      simpa [pc, P] using hw
    subst h0
    simp [evP] at hv
    exact exp_ne_zero _ hv.symm
  · show (pc P).eval (z.1 * exp (Real.pi * I * (t : ℝ))) = exp (2 * Real.pi * I * (t : ℝ))
    rw [evP, mul_pow, ← exp_nat_mul]
    have := z.2
    rw [evP] at this
    rw [this, one_mul]
    congr 1
    push_cast
    ring

end OMA.H495297

open OMA.S_mo_495297 OMA.H495297 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495297.main) := by
  intro h
  have hdeg : 1 ≤ P.natDegree := by simp [P]
  have hb : (1 : ℂ) ∉ critVal P := by
    rintro ⟨w, hw, hv⟩
    have h0 : w = 0 := by simpa [pc, P] using hw
    subst h0
    simp [evP] at hv
  obtain ⟨e⟩ := h P hdeg 1 hb
  have hspl : P.Splits := by
    simp [P]
  have : Unique P.Gal := Polynomial.Gal.uniqueGalOfSplits _ hspl
  let g : monodromyGroup P 1 := ⟨negσ, Subgroup.subset_closure isMon⟩
  have : g = 1 := e.injective (Subsingleton.elim _ _)
  have h1 : negσ ⟨1, by rw [evP]; norm_num⟩ = ⟨1, by rw [evP]; norm_num⟩ := by
    have := congrArg (fun x : monodromyGroup P 1 => (x : Equiv.Perm (Fiber P 1))) this
    simp only [g] at this
    rw [this]; rfl
  have := congrArg Subtype.val h1
  simp [negσ] at this
  norm_num at this
