import OMAStatements.S_mo_480547
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.NumberTheory.Real.Irrational

theorem OMA.solution : type_of% @OMA.S_mo_480547.main := by
  constructor
  · intro f hf c x
    exact map_real_smul f hf c x
  · intro f hf x
    let g : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp f
    have h : (f (Real.sqrt 2 * x) : ℝ) = Real.sqrt 2 * (f x : ℝ) :=
      map_real_smul g hf (Real.sqrt 2) x
    by_contra hx
    apply irrational_sqrt_two
    refine ⟨f (Real.sqrt 2 * x) / f x, ?_⟩
    rw [Rat.cast_div, div_eq_iff (Rat.cast_ne_zero.mpr hx)]
    exact h
