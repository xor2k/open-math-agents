import OMAStatements.S_mo_444600
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open MeasureTheory OMA.S_mo_444600

theorem OMA.solution : type_of% @OMA.S_mo_444600.main := by
  intro a b fa fb q hq
  have symmQ (u v : ℝ → ℝ) :
      robinForm a b fa fb q u v = robinForm a b fa fb q v u := by
    unfold robinForm
    have e : (fun x => deriv u x * deriv v x + q x * u x * v x) =
        (fun x => deriv v x * deriv u x + q x * v x * u x) := by
      funext x
      ring
    rw [e]
    ring
  have green (u v : ℝ → ℝ) (hu : RegularOn a b u) (hv : RegularOn a b v)
      (bc : RobinBC a b fa fb u) :
      (∫ x in a..b, schrodingerOp q u x * v x) = robinForm a b fa fb q u v := by
    obtain ⟨_, du, cu, cu', cu''⟩ := hu
    obtain ⟨dv, _, cv, cv', _⟩ := hv
    let F := fun x => deriv u x * deriv v x + q x * u x * v x
    let G := fun x => deriv (deriv u) x * v x + deriv u x * deriv v x
    have hF : IntervalIntegrable F volume a b :=
      ((cu'.mul cv').add ((hq.mul cu).mul cv)).intervalIntegrable
    have hG : IntervalIntegrable G volume a b :=
      ((cu''.mul cv).add (cu'.mul cv')).intervalIntegrable
    have d (x) (hx : x ∈ Set.uIcc a b) :
        HasDerivAt (fun t => deriv u t * v t) (G x) x :=
      (du x hx).hasDerivAt.mul (dv x hx).hasDerivAt
    calc
      _ = ∫ x in a..b, F x - G x := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [F, G, schrodingerOp]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub hF hG,
          intervalIntegral.integral_eq_sub_of_hasDerivAt d hG]
        unfold robinForm
        dsimp [F]
        rw [bc.1, ← bc.2]
        ring
  have eigen (u v : ℝ → ℝ) (l : ℝ) (hu : RegularOn a b u) (hv : RegularOn a b v)
      (bc : RobinBC a b fa fb u)
      (he : ∀ x ∈ Set.uIcc a b, schrodingerOp q u x = l * u x) :
      robinForm a b fa fb q u v = l * ∫ x in a..b, u x * v x := by
    rw [← green u v hu hv bc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp
    rw [he x hx, mul_assoc]
  refine ⟨symmQ, green, ?_, ?_⟩
  · intro u l hu bc he hn
    apply (eq_div_iff hn).2
    simp only [pow_two, eigen u u l hu hu bc he]
  · intro u v l m hu hv bu bv eu ev hne
    have e := symmQ u v
    rw [eigen u v l hu hv bu eu, eigen v u m hv hu bv ev,
      show (fun x => v x * u x) = (fun x => u x * v x) from funext fun x => mul_comm _ _] at e
    exact (mul_eq_zero.mp (show (l - m) * (∫ x in a..b, u x * v x) = 0 by
      rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hne)
