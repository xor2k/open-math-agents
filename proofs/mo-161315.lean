import OMAStatements.S_mo_161315
import Mathlib
open OMA.S_mo_161315
open MeasureTheory Set

namespace Counter161315
abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def v (a b c : ℝ) : E := WithLp.toLp 2 ![a,b,c]
noncomputable abbrev x (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i
@[simp] lemma vo (a b c : ℝ) : (v a b c).ofLp = ![a,b,c] := rfl
@[simp] lemma v0 (a b c : ℝ) : x 0 (v a b c) = a := rfl
@[simp] lemma v1 (a b c : ℝ) : x 1 (v a b c) = b := rfl
@[simp] lemma v2 (a b c : ℝ) : x 2 (v a b c) = c := rfl
lemma ve {p q : E} (h0 : x 0 p = x 0 q) (h1 : x 1 p = x 1 q)
    (h2 : x 2 p = x 2 q) : p = q := by
  ext i
  fin_cases i <;> assumption
lemma vn (p : E) : ‖p‖ ^ 2 = x 0 p ^ 2 + x 1 p ^ 2 + x 2 p ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
lemma vi (p q : E) : inner ℝ p q = x 0 p * x 0 q + x 1 p * x 1 q + x 2 p * x 2 q := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring
noncomputable def basis (i : Fin 3) : E := WithLp.toLp 2 (fun j => if i = j then 1 else 0)
@[simp] lemma xbo (i j : Fin 3) : (basis j).ofLp i = if j = i then 1 else 0 := rfl
@[simp] lemma xb (i j : Fin 3) : x i (basis j) = if j = i then 1 else 0 := rfl
lemma coord_grad (f : E → ℝ) (p : E) (i : Fin 3) :
    x i (gradient f p) = fderiv ℝ f p (basis i) := by
  have hh : inner ℝ (gradient f p) (basis i) = fderiv ℝ f p (basis i) := by
    change (InnerProductSpace.toDual ℝ E ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f p))) (basis i) = _
    exact congrArg (fun l : E →L[ℝ] ℝ => l (basis i))
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply _)
  rw [← hh, vi]
  fin_cases i <;> norm_num [basis, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide] <;> rfl

lemma cd_x {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → E} {k : WithTop ℕ∞} (h : ContDiff ℝ k f) (i : Fin 3) :
    ContDiff ℝ k (fun t => x i (f t)) := (x i).contDiff.comp h
lemma d_x {f : ℝ → E} (t : ℝ) (i : Fin 3) (h : DifferentiableAt ℝ f t) :
    deriv (fun s => x i (f s)) t = x i (deriv f t) :=
  ((x i).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv
lemma cd_v {k : WithTop ℕ∞} {a b c : ℝ → ℝ}
    (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) (hc : ContDiff ℝ k c) :
    ContDiff ℝ k (fun t => v (a t) (b t) (c t)) := by
  have he : (fun t => v (a t) (b t) (c t)) =
      fun t => a t • v 1 0 0 + b t • v 0 1 0 + c t • v 0 0 1 := by
    funext t
    apply ve <;> simp
  rw [he]
  fun_prop
noncomputable def T : ℝ := 2 * Real.pi
noncomputable def g (t : ℝ) : E := v t 0 0
def k (i : Fin 3) : ℤ := if i = 0 then 1 else 0
lemma Tp : 0 < T := by unfold T; positivity
lemma gd : ContDiff ℝ (⊤ : ℕ∞) g := cd_v contDiff_id contDiff_const contDiff_const
@[simp] lemma dg (t : ℝ) : deriv g t = v 1 0 0 := by
  apply ve <;> rw [← d_x t _ (gd.differentiable (by simp) t)] <;>
    simp [g, show (fun s : ℝ => s) = id from rfl]
lemma gp (t : ℝ) : g (t + T) = g t + latticeVec k := by
  apply ve <;> norm_num [g, T, latticeVec, k, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide] <;> rfl

noncomputable def A (p : E) : ℝ :=
  (-Real.sin (x 0 p) * ((Real.sin (x 1 p))^2 - (Real.sin (x 2 p))^2) +
    2 * Real.cos (x 0 p) * Real.sin (x 1 p) * Real.sin (x 2 p)) / 4
noncomputable def B (p : E) : ℝ :=
  Real.cos (x 1 p) * (Real.cos (x 0 p) * Real.sin (x 1 p) +
    Real.sin (x 0 p) * Real.sin (x 2 p)) / 2
noncomputable def C (p : E) : ℝ :=
  Real.cos (x 2 p) * (Real.sin (x 0 p) * Real.sin (x 1 p) -
    Real.cos (x 0 p) * Real.sin (x 2 p)) / 2
noncomputable def F (p : E) : ℝ :=
  (Real.cos (x 0 p) * ((Real.sin (x 1 p))^2 - (Real.sin (x 2 p))^2) +
    2 * Real.sin (x 0 p) * Real.sin (x 1 p) * Real.sin (x 2 p)) / 4
noncomputable def V (p : E) : ℝ := - A p - (A p ^ 2 + B p ^ 2 + C p ^ 2) / 2

noncomputable def D (f : E → ℝ) (p w : E) := fderiv ℝ f p w
lemma d_add {f h : E → ℝ} {p w : E} (hf : DifferentiableAt ℝ f p)
    (hh : DifferentiableAt ℝ h p) : D (fun q => f q + h q) p w = D f p w + D h p w := by
  simp [D, ← Pi.add_def, fderiv_add hf hh]
lemma d_sub {f h : E → ℝ} {p w : E} (hf : DifferentiableAt ℝ f p)
    (hh : DifferentiableAt ℝ h p) : D (fun q => f q - h q) p w = D f p w - D h p w := by
  simp [D, ← Pi.sub_def, fderiv_sub hf hh]
lemma d_mul {f h : E → ℝ} {p w : E} (hf : DifferentiableAt ℝ f p)
    (hh : DifferentiableAt ℝ h p) : D (fun q => f q * h q) p w = f p * D h p w + h p * D f p w := by
  rw [D, ← Pi.mul_def, fderiv_mul hf hh]
  rfl
lemma d_neg {f : E → ℝ} {p w : E} (hf : DifferentiableAt ℝ f p) :
    D (fun q => -f q) p w = -D f p w := by
  simp [D, ← Pi.neg_def, fderiv_neg]
lemma d_pow {f : E → ℝ} {p w : E} (hf : DifferentiableAt ℝ f p) :
    D (fun q => f q ^ 2) p w = 2 * f p * D f p w := by
  rw [D, ← Pi.pow_def, fderiv_pow 2 hf]
  simp [D, two_mul]
lemma d_const (a : ℝ) (p w : E) : D (fun _ => a) p w = 0 := by simp [D]
lemma d_div {f : E → ℝ} {p w : E} (a : ℝ) (hf : DifferentiableAt ℝ f p) :
    D (fun q => f q / a) p w = D f p w / a := by
  simp [div_eq_mul_inv, d_mul hf (differentiableAt_const _), d_const, mul_comm]
lemma d_sin (i : Fin 3) (p w : E) :
    D (fun q => Real.sin (x i q)) p w = Real.cos (x i p) * x i w := by
  change fderiv ℝ (Real.sin ∘ ⇑(x i)) p w = _
  rw [((Real.hasDerivAt_sin _).comp_hasFDerivAt p (x i).hasFDerivAt).fderiv]
  rfl
lemma d_cos (i : Fin 3) (p w : E) :
    D (fun q => Real.cos (x i q)) p w = -Real.sin (x i p) * x i w := by
  change fderiv ℝ (Real.cos ∘ ⇑(x i)) p w = _
  rw [((Real.hasDerivAt_cos _).comp_hasFDerivAt p (x i).hasFDerivAt).fderiv]
  rfl

lemma cdV : ContDiff ℝ (⊤ : ℕ∞) V := by
  unfold V A B C
  fun_prop
lemma dF (p w : E) :
    D F p w = A p * x 0 w + B p * x 1 w + C p * x 2 w := by
  unfold F A B C
  simp (disch := fun_prop) only [d_div, d_add, d_sub, d_mul, d_pow, d_const, d_sin, d_cos]
  ring
lemma gradg (t : ℝ) : gradient V (g t) = 0 := by
  apply ve <;> rw [coord_grad] <;> change D V (g t) _ = 0 <;>
    unfold V A B C <;>
    simp (disch := fun_prop) only [d_div, d_add, d_sub, d_mul, d_neg, d_pow, d_const, d_sin, d_cos] <;>
    simp [g]

noncomputable def a0 (p : E) : ℝ :=
  (-Real.cos (x 0 p) * ((Real.sin (x 1 p))^2 - (Real.sin (x 2 p))^2) -
    2 * Real.sin (x 0 p) * Real.sin (x 1 p) * Real.sin (x 2 p)) / 4
noncomputable def a1 (p : E) : ℝ :=
  Real.cos (x 1 p) * (-Real.sin (x 0 p) * Real.sin (x 1 p) +
    Real.cos (x 0 p) * Real.sin (x 2 p)) / 2
noncomputable def a2 (p : E) : ℝ :=
  Real.cos (x 2 p) * (Real.cos (x 0 p) * Real.sin (x 1 p) +
    Real.sin (x 0 p) * Real.sin (x 2 p)) / 2

lemma dA (p w : E) : D A p w = a0 p * x 0 w + a1 p * x 1 w + a2 p * x 2 w := by
  unfold A a0 a1 a2
  simp (disch := fun_prop) only [d_div, d_add, d_sub, d_mul, d_neg, d_pow, d_const, d_sin, d_cos]
  ring

noncomputable def S1 (t : ℝ) (u w : ℝ) := (Real.cos t * u + Real.sin t * w) / 2
noncomputable def S2 (t : ℝ) (u w : ℝ) := (Real.sin t * u - Real.cos t * w) / 2
noncomputable def P1 (t : ℝ) (u w : ℝ) := (-Real.sin t * u + Real.cos t * w) / 2
noncomputable def P2 (t : ℝ) (u w : ℝ) := (Real.cos t * u + Real.sin t * w) / 2

lemma tableD (t : ℝ) (w : E) :
    D A (g t) w = 0 ∧ D B (g t) w = S1 t (x 1 w) (x 2 w) ∧
    D C (g t) w = S2 t (x 1 w) (x 2 w) ∧ D a0 (g t) w = 0 ∧
    D a1 (g t) w = P1 t (x 1 w) (x 2 w) ∧ D a2 (g t) w = P2 t (x 1 w) (x 2 w) := by
  unfold A B C a0 a1 a2 S1 S2 P1 P2
  simp (disch := fun_prop) only [d_div, d_add, d_sub, d_mul, d_neg, d_pow, d_const, d_sin, d_cos]
  simp [g] <;> ring

lemma dcD {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (w : E) :
    ContDiff ℝ 1 (fun p => D f p w) :=
  (hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

lemma hcoord (i : Fin 3) (t : ℝ) (w : E) :
    x i (fderiv ℝ (gradient V) (g t) w) =
      D (fun p => D V p (basis i)) (g t) w := by
  have hd : DifferentiableAt ℝ (gradient V) (g t) :=
    ((InnerProductSpace.toDual ℝ E).symm.differentiable.comp
      ((cdV.fderiv_right (m := 1) (by decide)).differentiable (by simp))) (g t)
  unfold D
  simp only [← coord_grad]
  have hh := ((x i).hasFDerivAt.comp (g t) hd.hasFDerivAt).fderiv
  exact (congrArg (fun L : E →L[ℝ] ℝ => L w) hh).symm

lemma dv (p w : E) : D V p w =
    -D A p w - (A p * D A p w + B p * D B p w + C p * D C p w) := by
  unfold V
  have hA : DifferentiableAt ℝ A p := by unfold A; fun_prop
  have hB : DifferentiableAt ℝ B p := by unfold B; fun_prop
  have hC : DifferentiableAt ℝ C p := by unfold C; fun_prop
  simp (disch := fun_prop) only [d_div, d_add, d_sub, d_neg, d_pow]
  ring

lemma Hess (t : ℝ) (w : E) :
    fderiv ℝ (gradient V) (g t) w =
      v 0 (-P1 t (x 1 w) (x 2 w) - x 1 w / 4)
          (-P2 t (x 1 w) (x 2 w) - x 2 w / 4) := by
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := by unfold A; fun_prop
  have hB : ContDiff ℝ (⊤ : ℕ∞) B := by unfold B; fun_prop
  have hC : ContDiff ℝ (⊤ : ℕ∞) C := by unfold C; fun_prop
  have da (i : Fin 3) : DifferentiableAt ℝ (fun p => D A p (basis i)) (g t) :=
    (dcD hA _).differentiable (by simp) _
  have db (i : Fin 3) : DifferentiableAt ℝ (fun p => D B p (basis i)) (g t) :=
    (dcD hB _).differentiable (by simp) _
  have dc (i : Fin 3) : DifferentiableAt ℝ (fun p => D C p (basis i)) (g t) :=
    (dcD hC _).differentiable (by simp) _
  have daA : DifferentiableAt ℝ A (g t) := hA.differentiable (by simp) _
  have daB : DifferentiableAt ℝ B (g t) := hB.differentiable (by simp) _
  have daC : DifferentiableAt ℝ C (g t) := hC.differentiable (by simp) _
  have e (i : Fin 3) : x i (fderiv ℝ (gradient V) (g t) w) =
      - D (fun p => D A p (basis i)) (g t) w -
      (D B (g t) (basis i) * D B (g t) w + D C (g t) (basis i) * D C (g t) w) := by
    rw [hcoord]
    simp (disch := first | apply da | apply db | apply dc | fun_prop) only
      [dv, d_sub, d_neg, d_add, d_mul]
    rcases tableD t w with ⟨h,_,_,_,_,_⟩
    rw [h]
    simp [A,B,C,g]
  have aa0 : (fun p => D A p (basis 0)) = a0 := by
    funext p
    norm_num [dA, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide]
  have aa1 : (fun p => D A p (basis 1)) = a1 := by
    funext p
    norm_num [dA, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]
  have aa2 : (fun p => D A p (basis 2)) = a2 := by
    funext p
    norm_num [dA, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  obtain ⟨_, hb, hc, h0, h1, h2⟩ := tableD t w
  have bb (i : Fin 3) := (tableD t (basis i)).2.1
  have cc (i : Fin 3) := (tableD t (basis i)).2.2.1
  apply ve <;> rw [e, bb, cc, hb, hc]
  · rw [aa0, h0]
    simp only [v0,v1,v2,xb]
    norm_num [S1,S2, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide]
  · rw [aa1, h1]
    simp only [v0,v1,v2,xb]
    norm_num [S1,S2, show (1 : Fin 3) ≠ 2 by decide]
    linear_combination (w.ofLp 1 / 4) * Real.sin_sq_add_cos_sq t
  · rw [aa2, h2]
    simp only [v0,v1,v2,xb]
    norm_num [S1,S2, show (2 : Fin 3) ≠ 1 by decide]
    linear_combination (w.ofLp 2 / 4) * Real.sin_sq_add_cos_sq t

@[simp] lemma lattice_x (i : Fin 3) (j : Fin 3 → ℤ) :
    x i (latticeVec j) = T * (j i : ℝ) := rfl
lemma sin_lattice (i : Fin 3) (p : E) (j : Fin 3 → ℤ) :
    Real.sin (x i (p + latticeVec j)) = Real.sin (x i p) := by
  rw [map_add, lattice_x, mul_comm T]
  exact Real.sin_add_int_mul_two_pi _ _
lemma cos_lattice (i : Fin 3) (p : E) (j : Fin 3 → ℤ) :
    Real.cos (x i (p + latticeVec j)) = Real.cos (x i p) := by
  rw [map_add, lattice_x, mul_comm T]
  exact Real.cos_add_int_mul_two_pi _ _
lemma vp : IsTorusPeriodic V := by
  intro p j
  simp only [V,A,B,C,sin_lattice,cos_lattice]

lemma orbit : IsMechanicalPeriodicOrbit V T k g := by
  refine ⟨Tp,gd,gp,?_,?_⟩
  · intro t h
    simpa using congrArg (x 0) h
  · intro t
    simp [gradg, show deriv g = fun _ => v 1 0 0 from funext dg]

lemma minimizing : IsLocalActionMinimizer V T k g := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro q hq hperiod _
  have cq : Continuous (deriv q) := hq.continuous_deriv (by simp)
  have fcd : ContDiff ℝ 1 F := by unfold F; fun_prop
  let L : ℝ → ℝ := fun t => x 0 (q t) + F (q t)
  have hl : ContDiff ℝ 1 L := (cd_x hq 0).add (fcd.comp hq)
  have dl (t : ℝ) : deriv L t = (1 + A (q t)) * x 0 (deriv q t) +
      B (q t) * x 1 (deriv q t) + C (q t) * x 2 (deriv q t) := by
    have h := hq.differentiable (by simp) t
    have hf := (fcd.differentiable (by simp) (q t)).hasFDerivAt
    have ha := (x 0).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
    have hb := hf.comp_hasDerivAt t h.hasDerivAt
    have hh := (ha.add hb).deriv
    change deriv L t = _ at hh
    change deriv L t = x 0 (deriv q t) + D F (q t) (deriv q t) at hh
    rw [hh, dF]
    ring
  have intL : (∫ t in (0:ℝ)..T, deriv L t) = T := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hl.differentiable (by simp) t)
      ((hl.continuous_deriv (by simp)).intervalIntegrable _ _)]
    have he : q T = q 0 + latticeVec k := by simpa using hperiod 0
    have fper : F (q 0 + latticeVec k) = F (q 0) := by
      simp only [F,sin_lattice,cos_lattice]
    change x 0 (q T) + F (q T) - (x 0 (q 0) + F (q 0)) = T
    rw [he,fper,map_add,lattice_x]
    norm_num [k] <;> ring
  have hlow (t : ℝ) : deriv L t - 1 / 2 ≤ 1 / 2 * ‖deriv q t‖ ^ 2 - V (q t) := by
    rw [dl, vn, V]
    nlinarith [sq_nonneg (x 0 (deriv q t) - 1 - A (q t)),
      sq_nonneg (x 1 (deriv q t) - B (q t)), sq_nonneg (x 2 (deriv q t) - C (q t))]
  have hi := intervalIntegral.integral_mono_on (μ := volume) Tp.le
    (((hl.continuous_deriv (by simp)).sub continuous_const).intervalIntegrable 0 T)
    (((continuous_const.mul (cq.norm.pow 2)).sub (cdV.continuous.comp hq.continuous)).intervalIntegrable 0 T)
    (fun t _ => hlow t)
  change (∫ t in (0:ℝ)..T, deriv L t - (1/2:ℝ)) ≤ action V T q at hi
  rw [intervalIntegral.integral_sub ((hl.continuous_deriv (by simp)).intervalIntegrable _ _)
    intervalIntegrable_const, intL, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have he : (fun t => (1/2:ℝ) * ‖deriv g t‖ ^ 2 - V (g t)) = fun _ => (1/2:ℝ) := by
    funext t
    simp [dg, vn, V, A, B, C, g]
  change (∫ t in (0:ℝ)..T, (1/2:ℝ) * ‖deriv g t‖ ^ 2 - V (g t)) ≤ action V T q
  rw [he, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linarith

noncomputable def U (t : ℝ) := Real.cos (t / 2)
noncomputable def W (t : ℝ) := Real.sin (t / 2)
lemma Ud (t : ℝ) : HasDerivAt U (-W t / 2) t := by
  change HasDerivAt (Real.cos ∘ fun s : ℝ => s / 2) (-Real.sin (t / 2) / 2) t
  simpa only [id_eq, div_eq_mul_inv, one_mul] using
    (Real.hasDerivAt_cos (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
lemma Wd (t : ℝ) : HasDerivAt W (U t / 2) t := by
  change HasDerivAt (Real.sin ∘ fun s : ℝ => s / 2) (Real.cos (t / 2) / 2) t
  simpa only [id_eq, div_eq_mul_inv, one_mul] using
    (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
lemma Ut (t : ℝ) : U (t + T) = -U t := by
  unfold U T
  rw [show (t + 2 * Real.pi) / 2 = t / 2 + Real.pi by ring, Real.cos_add_pi]
lemma Wt (t : ℝ) : W (t + T) = -W t := by
  unfold W T
  rw [show (t + 2 * Real.pi) / 2 = t / 2 + Real.pi by ring, Real.sin_add_pi]
lemma uw (t : ℝ) : U t ^ 2 + W t ^ 2 = 1 := by
  simpa [U,W,add_comm] using Real.sin_sq_add_cos_sq (t / 2)
lemma duw (t : ℝ) : Real.cos t = U t ^ 2 - W t ^ 2 ∧ Real.sin t = 2 * U t * W t := by
  have hh : 2 * (t / 2) = t := by ring
  constructor
  · have h := Real.cos_two_mul (t / 2)
    rw [hh] at h
    change Real.cos t = 2 * U t ^ 2 - 1 at h
    linarith [uw t]
  · have h := Real.sin_two_mul (t / 2)
    rw [hh] at h
    rw [h]
    unfold U W
    ring

lemma deriv_congr {f : ℝ → ℝ} {a b t : ℝ} (h : HasDerivAt f a t) (e : a = b) :
    HasDerivAt f b t := e ▸ h

lemma no_kernel {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (ap : ∀ t, a (t + T) = a t) (bp : ∀ t, b (t + T) = b t)
    (ad : ∀ t, deriv a t = S1 t (a t) (b t))
    (bd : ∀ t, deriv b t = S2 t (a t) (b t)) :
    ∀ t, a t = 0 ∧ b t = 0 := by
  let e := fun t => U t * a t + W t * b t
  let f := fun t => -W t * a t + U t * b t
  have ep (t : ℝ) : e (t + T) = -e t := by simp [e,Ut,Wt,ap,bp]; ring
  have fp (t : ℝ) : f (t + T) = -f t := by simp [f,Ut,Wt,ap,bp]; ring
  have ed (t : ℝ) : HasDerivAt e ((e t + f t) / 2) t := by
    apply deriv_congr (((Ud t).mul (ha t).hasDerivAt).add ((Wd t).mul (hb t).hasDerivAt))
    rw [ad,bd]
    obtain ⟨hc,hs⟩ := duw t
    simp only [e,f,S1,S2,hc,hs,Pi.neg_apply]
    linear_combination (U t * a t + W t * b t) / 2 * uw t
  have fd (t : ℝ) : HasDerivAt f (-(e t + f t) / 2) t := by
    apply deriv_congr ((((Wd t).neg).mul (ha t).hasDerivAt).add ((Ud t).mul (hb t).hasDerivAt))
    rw [ad,bd]
    obtain ⟨hc,hs⟩ := duw t
    simp only [e,f,S1,S2,hc,hs,Pi.neg_apply]
    linear_combination -(-W t * a t + U t * b t) / 2 * uw t
  have es (t : ℝ) : e t + f t = 0 := by
    have hh (s : ℝ) := (ed s).add (fd s)
    have h := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
      (fun s => by rw [(hh s).deriv]; ring) (t + T) t
    change e (t + T) + f (t + T) = e t + f t at h
    rw [ep,fp] at h
    linarith
  have ez (t : ℝ) : e t = 0 := by
    have h := is_const_of_deriv_eq_zero (fun s => (ed s).differentiableAt)
      (fun s => by rw [(ed s).deriv,es]; ring) (t + T) t
    rw [ep] at h
    linarith
  intro t
  have fz : f t = 0 := by linarith [es t, ez t]
  have ha0 := ez t
  change U t * a t + W t * b t = 0 at ha0
  change -W t * a t + U t * b t = 0 at fz
  constructor
  · linear_combination U t * ha0 - W t * fz - a t * uw t
  · linear_combination W t * ha0 + U t * fz - b t * uw t

lemma per_deriv {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    (hp : Function.Periodic f T) : Function.Periodic (deriv f) T := by
  intro t
  have hh := (hd (t + T)).hasDerivAt.comp t ((hasDerivAt_id t).add_const T)
  change HasDerivAt (fun s => f (s + T)) (deriv f (t + T) * 1) t at hh
  rw [show (fun s => f (s + T)) = f from funext hp, mul_one] at hh
  exact hh.deriv.symm

lemma per_zero {f : ℝ → ℝ} (hf : Function.Periodic f T)
    (hz : ∀ t ∈ Icc 0 T, f t = 0) (t : ℝ) : f t = 0 := by
  let j : ℤ := ⌊t / T⌋
  have h₁ := Int.floor_le (t / T)
  have h₂ := Int.lt_floor_add_one (t / T)
  have h₃ : (j : ℝ) * T ≤ t := (le_div_iff₀ Tp).mp h₁
  have h₄ : t < ((j : ℝ) + 1) * T := (div_lt_iff₀ Tp).mp h₂
  have hp := hf.int_mul (-j) t
  push_cast at hp
  rw [← hp]
  exact hz _ ⟨by linarith, by linarith⟩

lemma sc (t a b : ℝ) : S1 t a b ^ 2 + S2 t a b ^ 2 = (a ^ 2 + b ^ 2) / 4 := by
  unfold S1 S2
  linear_combination ((a^2+b^2)/4) * Real.sin_sq_add_cos_sq t

lemma nondeg : IsNondegenerateSecondVariation V T g := by
  intro ξ hd hp ho hn
  let l := fun t => x 0 (ξ t)
  let a := fun t => x 1 (ξ t)
  let b := fun t => x 2 (ξ t)
  have hl : ContDiff ℝ 1 l := cd_x hd 0
  have ha : ContDiff ℝ 1 a := cd_x hd 1
  have hb : ContDiff ℝ 1 b := cd_x hd 2
  have hξ := hd.differentiable (by simp)
  have dl (t : ℝ) : deriv l t = x 0 (deriv ξ t) := d_x t 0 (hξ t)
  have da (t : ℝ) : deriv a t = x 1 (deriv ξ t) := d_x t 1 (hξ t)
  have db (t : ℝ) : deriv b t = x 2 (deriv ξ t) := d_x t 2 (hξ t)
  have lp : Function.Periodic l T := fun t => congrArg (x 0) (hp t)
  have ap : Function.Periodic a T := fun t => congrArg (x 1) (hp t)
  have bp : Function.Periodic b T := fun t => congrArg (x 2) (hp t)
  let Q := fun t => deriv l t ^ 2 + (deriv a t - S1 t (a t) (b t)) ^ 2 +
    (deriv b t - S2 t (a t) (b t)) ^ 2
  let R := fun t => a t * S1 t (a t) (b t) + b t * S2 t (a t) (b t)
  have Rcd : ContDiff ℝ 1 R := by dsimp [R,S1,S2]; fun_prop
  have Qc : Continuous Q := by
    have cl := hl.continuous_deriv (by simp)
    have ca := ha.continuous_deriv (by simp)
    have cb := hb.continuous_deriv (by simp)
    dsimp [Q,S1,S2]
    fun_prop
  have Rp : R T = R 0 := by
    have h₁ : a T = a 0 := by simpa using ap 0
    have h₂ : b T = b 0 := by simpa using bp 0
    change a T * S1 T (a T) (b T) + b T * S2 T (a T) (b T) = _
    rw [h₁,h₂]
    simp [R,S1,S2,T,Real.cos_two_pi,Real.sin_two_pi]
  have rd (t : ℝ) :
      deriv R t = 2 * deriv a t * S1 t (a t) (b t) +
        2 * deriv b t * S2 t (a t) (b t) +
        a t * P1 t (a t) (b t) + b t * P2 t (a t) (b t) := by
    have hh := (ha.differentiable (by simp) t).hasDerivAt
    have hj := (hb.differentiable (by simp) t).hasDerivAt
    have hc := Real.hasDerivAt_cos t
    have hs := Real.hasDerivAt_sin t
    have H := (hh.mul (((hc.mul hh).add (hs.mul hj)).div_const 2)).add
      (hj.mul (((hs.mul hh).sub (hc.mul hj)).div_const 2))
    unfold S1 S2 P1 P2
    rw [show deriv R t = _ from H.deriv]
    simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    ring
  have hv : secondVariation V T g ξ = ∫ t in (0:ℝ)..T, Q t := by
    unfold secondVariation
    calc
      _ = ∫ t in (0:ℝ)..T, Q t + deriv R t := by
        apply intervalIntegral.integral_congr
        intro t ht
        change ‖deriv ξ t‖ ^ 2 - inner ℝ (fderiv ℝ (gradient V) (g t) (ξ t)) (ξ t) = Q t + deriv R t
        rw [vn, Hess, vi, rd, ← dl, ← da, ← db]
        simp only [v0,v1,v2,zero_mul,zero_add]
        change deriv l t ^ 2 + deriv a t ^ 2 + deriv b t ^ 2 -
          ((-P1 t (a t) (b t) - a t / 4) * a t +
           (-P2 t (a t) (b t) - b t / 4) * b t) = _
        dsimp only [Q]
        linear_combination -(sc t (a t) (b t))
      _ = _ := by
        rw [intervalIntegral.integral_add (Qc.intervalIntegrable _ _)
          ((Rcd.continuous_deriv (by simp)).intervalIntegrable _ _),
          intervalIntegral.integral_deriv_eq_sub
            (fun t _ => Rcd.differentiable (by simp) t)
            ((Rcd.continuous_deriv (by simp)).intervalIntegrable _ _), Rp, sub_self, add_zero]
  have Qn (t : ℝ) : 0 ≤ Q t := by dsimp [Q]; positivity
  rw [hv]
  by_contra hnot
  have Qz (t : ℝ) (ht : t ∈ Icc 0 T) : Q t = 0 := by
    by_contra h
    exact hnot (intervalIntegral.integral_pos Tp Qc.continuousOn
      (fun t _ => Qn t) ⟨t, ht, lt_of_le_of_ne (Qn t) (Ne.symm h)⟩)
  have si (t : ℝ) : Real.sin (t + T) = Real.sin t := by simp [T,Real.sin_add]
  have co (t : ℝ) : Real.cos (t + T) = Real.cos t := by simp [T,Real.cos_add]
  have Qp : Function.Periodic Q T := by
    intro t
    simp only [Q,per_deriv (hl.differentiable (by simp)) lp t,
      per_deriv (ha.differentiable (by simp)) ap t, per_deriv (hb.differentiable (by simp)) bp t,S1,S2,ap t,bp t,si,co]
  have eqs (t : ℝ) : deriv l t = 0 ∧ deriv a t = S1 t (a t) (b t) ∧
      deriv b t = S2 t (a t) (b t) := by
    have h := per_zero Qp Qz t
    dsimp [Q] at h
    have h₁ := sq_nonneg (deriv l t)
    have h₂ := sq_nonneg (deriv a t - S1 t (a t) (b t))
    have h₃ := sq_nonneg (deriv b t - S2 t (a t) (b t))
    constructor
    · nlinarith
    constructor <;> nlinarith
  obtain ⟨t,ht⟩ := hn
  have hab := no_kernel (ha.differentiable (by simp)) (hb.differentiable (by simp))
    ap bp (fun t => (eqs t).2.1) (fun t => (eqs t).2.2) t
  have lc (s : ℝ) : l s = l t :=
    is_const_of_deriv_eq_zero (hl.differentiable (by simp)) (fun s => (eqs s).1) s t
  have h0 : l t = 0 := by
    have he : (fun s => inner ℝ (ξ s) (deriv g s)) = fun _ => l t := by
      funext s
      rw [dg,vi,v0,v1,v2]
      simp only [mul_one,mul_zero,add_zero]
      exact lc s
    rw [he, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at ho
    exact (mul_eq_zero.mp ho).resolve_left Tp.ne'
  exact ht (ve h0 hab.1 hab.2)

noncomputable def z (t : ℝ) : E := v 0 (U t + W t) (W t - U t)
lemma zcd : ContDiff ℝ 2 z := by
  apply cd_v contDiff_const <;> unfold U W <;> fun_prop
lemma dz (t : ℝ) : deriv z t = v 0 ((U t - W t) / 2) ((U t + W t) / 2) := by
  apply ve <;> rw [← d_x t _ (zcd.differentiable (by simp) t)]
  · simp only [z,v0,deriv_const]
  · simp only [z,v1]
    rw [show deriv (fun s => U s + W s) t = _ from ((Ud t).add (Wd t)).deriv]
    ring
  · simp only [z,v2]
    rw [show deriv (fun s => W s - U s) t = _ from ((Wd t).sub (Ud t)).deriv]
    ring

lemma ddz (t : ℝ) : deriv (deriv z) t = -(fderiv ℝ (gradient V) (g t) (z t)) := by
  have hh : deriv z = fun s => v 0 ((U s - W s) / 2) ((U s + W s) / 2) := funext dz
  have hd : Differentiable ℝ (deriv z) := (ContDiff.deriv' (n := 1) (show ContDiff ℝ (1+1) z by convert zcd using 1 <;> norm_num)).differentiable (by simp)
  obtain ⟨hc,hs⟩ := duw t
  apply ve <;> rw [← d_x t _ (hd t), Hess, map_neg, hh]
  · simp only [v0,deriv_const,neg_zero]
  · simp only [v1,v2,z]
    rw [show deriv (fun s => (U s - W s) / 2) t = _ from (((Ud t).sub (Wd t)).div_const 2).deriv]
    unfold P1
    rw [hc,hs]
    linear_combination (W t + U t) / 2 * uw t
  · simp only [v1,v2,z]
    rw [show deriv (fun s => (U s + W s) / 2) t = _ from (((Ud t).add (Wd t)).div_const 2).deriv]
    unfold P2
    rw [hc,hs]
    linear_combination (W t - U t) / 2 * uw t

lemma nothyper : ¬ IsHyperbolicPeriodicOrbit V T g := by
  intro h
  obtain ⟨c,d,hc⟩ := h Real.pi z (fun _ => 0) zcd contDiff_const ddz
    (by intro t; simp)
    (by
      intro t
      simp only [Real.cos_pi, Real.sin_pi, zero_smul, sub_zero, neg_one_smul]
      apply ve <;> simp only [z,map_neg,v0,v1,v2,Ut,Wt] <;> ring)
    (by intro t; simp [Real.sin_pi])
  have he := congrArg (x 1) (hc 0).1
  norm_num [z,U,W] at he

end Counter161315

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161315.main) := by
  intro h
  exact Counter161315.nothyper (h 3 (by decide) Counter161315.V Counter161315.cdV
    Counter161315.vp Counter161315.T Counter161315.k Counter161315.g Counter161315.orbit
    Counter161315.minimizing Counter161315.nondeg)
