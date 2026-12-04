import OMAStatements.S_mo_369492
open OMA.S_mo_369492

private lemma scaled_deriv (f : ℝ → ℂ) (t : ℝ) :
    deriv (fun x : ℝ => f (2*x)) t = (2 : ℂ) * deriv f (2*t) := by
  by_cases hf : DifferentiableAt ℝ f (2*t)
  · have hscale : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hcomp := hf.hasDerivAt.scomp t hscale
    simpa [Function.comp_def, Complex.real_smul] using hcomp.deriv
  · have hg : ¬ DifferentiableAt ℝ (fun x : ℝ => f (2*x)) t := by
      intro hg
      apply hf
      have hx : DifferentiableAt ℝ (fun x : ℝ => x / 2) (2*t) :=
        differentiableAt_id.div_const 2
      have hg' : DifferentiableAt ℝ (fun x : ℝ => f (2*x)) ((fun x : ℝ => x / 2) (2*t)) := by
        simpa [show 2*t / 2 = t by ring] using hg
      have he : (fun x : ℝ => f (2 * x)) ∘ (fun x : ℝ => x / 2) = f := by
        funext x
        simp [Function.comp_def, show 2 * (x / 2) = x by ring]
      rw [← he]
      exact hg'.comp (2*t) hx
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hf, mul_zero]

private lemma ad_sym (a b : ℝ) :
    adMatrix !![a,b;b,-a] = !![0,-b,b;-2*b,2*a,0;2*b,0,-2*a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adMatrix, slBasis] <;> ring

private lemma killing_sym (a b c d : ℝ) :
    killing !![a,b;b,-a] !![c,d;d,-c] = 8 * (a*c + b*d) := by
  rw [killing, ad_sym, ad_sym]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

private lemma killing_h : killing H H = 8 := by
  change killing !![(1 : ℝ),0;0,-1] !![(1 : ℝ),0;0,-1] = 8
  rw [killing_sym]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_369492.main := by
  refine ⟨?_, killing_h, ?_, ?_, ?_⟩
  · intro a b c d
    rw [killing_sym]
    simp [hyperbolicAtI, orbitTangent, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
    ring
  · intro f t
    unfold killRadial hypRadial
    rw [killing_h, scaled_deriv]
    have he : (deriv (fun x : ℝ => f (2*x))) = fun x => (2 : ℂ) * deriv f (2*x) :=
      funext (scaled_deriv f)
    rw [he]
    rw [deriv_const_mul_field, scaled_deriv]
    push_cast
    ring
  · intro l
    simp only [killEigen, killing_h, one_pow]
    constructor
    · trivial
    · ring
  · intro t
    simp only [killEigen, killing_h, one_pow]
    push_cast
    linear_combination ((t : ℂ) / 2)^2 * Complex.I_sq
