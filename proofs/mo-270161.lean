import OMAStatements.S_mo_270161
import Mathlib

open OMA.S_mo_270161

theorem OMA.solution : type_of% @OMA.S_mo_270161.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) 1D Gauduchon harmonicity condition d^2/dx^2(e^f) = (f'' + (f')^2) e^f
    intro f x hdf hd2f
    have hfx : DifferentiableAt ℝ f x := hdf.self_of_nhds
    have hfd1 : deriv (fun s => Real.exp (f s)) =ᶠ[nhds x] fun s => deriv f s * Real.exp (f s) := by
      filter_upwards [hdf] with s hs
      rw [hs.hasDerivAt.exp.deriv, mul_comm]
    have hd2 : deriv (deriv (fun s => Real.exp (f s))) x =
        (deriv (deriv f) x + (deriv f x) ^ 2) * Real.exp (f x) := by
      rw [hfd1.deriv_eq]
      have h := hd2f.hasDerivAt.fun_mul hfx.hasDerivAt.exp
      rw [h.deriv]; ring
    exact ⟨hd2, by rw [hd2, mul_eq_zero, or_iff_left (Real.exp_ne_zero _)]⟩
  · -- (2) Witness f(x) = log(a x + b)
    intro a b x hpos
    have hd1 : deriv (fun s => Real.exp (Real.log (a * s + b))) =ᶠ[nhds x] fun _ => a := by
      filter_upwards [(by fun_prop : Continuous fun s => a * s + b).isOpen_preimage _ isOpen_Ioi |>.mem_nhds hpos] with s hs
      have hfn : (fun t => Real.exp (Real.log (a * t + b))) =ᶠ[nhds s] fun t => a * t + b := by
        filter_upwards [(by fun_prop : Continuous fun t => a * t + b).isOpen_preimage _ isOpen_Ioi |>.mem_nhds hs] with t ht
        exact Real.exp_log ht
      rw [hfn.deriv_eq]
      have h := ((hasDerivAt_id' s).const_mul a).add_const b
      simpa using h.deriv
    rw [hd1.deriv_eq, deriv_const]
  · -- (3) Bogomolny self-dual / anti-self-dual bound
    intro n fp fm
    dsimp only
    have hpp : 0 ≤ ∑ i : Fin n, (fp i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmm : 0 ≤ ∑ i : Fin n, (fm i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : |(∑ i : Fin n, (fp i) ^ 2) - ∑ i : Fin n, (fm i) ^ 2| ≤
        (∑ i : Fin n, (fp i) ^ 2) + ∑ i : Fin n, (fm i) ^ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      have hz : (∑ i : Fin n, (fp i) ^ 2) = 0 ∨ (∑ i : Fin n, (fm i) ^ 2) = 0 := by
        rcases le_or_gt (∑ i : Fin n, (fm i) ^ 2) (∑ i : Fin n, (fp i) ^ 2) with h | h
        · rw [abs_of_nonneg (by linarith)] at heq; exact Or.inr (by linarith)
        · rw [abs_of_neg (by linarith)] at heq; exact Or.inl (by linarith)
      have hvec0 : ∀ v : Fin n → ℝ, (∑ i : Fin n, (v i) ^ 2) = 0 → v = 0 := fun v hv => by
        funext i
        have hi := Finset.single_le_sum (f := fun j : Fin n => (v j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact hz.elim (fun h => Or.inl (hvec0 fp h)) (fun h => Or.inr (hvec0 fm h))
    · rintro (rfl | rfl)
      · simp [abs_of_nonneg hmm]
      · simp [abs_of_nonneg hpp]
  · -- (4) Congruence preserves Hermitian positive definiteness
    intro n H g hH hunit
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.1,
        Matrix.mul_assoc]
    · have hgv_ne : g.mulVec v ≠ 0 := fun h0 => by
        have hgi : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hunit
        have : v = 0 := by
          calc v = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec v := (Matrix.one_mulVec v).symm
            _ = (g⁻¹ * g).mulVec v := by rw [hgi]
            _ = g⁻¹.mulVec (g.mulVec v) := (Matrix.mulVec_mulVec v g⁻¹ g).symm
            _ = 0 := by rw [h0, Matrix.mulVec_zero]
        exact hv this
      have heq : dotProduct (star v) ((g.conjTranspose * H * g).mulVec v) =
          dotProduct (star (g.mulVec v)) (H.mulVec (g.mulVec v)) := by
        calc dotProduct (star v) ((g.conjTranspose * H * g).mulVec v)
            = dotProduct (star v) (g.conjTranspose.mulVec (H.mulVec (g.mulVec v))) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = dotProduct (star (g.mulVec v)) (H.mulVec (g.mulVec v)) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [heq]
      exact hH.2 (g.mulVec v) hgv_ne
  · -- (5) Scalar Hermitian Yang-Mills ODE h'(t) = -lam h(t)
    intro lam h0 h hpos hd h0eq t
    have hconst : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => h τ * Real.exp (lam * τ)) 0 s := fun s => by
      have he : HasDerivAt (fun τ : ℝ => Real.exp (lam * τ)) (lam * Real.exp (lam * s)) s := by
        have hin : HasDerivAt (fun τ : ℝ => lam * τ) lam s := by
          simpa using (hasDerivAt_id' s).const_mul lam
        have hr := hin.exp
        have hv : Real.exp (lam * s) * lam = lam * Real.exp (lam * s) := mul_comm _ _
        rwa [hv] at hr
      have hm := (hd s).fun_mul he
      have hv : (-lam * h s) * Real.exp (lam * s) + h s * (lam * Real.exp (lam * s)) = 0 := by ring
      rwa [hv] at hm
    have heq : h t * Real.exp (lam * t) = h0 := by
      have hc := is_const_of_deriv_eq_zero (fun s => (hconst s).differentiableAt)
        (fun s => (hconst s).deriv) t 0
      simpa [h0eq] using hc
    have hsol : h t = h0 * Real.exp (-lam * t) := by
      have := congr_arg (fun z => z * Real.exp (-lam * t)) heq
      rw [mul_assoc, ← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, mul_one] at this
      exact this
    exact ⟨hsol, by rw [hsol]; positivity⟩
