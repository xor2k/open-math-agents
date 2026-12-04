import OMAStatements.S_mo_271923
open OMA.S_mo_271923
open scoped RealInnerProductSpace

namespace WolffProof

noncomputable def q (a b t : ℝ) : ℝ := 1 - 2*a*t + b*t^2

noncomputable def g (s a b t : ℝ) : ℝ := q a b t ^ s

lemma q_smooth (a b t : ℝ) (n : ℕ) : ContDiffAt ℝ n (q a b) t := by
  unfold q
  fun_prop

lemma q_pos (a b : ℝ) : ∀ᶠ t in nhds (0 : ℝ), 0 < q a b t := by
  apply (isOpen_lt continuous_const (show Continuous (q a b) by unfold q; fun_prop)).mem_nhds
  simp [q]

lemma g_smooth (s a b : ℝ) (n : ℕ) : ContDiffAt ℝ n (g s a b) 0 :=
  (Real.contDiffAt_rpow_const_of_ne (show q a b 0 ≠ 0 by simp [q])).comp 0 (q_smooth a b 0 n)

lemma g_deriv (s a b : ℝ) :
    deriv (g s a b) =ᶠ[nhds 0] fun t => (-2*s*a + 2*s*b*t) * g (s-1) a b t := by
  filter_upwards [q_pos a b] with t ht
  have h : HasDerivAt (q a b) (-2*a+2*b*t) t := by
    have H := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (2*a))).add
      (((hasDerivAt_id t).pow 2).const_mul b)
    change HasDerivAt (q a b) _ t at H
    exact H.congr_deriv (by simp [id]; ring)
  change deriv (g s a b) t = _
  unfold g
  rw [(h.rpow_const (p := s) (Or.inl ht.ne')).deriv]
  ring

lemma g_eq (s a b : ℝ) :
    (fun t => q a b t * g (s-1) a b t) =ᶠ[nhds 0] g s a b := by
  filter_upwards [q_pos a b] with t ht
  change q a b t * q a b t ^ (s-1) = q a b t ^ s
  calc
    _ = q a b t ^ (1 : ℝ) * q a b t ^ (s-1) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add ht]; congr 1; ring

lemma iter_add_scaled (n : ℕ) {f h : ℝ → ℝ} (hf : ContDiffAt ℝ n f 0)
    (hh : ContDiffAt ℝ n h 0) (c : ℝ) :
    iteratedDeriv n (fun t => f t + c * h t) 0 =
      iteratedDeriv n f 0 + c * iteratedDeriv n h 0 := by
  rw [show (fun t => f t + c * h t) = f + (fun t => c * h t) from rfl,
    iteratedDeriv_add hf (contDiffAt_const.mul hh), iteratedDeriv_const_mul c hh]

lemma iter_t (n : ℕ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ (n+1 : ℕ) f 0) :
    iteratedDeriv (n+1) (fun t => t * f t) 0 = (n+1 : ℝ) * iteratedDeriv n f 0 := by
  change iteratedDeriv (n+1) (fun t => id t * f t) 0 = _
  rw [iteratedDeriv_fun_mul (f := id) contDiffAt_id hf, Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp [iteratedDeriv_id, Nat.choose_one_right, Nat.cast_add, add_comm]

lemma iter_quad (n : ℕ) (a b : ℝ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ (n+2 : ℕ) f 0) :
    iteratedDeriv (n+2) (fun t => q a b t * f t) 0 =
      iteratedDeriv (n+2) f 0 - 2*a*(n+2)*iteratedDeriv (n+1) f 0 +
        b*(n+2)*(n+1)*iteratedDeriv n f 0 := by
  have htf : ContDiffAt ℝ (n+2 : ℕ) (fun t => t*f t) 0 := contDiffAt_id.mul hf
  have httf : ContDiffAt ℝ (n+2 : ℕ) (fun t => t*(t*f t)) 0 := contDiffAt_id.mul htf
  have H : (fun t => q a b t * f t) =
      fun t => (f t + (-2*a)*(t*f t)) + b*(t*(t*f t)) := by ext t; unfold q; ring
  rw [H, iter_add_scaled _ (hf.add (contDiffAt_const.mul htf)) httf,
    iter_add_scaled _ hf htf, iter_t (n+1) htf, iter_t (n+1) hf,
    iter_t n (hf.of_le (by exact_mod_cast Nat.le_succ (n+1)))]
  push_cast
  ring

lemma iter_affine (n : ℕ) (c d : ℝ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ (n+1 : ℕ) f 0) :
    iteratedDeriv (n+1) (fun t => (c+d*t)*f t) 0 =
      c * iteratedDeriv (n+1) f 0 + d*(n+1)*iteratedDeriv n f 0 := by
  have H : (fun t => (c+d*t)*f t) = fun t => c*f t + d*(t*f t) := by ext t; ring
  have ht : ContDiffAt ℝ (n+1 : ℕ) (fun t => t*f t) 0 := contDiffAt_id.mul hf
  rw [H, iter_add_scaled _ (contDiffAt_const.mul hf) ht,
    iteratedDeriv_const_mul c hf, iter_t n hf]
  ring

noncomputable def C (n : ℕ) (s a b : ℝ) : ℝ := iteratedDeriv n (g s a b) 0

@[local simp] lemma C_zero (s a b : ℝ) : C 0 s a b = 1 := by simp [C, g, q]

@[local simp] lemma C_one (s a b : ℝ) : C 1 s a b = -2*s*a := by
  rw [C, iteratedDeriv_succ', iteratedDeriv_zero]
  have h := (g_deriv s a b).eq_of_nhds
  simpa [g,q] using h

lemma C_shift (n : ℕ) (s a b : ℝ) :
    C (n+2) s a b =
    -2*s*a*C (n+1) (s-1) a b + 2*s*b*(n+1)*C n (s-1) a b := by
  unfold C
  rw [iteratedDeriv_succ', (g_deriv s a b).iteratedDeriv_eq (n+1)]
  exact iter_affine n _ _ (g_smooth _ _ _ _)

lemma C_rec (n : ℕ) (s a b : ℝ) :
    C (n+2) s a b = 2*a*(n+1-s)*C (n+1) s a b +
      b*(n+1)*(2*s-n)*C n s a b := by
  have h : (fun t => q a b t * deriv (g s a b) t) =ᶠ[nhds 0]
      fun t => (-2*s*a+2*s*b*t) * g s a b t := by
    filter_upwards [g_deriv s a b, g_eq s a b] with t h₁ h₂
    change deriv (g s a b) t = _ at h₁
    change q a b t * g (s-1) a b t = _ at h₂
    rw [h₁, mul_left_comm, h₂]
  have hd : ContDiffAt ℝ (n+1 : ℕ) (deriv (g s a b)) 0 :=
    (show ContDiffAt ℝ (n+1 : ℕ) (fun t => (-2*s*a+2*s*b*t)*g (s-1) a b t) 0 from
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).mul
        (g_smooth _ _ _ _))).congr_of_eventuallyEq (g_deriv s a b)
  have he := h.iteratedDeriv_eq (n+1)
  rw [iter_affine n _ _ (g_smooth _ _ _ _)] at he
  cases n with
  | zero =>
    rw [C_shift 0]
    simp
    ring
  | succ k =>
    rw [iter_quad k a b hd] at he
    simp only [← iteratedDeriv_succ'] at he
    unfold C
    push_cast at he ⊢
    linear_combination he

lemma C_hasDeriv (n : ℕ) (s : ℝ) {a b : ℝ → ℝ} {a' : ℝ}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b 0 0) :
    HasDerivAt (fun t => C n s (a t) (b t))
      (if n = 0 then 0 else -2*s*n*a'*C (n-1) (s-1) (a 0) (b 0)) 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  | one => simpa using ha.const_mul (-2*s)
  | more n ih₀ ih₁ =>
    have H : (fun t => C (n+2) s (a t) (b t)) =
        fun t => (2*a t*(n+1-s))*C (n+1) s (a t) (b t) +
          (b t*(n+1)*(2*s-n))*C n s (a t) (b t) := by
      funext t
      exact C_rec n s (a t) (b t)
    rw [H]
    have h := (((ha.const_mul 2).mul_const (n+1-s)).fun_mul ih₁).add
      (((hb.mul_const (n+1)).mul_const (2*s-n)).fun_mul ih₀)
    refine h.congr_deriv ?_
    cases n with
    | zero =>
      simp
      ring
    | succ k =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, Nat.cast_succ,
        zero_mul, zero_add]
      rw [C_shift k s, C_rec k (s-1)]
      ring

lemma C_consecutive (n : ℕ) (s a b : ℝ) (hs : s < 0) (hb : 0 < b) :
    C (n+1) s a b ≠ 0 ∨ C n s a b ≠ 0 := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    by_contra! h
    obtain ⟨h₁,h₀⟩ := h
    have H := C_rec n s a b
    change C (n+2) s a b = 0 at h₁
    rw [h₁,h₀,mul_zero,zero_add] at H
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcoef : b*(n+1)*(2*s-n) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero hb.ne' (by positivity)) (by linarith)
    exact ih.elim (fun h => h h₀) (fun h => h ((mul_eq_zero.mp H.symm).resolve_left hcoef))

lemma C_axis_rec (n : ℕ) (s a : ℝ) :
    C (n+1) s a (a^2) = a*(n-2*s)*C n s a (a^2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [C_rec n]
    push_cast
    linear_combination (a*(n+1))*ih

lemma C_axis (n : ℕ) (s a : ℝ) (hs : s < 0) (ha : a ≠ 0) :
    C n s a (a^2) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [C_axis_rec]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact mul_ne_zero (mul_ne_zero ha (by linarith)) ih

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma iter_line {d n : ℕ} {f : Vec d → ℝ} (hf : ContDiffAt ℝ n f 0) (x : Vec d) :
    iteratedDeriv n (fun t : ℝ => f (t • x)) 0 =
      iteratedFDeriv ℝ n f 0 (fun _ => x) := by
  let L : ℝ →L[ℝ] Vec d := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hL (t : ℝ) : L t = t • x := rfl
  have hL0 : L 0 = 0 := by simp [hL]
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨v, hvu, hv, h0⟩ := mem_nhds_iff.mp hu
  have hvL : IsOpen (L ⁻¹' v) := hv.preimage L.continuous
  have h0L : (0 : ℝ) ∈ L ⁻¹' v := by simpa [hL0] using h0
  have hh : ContDiffAt ℝ n (f ∘ L) 0 :=
    (show ContDiffAt ℝ n f (L 0) by rw [hL0]; exact hf).comp 0 L.contDiff.contDiffAt
  have H := L.iteratedFDerivWithin_comp_right (hfu.mono hvu) hv.uniqueDiffOn
    hvL.uniqueDiffOn (x := 0) h0L (i := n) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hvL.uniqueDiffOn hh h0L,
    iteratedFDerivWithin_eq_iteratedFDeriv hv.uniqueDiffOn
      (show ContDiffAt ℝ n f (L 0) by rw [hL0]; exact hf) h0L, hL0] at H
  rw [show (fun t : ℝ => f (t • x)) = f ∘ L by rfl, iteratedDeriv_eq_iteratedFDeriv, H,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [hL]

lemma fund_smooth {d n : ℕ} {e : Vec d} (he : ‖e‖ = 1) :
    ContDiffAt ℝ n (fundSol d e) 0 := by
  have h : (fun x : Vec d => x-e) 0 ≠ 0 := by
    intro hn
    have hz : e = 0 := by simpa using hn
    simp [hz] at he
  have h₁ : ContDiffAt ℝ n (fun x : Vec d => ‖x-e‖) 0 :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ h
  have h₂ : (fun x : Vec d => ‖x-e‖ ^ (d-2)) 0 ≠ 0 := by simp [he]
  change ContDiffAt ℝ n (fun x : Vec d => 1 / ‖x - e‖ ^ (d-2)) 0
  simpa [one_div, Pi.inv_def] using (h₁.pow (d-2)).inv h₂

lemma fund_line {d : ℕ} {e : Vec d} (he : ‖e‖ = 1) (x : Vec d) :
    (fun t : ℝ => fundSol d e (t • x)) =
      g (-((d-2 : ℕ) : ℝ)/2) ⟪x,e⟫ (‖x‖^2) := by
  funext t
  have hq : q ⟪x,e⟫ (‖x‖^2) t = ‖t • x - e‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, he]
    unfold q
    ring
  unfold g fundSol
  rw [hq, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  rw [show (2 : ℝ) * (-((d-2 : ℕ) : ℝ)/2) = -((d-2 : ℕ) : ℝ) by ring,
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, one_div]

lemma Z_eq_C {d n : ℕ} {e : Vec d} (he : ‖e‖ = 1) (x : Vec d) :
    Z d n e x = (n.factorial : ℝ)⁻¹ *
      C n (-((d-2 : ℕ) : ℝ)/2) ⟪x,e⟫ (‖x‖^2) := by
  rw [Z, ← iter_line (fund_smooth he), fund_line he, C]

lemma Z_diff (d n : ℕ) (e x : Vec d) : DifferentiableAt ℝ (Z d n e) x := by
  have h : ContDiff ℝ 1 (fun y : Vec d => (iteratedFDeriv ℝ n (fundSol d e) 0) (fun _ => y)) :=
    (iteratedFDeriv ℝ n (fundSol d e) 0).contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  exact ((contDiff_const.mul h).differentiable (by simp) x)

lemma Z_hom (d n : ℕ) (e x : Vec d) (t : ℝ) : Z d n e (t • x) = t^n * Z d n e x := by
  unfold Z
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => t) (fun _ => x)]
  simp [Finset.prod_const, smul_eq_mul]
  ring

lemma radial_zero {d n : ℕ} (hn : 0 < n) (e x : Vec d)
    (h : fderiv ℝ (Z d n e) x = 0) : Z d n e x = 0 := by
  have H := (Z_diff d n e x).hasFDerivAt
  rw [h] at H
  have hv : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have H₀ := (show HasFDerivAt (Z d n e) 0 ((1 : ℝ) • x) by simpa using H).comp_hasDerivAt 1 hv
  have H₁ := ((hasDerivAt_id (1 : ℝ)).pow n).mul_const (Z d n e x)
  have heq : (Z d n e ∘ fun t : ℝ => t • x) = fun t => (id t)^n * Z d n e x := by
    funext t
    exact Z_hom d n e x t
  rw [heq] at H₀
  have hh := H₀.unique H₁
  simp at hh
  exact hh.resolve_left hn.ne'

end WolffProof

open WolffProof

theorem OMA.solution : type_of% @OMA.S_mo_271923.main := by
  intro d hd n hn e he x hx hz
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k+2 := ⟨n-2, by omega⟩
  let s : ℝ := -((d-2 : ℕ) : ℝ)/2
  let a : ℝ := ⟪x,e⟫
  let b : ℝ := ‖x‖^2
  have hs : s < 0 := by
    have H : (0 : ℝ) < ((d-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d-2 by omega)
    dsimp [s]
    linarith
  have hb : 0 < b := pow_pos (norm_pos_iff.mpr hx) _
  let m : ℝ := ((k+2).factorial : ℝ)⁻¹
  have hm : m ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero (k+2)))
  have hC : ∀ y : Vec d, Z d (k+2) e y = m * C (k+2) s ⟪y,e⟫ (‖y‖^2) :=
    Z_eq_C he
  have hzero : C (k+2) s a b = 0 := by
    have H := radial_zero (by omega : 0 < k+2) e x hz
    rw [hC] at H
    exact (mul_eq_zero.mp H).resolve_left hm
  by_cases hab : b = a^2
  · have ha : a ≠ 0 := by
      intro ha
      rw [hab, ha] at hb
      norm_num at hb
    rw [hab] at hzero
    exact C_axis (k+2) s a hs ha hzero
  · let v : Vec d := b • e - a • x
    have hvx : ⟪x,v⟫ = 0 := by
      dsimp [v]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      change b*a-a*b = 0
      ring
    have hve : ⟪v,e⟫ = b-a^2 := by
      dsimp [v]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he]
      change b * 1^2 - a*a = b-a^2
      ring
    let l : ℝ → Vec d := fun t => x + t • v
    have hL : HasDerivAt l v 0 := by
      have hh := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id 0).smul_const v)
      change HasDerivAt (fun t : ℝ => x + t • v) (0 + (1 : ℝ) • v) 0 at hh
      simpa only [zero_add, one_smul] using hh
    have hl0 : l 0 = x := by simp [l]
    have haL : HasDerivAt (fun t => ⟪l t,e⟫) (b-a^2) 0 := by
      simpa [hve] using hL.inner ℝ (hasDerivAt_const (0 : ℝ) e)
    have hbL : HasDerivAt (fun t => ‖l t‖^2) 0 0 := by
      simpa [hl0, hvx] using hL.norm_sq
    have H₀ := (Z_diff d (k+2) e x).hasFDerivAt
    rw [hz, ← hl0] at H₀
    have H₁ := H₀.comp_hasDerivAt 0 hL
    have H₂ := (C_hasDeriv (k+2) s haL hbL).const_mul m
    have hfun : Z d (k+2) e ∘ l = fun t => m * C (k+2) s ⟪l t,e⟫ (‖l t‖^2) := by
      funext t
      exact hC (l t)
    rw [hfun] at H₁
    have hEq := H₁.unique H₂
    simp only [zero_apply, Nat.succ_ne_zero, if_false,
      Nat.add_one_sub_one, hl0] at hEq
    change 0 = m * (-2*s*(↑(k+2 : ℕ) : ℝ)*(b-a^2)*C (k+1) (s-1) a b) at hEq
    have hcoef : m * (-2*s*(↑(k+2 : ℕ) : ℝ)*(b-a^2)) ≠ 0 := by
      refine mul_ne_zero hm (mul_ne_zero (mul_ne_zero ?_ (by positivity)) (sub_ne_zero.mpr hab))
      linarith
    have h₁ : C (k+1) (s-1) a b = 0 := by
      apply (mul_eq_zero.mp (show m * (-2*s*(↑(k+2 : ℕ) : ℝ)*(b-a^2)) *
          C (k+1) (s-1) a b = 0 by rw [mul_assoc, ← hEq])).resolve_left hcoef
    rw [C_shift, h₁, mul_zero, zero_add] at hzero
    have h₂ : C k (s-1) a b = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by
        refine mul_ne_zero (mul_ne_zero (by linarith) hb.ne') (by positivity))
    exact (C_consecutive k (s-1) a b (by linarith) hb).elim (fun h => h h₁) (fun h => h h₂)
