import OMAStatements.S_mo_237992

open OMA.S_mo_237992
open Filter Set Function
open scoped Topology

namespace OMA.MoHelper

private noncomputable def weight (p : P) : ℝ :=
  (9 / 7) * (2 * (Complex.normSq p.2 /
    (Complex.normSq p.1 + Complex.normSq p.2)) - 1)

private noncomputable def rot (t : ℝ) (p : P) : ℂ :=
  Complex.exp ((↑(-(Real.pi / 2) * t * weight p) : ℂ) * Complex.I)

private noncomputable def twist (t : ℝ) (p : P) : P :=
  (p.1, rot t p * p.2)

private theorem norm_rot (t : ℝ) (p : P) : ‖rot t p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem sq_twist (t : ℝ) (p : P) :
    Complex.normSq (twist t p).2 = Complex.normSq p.2 := by
  simp [twist, Complex.normSq_eq_norm_sq, norm_rot]

private theorem twist_inv (t : ℝ) (p : P) : twist (-t) (twist t p) = p := by
  have hw : weight (twist t p) = weight p := by rw [weight, weight, sq_twist]; rfl
  have hr : rot (-t) (twist t p) = (rot t p)⁻¹ := by
    rw [rot, rot, ← Complex.exp_neg, hw]
    push_cast
    ring_nf
  have hn : rot t p ≠ 0 := by exact Complex.exp_ne_zero _
  apply Prod.ext
  · rfl
  · change rot (-t) (twist t p) * (rot t p * p.2) = p.2
    rw [hr, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private theorem twist_cont : Continuous (Function.uncurry twist) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply ContinuousAt.prodMk continuousAt_snd.fst
  by_cases h : q.2 = 0
  · have hn : Tendsto (fun z : ℝ × P => ‖z.2.2‖) (𝓝 q) (𝓝 0) := by
      simpa only [h, Prod.snd_zero, norm_zero] using
        (continuous_snd.snd.norm.continuousAt (x := q)).tendsto
    have ht : Tendsto (fun z : ℝ × P => rot z.1 z.2 * z.2.2) (𝓝 q) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [norm_mul, norm_rot, one_mul] using hn
    simpa [ContinuousAt, Function.uncurry, twist, h] using ht
  · have hd : Complex.normSq q.2.1 + Complex.normSq q.2.2 ≠ 0 := by
      intro he
      have h₁ := Complex.normSq_nonneg q.2.1
      have h₂ := Complex.normSq_nonneg q.2.2
      apply h
      exact Prod.ext (Complex.normSq_eq_zero.mp (by linarith))
        (Complex.normSq_eq_zero.mp (by linarith))
    have h₁ := Complex.continuous_normSq.continuousAt.comp (x := q) continuousAt_snd.fst
    have h₂ := Complex.continuous_normSq.continuousAt.comp (x := q) continuousAt_snd.snd
    have hw : ContinuousAt (fun z : ℝ × P => weight z.2) q := by
      unfold weight
      exact continuousAt_const.mul ((continuousAt_const.mul (h₂.div (h₁.add h₂) hd)).sub
        continuousAt_const)
    have ht := (continuousAt_const.mul continuousAt_fst).mul hw
      (f := fun t : ℝ × P => -(Real.pi / 2) * t.1)
    exact (Complex.continuous_exp.continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp ht).mul continuousAt_const)).mul
      continuousAt_snd.snd

private theorem a_re : a.re = 2 := by norm_num [a, Complex.mul_re]
private theorem a_im : a.im = 2 := by norm_num [a, Complex.mul_im]
private theorem b_re : (star a).re = 2 := by simp [a_re]
private theorem b_im : (star a).im = -2 := by simp [a_im]
private theorem a_sq : Complex.normSq a = 8 := by
  norm_num [Complex.normSq_apply, a_re, a_im]

private theorem weight_diag (x : ℂ) (hx : x ≠ 0) : weight (x,x) = 0 := by
  have hn : Complex.normSq x ≠ 0 := fun h => hx (Complex.normSq_eq_zero.mp h)
  simp only [weight]
  field_simp
  ring

private theorem weight_slope (c x : ℂ) (hc : Complex.normSq c = 8) (hx : x ≠ 0) :
    weight (x,c*x) = 1 := by
  have hn : Complex.normSq x ≠ 0 := fun h => hx (Complex.normSq_eq_zero.mp h)
  simp only [weight, Complex.normSq_mul, hc]
  field_simp
  ring

private theorem twist_slope (x : ℂ) (hx : x ≠ 0) :
    twist 1 (x, a*x) = (x, star a*x) := by
  have hr : rot 1 (x, a*x) = -Complex.I := by
    unfold rot
    rw [weight_slope a x a_sq hx, mul_one, mul_one, Complex.exp_mul_I]
    simp
  have ha : -Complex.I * a = star a := by
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im, a_re, a_im, b_re, b_im]
  exact Prod.ext rfl (by change rot 1 (x,a*x) * (a*x) = star a*x; rw [hr, ← mul_assoc, ha])

private theorem twist_slope_back (x : ℂ) (hx : x ≠ 0) :
    twist (-1) (x, star a*x) = (x, a*x) := by
  rw [← twist_slope x hx, twist_inv]

private theorem twist_zero_forward (p : P) (h : f a p = 0) :
    f (star a) (twist 1 p) = 0 := by
  rcases p with ⟨x,y⟩
  by_cases hx : x = 0
  · simp [hx, f, twist]
  simp only [f, mul_eq_zero, sub_eq_zero, hx, false_or] at h
  rcases h with (hy | he) | he
  · simp [hy, f, twist]
  · subst y
    simp [f, twist, rot, weight_diag x hx]
  · subst y
    rw [twist_slope x hx]
    simp [f]

private theorem twist_zero_back (p : P) (h : f (star a) p = 0) :
    f a (twist (-1) p) = 0 := by
  rcases p with ⟨x,y⟩
  by_cases hx : x = 0
  · simp [hx, f, twist]
  simp only [f, mul_eq_zero, sub_eq_zero, hx, false_or] at h
  rcases h with (hy | he) | he
  · simp [hy, f, twist]
  · subst y
    simp [f, twist, rot, weight_diag x hx]
  · subst y
    rw [twist_slope_back x hx]
    simp [f]

theorem isotopy (r : ℝ) :
    ∃ H : ℝ → P → P, Continuous (Function.uncurry H) ∧ H 0 = id ∧
      (∀ t, Function.Bijective (H t) ∧ ∀ p, H t p ∈ S r ↔ p ∈ S r) ∧
      ∀ p, f (star a) (H 1 p) = 0 ↔ f a p = 0 := by
  refine ⟨twist, twist_cont, ?_, ?_, ?_⟩
  · funext p
    simp [twist, rot]
  · intro t
    refine ⟨⟨(show LeftInverse (twist (-t)) (twist t) from twist_inv t).injective, ?_⟩, ?_⟩
    · exact (show RightInverse (twist (-t)) (twist t) from
        fun p => by simpa only [neg_neg] using twist_inv (-t) p).surjective
    · intro p
      change Complex.normSq p.1 + Complex.normSq (twist t p).2 = r^2 ↔ _
      rw [sq_twist]
      rfl
  · intro p
    refine ⟨?_, twist_zero_forward p⟩
    intro h
    simpa only [twist_inv] using twist_zero_back (twist 1 p) h

private theorem continuous_f (c : ℂ) : Continuous (f c) :=
  ((continuous_fst.mul continuous_snd).mul (continuous_snd.sub continuous_fst)).mul
    (continuous_snd.sub (continuous_const.mul continuous_fst))

private theorem f_smul (c k : ℂ) (v : P) : f c (k • v) = k^4 * f c v := by
  change (k*v.1)*(k*v.2)*(k*v.2-k*v.1)*(k*v.2-c*(k*v.1)) = _
  unfold f
  ring

private theorem f_real_smul (c : ℂ) (k : ℝ) (v : P) (h : f c v = 0) :
    f c (k • v) = 0 := by
  change f c ((k : ℂ) • v) = 0
  rw [f_smul, h, mul_zero]

private theorem tangent_zero {F : P → P} {L : P →L[ℂ] P} {c d : ℂ}
    (hF : HasFDerivAt F L 0) (h0 : F 0 = 0)
    (he : ∀ᶠ x in 𝓝 (0 : P), f c x = 0 → f d (F x) = 0)
    (v : P) (hv : f c v = 0) : f d (L v) = 0 := by
  have ht : Tendsto (fun u : ℝ => u • F (u⁻¹ • v)) atTop (𝓝 (L v)) := by
    simpa [h0] using (hF.restrictScalars ℝ).lim_real v
  have hs : Tendsto (fun u : ℝ => u⁻¹ • v) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v)
  have hc : IsClosed {p : P | f d p = 0} :=
    isClosed_eq (continuous_f d) continuous_const
  apply hc.mem_of_tendsto ht
  filter_upwards [hs.eventually he] with u hu
  exact f_real_smul d u _ (hu (f_real_smul c u⁻¹ v hv))

private def v (c : ℂ) (i : Fin 4) : P :=
  ![(0,1), (1,0), (1,1), (1,c)] i

private theorem v_zero (c : ℂ) (i : Fin 4) : f c (v c i) = 0 := by
  fin_cases i <;> simp [v, f]

private theorem v_ne_zero (c : ℂ) (i : Fin 4) : v c i ≠ 0 := by
  fin_cases i <;> simp [v, Prod.ext_iff]

private theorem eq_smul_v {c : ℂ} {p : P} (h : f c p = 0) :
    ∃ i : Fin 4, ∃ k : ℂ, p = k • v c i := by
  rcases p with ⟨x,y⟩
  simp only [f, mul_eq_zero, sub_eq_zero] at h
  rcases h with ((hx | hy) | he) | he
  · subst x
    exact ⟨0, y, by simp [v]⟩
  · subst y
    exact ⟨1, x, by simp [v]⟩
  · subst y
    exact ⟨2, x, by simp [v]⟩
  · subst y
    exact ⟨3, x, by simp [v, mul_comm]⟩

private def bracket (p q : P) : ℂ := p.1*q.2 - p.2*q.1

private theorem bracket_smul (k l : ℂ) (p q : P) :
    bracket (k • p) (l • q) = k*l*bracket p q := by
  change (k*p.1)*(l*q.2) - (k*p.2)*(l*q.1) = _
  unfold bracket
  ring

private theorem bracket_self (p : P) : bracket p p = 0 := by simp [bracket, mul_comm]

private noncomputable def detMap (L : P →L[ℂ] P) : ℂ :=
  bracket (L (1,0)) (L (0,1))

private theorem bracket_map (L : P →L[ℂ] P) (p q : P) :
    bracket (L p) (L q) = detMap L * bracket p q := by
  have expand (u : P) : u = u.1 • ((1,0) : P) + u.2 • ((0,1) : P) := by
    apply Prod.ext <;> simp
  conv_lhs =>
    rw [expand p, expand q, map_add, map_add]
    simp only [map_smul]
  have fst_smul (c : ℂ) (u : P) : (c • u).1 = c * u.1 := rfl
  have snd_smul (c : ℂ) (u : P) : (c • u).2 = c * u.2 := rfl
  simp only [detMap, bracket, Prod.fst_add, Prod.snd_add, fst_smul, snd_smul]
  ring

private theorem detMap_ne_zero {L M : P →L[ℂ] P} (h : LeftInverse M L) :
    detMap L ≠ 0 := by
  intro hd
  have e := bracket_map M (L (1,0)) (L (0,1))
  rw [h _, h _] at e
  change bracket (1,0) (0,1) = detMap M * detMap L at e
  simp [hd, bracket] at e

private theorem bracket_a_ne {i j : Fin 4} (h : i ≠ j) :
    bracket (v a i) (v a j) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> first | contradiction |
    (simp [v, bracket] <;> intro he <;>
      simpa [Complex.sub_im, a_im] using congrArg Complex.im he)

private theorem source_ratio :
    bracket (v a 0) (v a 2) * bracket (v a 1) (v a 3) =
      a * (bracket (v a 0) (v a 3) * bracket (v a 1) (v a 2)) := by
  simp [v, bracket]

private theorem target_ratio (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    bracket (v (star a) i) (v (star a) k) * bracket (v (star a) j) (v (star a) l) ≠
      a * (bracket (v (star a) i) (v (star a) l) * bracket (v (star a) j) (v (star a) k)) := by
  intro h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  all_goals first | contradiction |
    (have e := Complex.ext_iff.mp h
     norm_num [v, bracket, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
       a_re, a_im, b_re, b_im] at e <;>
       norm_num [a_re, a_im, b_re, b_im] at e)

theorem no_germ : ¬ EquivGerm a (star a) := by
  rintro ⟨F, G, hF0, _, hF, hG, hGF, _, hz⟩
  let L := fderiv ℂ F 0
  let M := fderiv ℂ G 0
  have hL : HasFDerivAt F L 0 := hF.differentiableAt.hasFDerivAt
  have hM : HasFDerivAt G M 0 := hG.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (G ∘ F) (M.comp L) 0 :=
    (show HasFDerivAt G M (F 0) by rw [hF0]; exact hM).comp 0 hL
  have hid : HasFDerivAt id (M.comp L) 0 :=
    hcomp.congr_of_eventuallyEq (hGF.mono fun _ h => h.symm)
  have hML := hid.unique (hasFDerivAt_id (𝕜 := ℂ) (0 : P))
  have hleft : LeftInverse M L := fun p =>
    DFunLike.congr_fun hML p
  have ht (i : Fin 4) : f (star a) (L (v a i)) = 0 :=
    tangent_zero hL hF0 (hz.mono fun _ h => h.mp) _ (v_zero a i)
  choose σ k hk using fun i => eq_smul_v (ht i)
  have hk_ne (i : Fin 4) : k i ≠ 0 := by
    intro he
    have hh := hk i
    rw [he, zero_smul] at hh
    exact v_ne_zero a i (hleft.injective (by simpa only [map_zero] using hh))
  have hb (i j : Fin 4) :
      bracket (L (v a i)) (L (v a j)) =
        k i * k j * bracket (v (star a) (σ i)) (v (star a) (σ j)) := by
    rw [hk i, hk j, bracket_smul]
  have hσ : Injective σ := by
    intro i j e
    by_contra hn
    have hne := mul_ne_zero (detMap_ne_zero hleft) (bracket_a_ne hn)
    apply hne
    rw [← bracket_map, hb, e, bracket_self, mul_zero]
  have hm :
      bracket (L (v a 0)) (L (v a 2)) * bracket (L (v a 1)) (L (v a 3)) =
        a * (bracket (L (v a 0)) (L (v a 3)) * bracket (L (v a 1)) (L (v a 2))) := by
    simp only [bracket_map]
    linear_combination detMap L ^ 2 * source_ratio
  simp only [hb] at hm
  let K := k 0 * k 1 * k 2 * k 3
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hk_ne 0) (hk_ne 1)) (hk_ne 2)) (hk_ne 3)
  have hr :
      bracket (v (star a) (σ 0)) (v (star a) (σ 2)) *
        bracket (v (star a) (σ 1)) (v (star a) (σ 3)) =
      a * (bracket (v (star a) (σ 0)) (v (star a) (σ 3)) *
        bracket (v (star a) (σ 1)) (v (star a) (σ 2))) := by
    apply mul_left_cancel₀ hK
    dsimp only [K]
    linear_combination hm
  exact target_ratio _ _ _ _
    (hσ.ne (by decide)) (hσ.ne (by decide)) (hσ.ne (by decide))
    (hσ.ne (by decide)) (hσ.ne (by decide)) (hσ.ne (by decide)) hr

end OMA.MoHelper

theorem OMA.solution : type_of% @OMA.S_mo_237992.main :=
  ⟨fun r _ => OMA.MoHelper.isotopy r, OMA.MoHelper.no_germ⟩
