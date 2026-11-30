import OMAStatements.S_mo_352950
import Mathlib

/-! Disproof for mo-352950 (own argument). The twist h rotates each point about the vertical
axis by its meridian angle around the circle; it preserves the distance to the circle and fixes
the axis. If a homeomorphism hh of R^3 agreed with h outside the 1/4-neighbourhood, the image
under hh of the vertical disk of radius 1/2 around (1,0,0) would avoid the axis, and its
horizontal direction would give a retraction of the closed disk onto its boundary circle,
which is excluded by lifting a homotopy through the covering of the circle by the reals. -/

namespace OMA.P352950

open unitInterval Real

theorem no_retract (F : ℂ → Circle) (hF : ContinuousOn F (Metric.closedBall 0 1))
    (hb : ∀ s : ℝ, F (Circle.exp s) = Circle.exp s) : False := by
  let γ : I × I → ℂ := fun p => ((p.1 : ℝ) : ℂ) * (Circle.exp (2 * π * (p.2 : ℝ)) : ℂ)
  have hγc : Continuous γ := by fun_prop
  have hγb : ∀ p, γ p ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro p
    simp only [γ, Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg p.1.2.1]; exact p.1.2.2
  let H : C(I × I, Circle) := ⟨F ∘ γ, hF.comp_continuous hγc hγb⟩
  obtain ⟨c, hc⟩ := Circle.exp_surjective (F 0)
  have H_0 : ∀ a, H (0, a) = Circle.exp ((ContinuousMap.const I c) a) := by
    intro a; simp [H, γ, hc]
  have cov := Circle.isCoveringMap_exp
  let L := cov.liftHomotopy H (ContinuousMap.const I c) H_0
  have hL : ∀ p, Circle.exp (L p) = H p := fun p => congrFun (cov.liftHomotopy_lifts H _ H_0) p
  have hL0 : ∀ a, L (0, a) = c := fun a => cov.liftHomotopy_zero H _ H_0 a
  let g : I → ℝ := fun τ => L (τ, 1) - L (τ, 0)
  have hg : Continuous g := by fun_prop
  have hgZ : ∀ τ, ∃ m : ℤ, g τ = m * (2 * π) := by
    intro τ
    have h1 : Circle.exp (L (τ, 1)) = Circle.exp (L (τ, 0)) := by
      rw [hL, hL]; simp [H, γ]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨m, by simp only [g]; linarith⟩
  have hg0 : g 0 = 0 := by simp [g, hL0]
  have hg1 : g 1 = 2 * π := by
    let l1 : I → ℝ := fun s => L (1, s)
    let l2 : I → ℝ := fun s => 2 * π * (s : ℝ) + L (1, 0)
    have hE : Circle.exp ∘ l1 = Circle.exp ∘ l2 := by
      funext s
      simp only [Function.comp, l1, l2]
      rw [hL, Circle.exp_add, hL]
      simp only [H, ContinuousMap.coe_mk, Function.comp, γ]
      have hF1 : F 1 = 1 := by have := hb 0; simpa using this
      simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul]
      have e0 : ((Circle.exp (2 * π * ((0 : I) : ℝ)) : ℂ)) = 1 := by simp
      rw [e0, hF1, mul_one]
      exact hb _
    have := cov.eq_of_comp_eq (A := I) (g₁ := l1) (g₂ := l2) (by fun_prop) (by fun_prop) hE 0
      (by simp [l1, l2])
    have h1 := congrFun this 1
    simp only [l1, l2] at h1
    simp only [g]; rw [h1]; simp
  have hmem : π ∈ Set.Icc (g 0) (g 1) := by
    rw [hg0, hg1]; constructor <;> linarith [Real.pi_pos]
  obtain ⟨τ, hτ⟩ := intermediate_value_univ 0 1 hg hmem
  obtain ⟨m, hm⟩ := hgZ τ
  rw [hτ] at hm
  have h2 : (1 : ℝ) = 2 * m := by
    have := Real.pi_pos
    field_simp at hm; linarith
  have h3 : (1 : ℤ) = 2 * m := by exact_mod_cast h2
  omega

open OMA.S_mo_352950

noncomputable def rho (x : E3) : ℝ := √(x 0 ^ 2 + x 1 ^ 2)
noncomputable def dd (x : E3) : ℝ := √((rho x - 1) ^ 2 + x 2 ^ 2)
noncomputable def cs (x : E3) : ℝ := (rho x - 1) / dd x
noncomputable def sn (x : E3) : ℝ := x 2 / dd x

noncomputable def rot (c s : ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 ![x 0 * c - x 1 * s, x 0 * s + x 1 * c, x 2]

theorem rot0 (c s : ℝ) (x : E3) : rot c s x 0 = x 0 * c - x 1 * s := rfl
theorem rot1 (c s : ℝ) (x : E3) : rot c s x 1 = x 0 * s + x 1 * c := rfl
theorem rot2 (c s : ℝ) (x : E3) : rot c s x 2 = x 2 := rfl

theorem continuous_rot {X : Type*} [TopologicalSpace X] {c s : X → ℝ} {f : X → E3}
    (hc : Continuous c) (hs : Continuous s) (hf : Continuous f) :
    Continuous fun x => rot (c x) (s x) (f x) := by
  unfold rot
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem rho_rot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : E3) : rho (rot c s x) = rho x := by
  unfold rho; rw [rot0, rot1]; congr 1; linear_combination (x 0 ^ 2 + x 1 ^ 2) * h

theorem dd_rot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : E3) : dd (rot c s x) = dd x := by
  unfold dd; rw [rho_rot c s h, rot2]

theorem cs_rot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : E3) : cs (rot c s x) = cs x := by
  unfold cs; rw [rho_rot c s h, dd_rot c s h]

theorem sn_rot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : E3) : sn (rot c s x) = sn x := by
  unfold sn; rw [rot2, dd_rot c s h]

theorem rot_rot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : E3) : rot c (-s) (rot c s x) = x := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, rot0, rot1]; linear_combination x 0 * h
  · simp only [Fin.mk_one, rot0, rot1]; linear_combination x 1 * h
  · rfl

theorem rot_rot' (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : E3) : rot c s (rot c (-s) x) = x := by
  have := rot_rot c (-s) (by linear_combination h) x; simpa using this

theorem dd_ne {x : E3} (hx : x ∉ circle) : dd x ≠ 0 := by
  intro h
  unfold dd at h
  have h0 : 0 ≤ (rho x - 1) ^ 2 + x 2 ^ 2 := by positivity
  rw [Real.sqrt_eq_zero h0] at h
  have h1 : rho x = 1 := by nlinarith [sq_nonneg (rho x - 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (rho x - 1), sq_nonneg (x 2)]
  apply hx
  refine ⟨?_, h2⟩
  have : rho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [← this, h1]; norm_num

theorem cs_sn (x : E3) (hx : x ∉ circle) : cs x ^ 2 + sn x ^ 2 = 1 := by
  unfold cs sn
  have hd := dd_ne hx
  have : dd x ^ 2 = (rho x - 1) ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)
  field_simp; linarith

theorem rot_mem {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) {x : E3} (hx : x ∉ circle) : rot c s x ∉ circle := by
  rintro ⟨h1, h2⟩; apply hx
  refine ⟨?_, by rw [rot2] at h2; exact h2⟩
  rw [rot0, rot1] at h1; linear_combination h1 - (x 0 ^ 2 + x 1 ^ 2) * h

theorem cont_cs : Continuous fun x : {x : E3 // x ∉ circle} => cs x := by
  unfold cs dd rho
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => dd_ne x.2)

theorem cont_sn : Continuous fun x : {x : E3 // x ∉ circle} => sn x := by
  unfold sn dd rho
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => dd_ne x.2)

noncomputable def hT : {x : E3 // x ∉ circle} ≃ₜ {x : E3 // x ∉ circle} where
  toFun x := ⟨rot (cs x) (sn x) x, rot_mem (cs_sn x x.2) x.2⟩
  invFun x := ⟨rot (cs x) (-sn x) x, rot_mem (by have := cs_sn x x.2; linear_combination this) x.2⟩
  left_inv x := by
    apply Subtype.ext
    simp only
    rw [cs_rot _ _ (cs_sn x x.2), sn_rot _ _ (cs_sn x x.2), rot_rot _ _ (cs_sn x x.2)]
  right_inv x := by
    apply Subtype.ext
    simp only
    have h' : cs x ^ 2 + (-sn x) ^ 2 = 1 := by have := cs_sn x x.2; linear_combination this
    rw [cs_rot _ _ h', sn_rot _ _ h', rot_rot' _ _ (cs_sn x x.2)]
  continuous_toFun := (continuous_rot cont_cs cont_sn continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_rot cont_cs cont_sn.neg continuous_subtype_val).subtype_mk _

noncomputable def projC (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div]; simp [h])⟩

theorem projC_coe {z : ℂ} (hz : z ≠ 0) : (projC z : ℂ) = z / (‖z‖ : ℂ) := by
  unfold projC
  exact congrArg (fun c : Circle => (c : ℂ)) (dif_neg hz)

noncomputable def zc (v : E3) : ℂ := ⟨v 0, v 1⟩

noncomputable def Φ (w : ℂ) : E3 := WithLp.toLp 2 ![1 + w.re / 2, 0, w.im / 2]

theorem dist_circle_sq (x y : E3) (hy : y ∈ circle) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]; simp [Real.dist_eq, sq_abs]

theorem circle_ne : (circle : Set E3).Nonempty :=
  ⟨WithLp.toLp 2 ![1, 0, 0], by simp [circle]⟩

theorem disproof : ¬ (∀ h : {x : E3 // x ∉ circle} ≃ₜ {x : E3 // x ∉ circle}, ∀ ε : ℝ, 0 < ε →
      ∃ hh : E3 ≃ₜ E3, ∀ x : {x : E3 // x ∉ circle},
        ε < Metric.infDist (x : E3) circle → hh x = (h x : E3)) := by
  intro H
  obtain ⟨hh, hhh⟩ := H hT (1 / 4) (by norm_num)
  have key1 : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, zc (hh (Φ w)) ≠ 0 := by
    intro w hw hz
    set q := hh (Φ w)
    have hq0 : q 0 = 0 := congrArg Complex.re hz
    have hq1 : q 1 = 0 := congrArg Complex.im hz
    have hq : q ∉ circle := by
      rintro ⟨h1, _⟩; rw [hq0, hq1] at h1; norm_num at h1
    have hd : (1 : ℝ) ≤ Metric.infDist q circle := by
      rw [Metric.le_infDist circle_ne]
      intro y hy
      rw [dist_circle_sq q y hy, hq0, hq1]
      rw [show (1 : ℝ) = √1 by simp]
      apply Real.sqrt_le_sqrt
      nlinarith [hy.1, sq_nonneg (q 2 - y 2)]
    have e1 := hhh ⟨q, hq⟩ (by linarith)
    have e2 : ((hT ⟨q, hq⟩ : {x : E3 // x ∉ circle}) : E3) = q := by
      change rot (cs q) (sn q) q = q
      ext i; fin_cases i
      · simp only [Fin.zero_eta, rot0, hq0, hq1]; ring
      · simp only [Fin.mk_one, rot1, hq0, hq1]; ring
      · rfl
    rw [e2] at e1
    have e3 : q = Φ w := hh.injective e1
    have e4 : q 0 = 1 + w.re / 2 := by rw [e3]; rfl
    have : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans (by simpa using hw)
    rw [hq0] at e4
    have := abs_le.1 this
    linarith
  let F : ℂ → Circle := fun w => projC (zc (hh (Φ w)))
  have hF : ContinuousOn F (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    let g : {z : ℂ // z ≠ 0} → Circle := fun z => ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by rw [norm_div]; simp [z.2])⟩
    have hg : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.div continuous_subtype_val (by fun_prop) (fun z => ?_)
      exact_mod_cast norm_ne_zero_iff.2 z.2
    let k : Metric.closedBall (0 : ℂ) 1 → {z : ℂ // z ≠ 0} := fun w => ⟨zc (hh (Φ w)), key1 w w.2⟩
    have hk : Continuous k := by
      refine Continuous.subtype_mk ?_ _
      have hΦ : Continuous Φ := by
        unfold Φ
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
      have hz : Continuous zc := by
        have : zc = fun v : E3 => ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I := by
          funext v; apply Complex.ext <;> simp [zc]
        rw [this]; fun_prop
      exact hz.comp (hh.continuous.comp (hΦ.comp continuous_subtype_val))
    show Continuous (fun w : Metric.closedBall (0 : ℂ) 1 => F w)
    have : (fun w : Metric.closedBall (0 : ℂ) 1 => F w) = g ∘ k := by
      funext w
      simp only [Function.comp, F, projC, g, k]
      exact dif_neg (key1 w w.2)
    rw [this]; exact hg.comp hk
  refine no_retract F hF (fun s => ?_)
  have hre : (Circle.exp s : ℂ).re = Real.cos s := by simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : (Circle.exp s : ℂ).im = Real.sin s := by simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  set x := Φ (Circle.exp s : ℂ) with hxdef
  have hx0 : x 0 = 1 + Real.cos s / 2 := by rw [hxdef, ← hre]; rfl
  have hx1 : x 1 = 0 := rfl
  have hx2 : x 2 = Real.sin s / 2 := by rw [hxdef, ← him]; rfl
  have hcs := Real.sin_sq_add_cos_sq s
  have hc1 := Real.cos_le_one s
  have hc2 := Real.neg_one_le_cos s
  have hxpos : 0 < x 0 := by rw [hx0]; linarith
  have hx : x ∉ circle := by
    rintro ⟨h1, h2⟩
    rw [hx0, hx1] at h1; rw [hx2] at h2
    have hs : Real.sin s = 0 := by linarith
    rw [hs] at hcs
    nlinarith
  have hd : (1 / 2 : ℝ) ≤ Metric.infDist x circle := by
    rw [Metric.le_infDist circle_ne]
    intro y hy
    rw [dist_circle_sq x y hy, hx1, hy.2]
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    have hy0 : y 0 ≤ 1 := by nlinarith [hy.1, sq_nonneg (y 1), sq_nonneg (y 0 - 1)]
    rw [hx0, hx2]
    nlinarith [hy.1, mul_le_mul_of_nonneg_left hy0 hxpos.le]
  have e1 := hhh ⟨x, hx⟩ (by linarith)
  have hrho : rho x = x 0 := by
    unfold rho; rw [hx1]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    exact Real.sqrt_sq hxpos.le
  have hdd : dd x = 1 / 2 := by
    unfold dd; rw [hrho, hx0, hx2]
    rw [show (1 + Real.cos s / 2 - 1) ^ 2 + (Real.sin s / 2) ^ 2 = (1 / 2) ^ 2 by
      linear_combination hcs / 4]
    exact Real.sqrt_sq (by norm_num)
  have hcsx : cs x = Real.cos s := by unfold cs; rw [hrho, hdd, hx0]; ring
  have hsnx : sn x = Real.sin s := by unfold sn; rw [hdd, hx2]; ring
  have e2 : zc (hh x) = ((x 0 : ℝ) : ℂ) * (Circle.exp s : ℂ) := by
    rw [e1]
    change zc (rot (cs x) (sn x) x) = _
    rw [hcsx, hsnx]
    apply Complex.ext
    · simp only [zc, rot0, hx1]
      rw [Complex.mul_re, hre, him]; simp
    · simp only [zc, rot1, hx1]
      rw [Complex.mul_im, hre, him]; simp
  have hz0 : zc (hh x) ≠ 0 := by
    rw [e2]; exact mul_ne_zero (by exact_mod_cast hxpos.ne') (Circle.coe_ne_zero _)
  show projC (zc (hh x)) = Circle.exp s
  apply Circle.ext
  rw [projC_coe hz0, e2, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hxpos]
  field_simp [show ((x 0 : ℝ) : ℂ) ≠ 0 by exact_mod_cast hxpos.ne']

end OMA.P352950

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352950.main) := OMA.P352950.disproof
