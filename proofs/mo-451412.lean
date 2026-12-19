import OMAStatements.S_mo_451412
import Mathlib
open MeasureTheory Real SchwartzMap Bornology
open scoped RealInnerProductSpace LineDeriv
noncomputable section
namespace OMA_Helpers
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
abbrev S (d : ℕ) := SchwartzMap (E d) ℂ
open LineDeriv
abbrev A (d : ℕ) := S d × S d
def e (i : Fin d) : E d := EuclideanSpace.single i 1

def Y (i : Fin d) : S d →L[ℝ] S d := smulLeftCLM ℂ (EuclideanSpace.proj i)
def N : S d →L[ℝ] S d := smulLeftCLM ℂ (fun x : E d => ‖x‖ ^ 2)
def D (i : Fin d) : S d →L[ℝ] S d := lineDerivOpCLM ℝ (S d) (e i)

@[simp] lemma Yapp (i : Fin d) (f : S d) (x : E d) :
    Y i f x = (x i : ℂ) * f x := by
  rw [Y, smulLeftCLM_apply (EuclideanSpace.proj i).hasTemperateGrowth]
  exact Complex.real_smul
@[simp] lemma Napp (f : S d) (x : E d) :
    N f x = (‖x‖ : ℂ)^2 * f x := by
  rw [N, smulLeftCLM_apply (Function.hasTemperateGrowth_norm_sq _)]
  simp only [Complex.real_smul, Complex.ofReal_pow]
@[simp] lemma Dapp (i : Fin d) (f : S d) (x : E d) :
    D i f x = fderiv ℝ f x (e i) := by
  rw [D, lineDerivOpCLM_apply, lineDerivOp_apply, (f.differentiable x).lineDeriv_eq_fderiv]

def a₁ : A d →L[ℝ] S d := ContinuousLinearMap.fst _ _ _
def a₂ : A d →L[ℝ] S d := ContinuousLinearMap.snd _ _ _
def P : A d →L[ℝ] A d := a₂.prod (N.comp a₁)
def Q (i : Fin d) : A d →L[ℝ] A d :=
  (a₁ + (Y i).comp ((Y i).comp a₁)).prod (a₂ + (Y i).comp ((Y i).comp a₂))
def L (i : Fin d) : A d →L[ℝ] A d :=
  ((Y i).comp ((D i).comp a₂)).prod
    ((Y i).comp ((Y i).comp a₁ + N.comp ((D i).comp a₁)))

def rot (f : S d) (R : E d ≃ₗᵢ[ℝ] E d) : S d :=
  compCLMOfContinuousLinearEquiv ℝ R.toContinuousLinearEquiv f

lemma rotBound (f : S d) : IsVonNBounded ℝ (Set.range (rot f)) := by
  rw [(schwartz_withSeminorms ℝ (E d) ℂ).isVonNBounded_iff_seminorm_bounded]
  rintro ⟨k,n⟩
  refine ⟨SchwartzMap.seminorm ℝ k n f + 1, by positivity, ?_⟩
  rintro _ ⟨R,rfl⟩
  refine lt_of_le_of_lt (seminorm_le_bound ℝ k n _
    (show 0 ≤ SchwartzMap.seminorm ℝ k n f from apply_nonneg _ _) ?_)
    (lt_add_one _)
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (f ∘ R) x‖ ≤ _
  rw [R.norm_iteratedFDeriv_comp_right]
  simpa using f.le_seminorm ℝ k n (R x)

def Z (T : ℝ) (x : E d) := Complex.exp (↑(T*‖x‖) * Complex.I)
def K (T : ℝ) (f : A d) (x : E d) := Z T x * (f.1 x + f.2 x / ↑‖x‖)
lemma KP (T : ℝ) (f : A d) :
    K T (P f) = fun x => Z T x * (f.2 x + ↑‖x‖ * f.1 x) := by
  funext x
  simp [K,P,a₁,a₂]
  by_cases h : x = 0
  · simp [h]
  left
  field_simp

lemma dKP (T : ℝ) (f : A d) (x : E d) (hx : x ≠ 0) :
    DifferentiableAt ℝ (K T (P f)) x ∧ ∀ i : Fin d,
    (x i : ℂ) * fderiv ℝ (K T (P f)) x (e i) =
    Complex.I * T * (x i : ℂ)^2 * K T f x + K T (L i f) x := by
  have H := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  simp only [sqrt_sq (norm_nonneg _)] at H
  have R := Complex.ofRealCLM.hasFDerivAt.comp x H
  have J := (((R.const_mul (T : ℂ)).mul_const Complex.I).cexp).mul
    ((f.2.differentiable x).hasFDerivAt.add (R.mul (f.1.differentiable x).hasFDerivAt))
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at J
  rw [KP]
  simp only [Z, Complex.ofReal_mul]
  refine ⟨J.differentiableAt, fun i => ?_⟩
  erw [J.fderiv]
  simp [K,Z,L,a₁,a₂,e,EuclideanSpace.inner_single_right]
  have hn : (↑‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  field_simp [hn]
  ring

open Asymptotics
lemma dzero {F G : E d → ℂ} (h : DifferentiableAt ℝ F 0) (k : ContinuousAt G 0)
    (hf : F 0 = 0) (hg : G 0 = 0) :
    HasFDerivAt (fun x => F x * G x) (0 : E d →L[ℝ] ℂ) 0 := by
  have a : G =o[nhds 0] (fun _ => (1 : ℝ)) := by
    rw [isLittleO_one_iff, ← hg]
    exact k
  have b := h.hasFDerivAt.isBigO_sub.norm_right.mul_isLittleO a
  rw [hasFDerivAt_iff_isLittleO]
  simp only [hf,hg,zero_mul,sub_zero,zero_apply,mul_one] at *
  exact b.of_norm_right

lemma kn (T : ℝ) (f : A d) (x : E d) :
    ‖K T f x‖ ≤ ‖f.1 x‖ + ‖f.2 x‖ / ‖x‖ := by
  rw [K,Z,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simpa using norm_add_le (f.1 x) (f.2 x / (↑‖x‖ : ℂ))

lemma uniformK {s : Set (A d)} (hs : IsVonNBounded ℝ s) :
    ∃ B > (0 : ℝ), ∀ f ∈ s, f.2 0 = 0 → ∀ T x, ‖K T f x‖ ≤ B := by
  obtain ⟨b,hb,h⟩ := (schwartz_withSeminorms ℝ (E d) ℂ).isVonNBounded_iff_seminorm_bounded.mp
    (hs.image a₁) (0,0)
  obtain ⟨c,hc,k⟩ := (schwartz_withSeminorms ℝ (E d) ℂ).isVonNBounded_iff_seminorm_bounded.mp
    (hs.image a₂) (0,1)
  refine ⟨b+c, by positivity, fun f hf hz T x => (kn T f x).trans (add_le_add ?_ ?_)⟩
  · simpa using (f.1.le_seminorm ℝ 0 0 x).trans (h _ ⟨f,hf,rfl⟩).le
  · have hh : ∀ z, ‖fderiv ℝ f.2 z‖ ≤ c := by
      intro z
      simpa [norm_iteratedFDeriv_one] using
        (f.2.le_seminorm ℝ 0 1 z).trans (k _ ⟨f,hf,rfl⟩).le
    have H := (convex_univ (𝕜 := ℝ) (E := E d)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => f.2.differentiable z) (fun z _ => hh z) (Set.mem_univ 0) (Set.mem_univ x)
    simp only [hz, sub_zero] at H
    exact div_le_of_le_mul₀ (norm_nonneg _) hc.le H

lemma intK (T : ℝ) (f : A d) (hz : f.2 0 = 0) {g : E d → ℂ}
    (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (fun x => g x * K T f x) := by
  obtain ⟨B,hB,H⟩ := uniformK (isVonNBounded_singleton f)
  have I : Integrable ((Metric.ball (0 : E d) 1).indicator (fun _ => B)) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  apply (I.add (f.1.integrable.norm.add f.2.integrable.norm)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold K Z
    fun_prop
  filter_upwards with x
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hb x)).trans ?_
  simp only [Pi.add_apply,Set.indicator,Metric.mem_ball,dist_zero_right]
  split
  · exact (H f rfl hz T x).trans (le_add_of_nonneg_right (by positivity))
  · rename_i h
    rw [zero_add]
    exact (kn T f x).trans (add_le_add le_rfl (div_le_self (norm_nonneg _) (le_of_not_gt h)))

def W (b u : ℝ) : ℝ := (1 + b*u^2)⁻¹
lemma wp {b : ℝ} (hb : 1 ≤ b) (u : ℝ) : 0 < W b u := by
  have : 0 < b := by linarith
  unfold W
  positivity
lemma wl {b : ℝ} (hb : 1 ≤ b) (u : ℝ) : W b u ≤ 1 :=
  inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
lemma wy {b : ℝ} (hb : 1 ≤ b) (u : ℝ) : |u * W b u| ≤ 1 := by
  rw [abs_mul, abs_of_pos (wp hb u), W, ← div_eq_mul_inv, div_le_one (by nlinarith [sq_nonneg u])]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u+1), sq_nonneg u],
    by nlinarith [sq_nonneg (u-1), sq_nonneg u]⟩
lemma wd {b : ℝ} (hb : 1 ≤ b) : Differentiable ℝ (W b) := by
  have : 0 < b := by linarith
  unfold W
  fun_prop (disch := intros; positivity)
lemma dw {b : ℝ} (hb : 1 ≤ b) (u : ℝ) :
    HasDerivAt (fun v => v * W b v) (W b u * (2 * W b u - 1)) u := by
  have hh : 1 + b*u^2 ≠ 0 := by nlinarith [sq_nonneg u]
  convert! (hasDerivAt_id' u).mul
    ((((hasDerivAt_id' u).pow 2).const_mul b).const_add 1 |>.inv hh) using 1
  unfold W
  simp
  field_simp
  ring

def Flat (i : Fin d) (g : E d → ℂ) := ∀ (x : E d) (t : ℝ), g (x + t • e i) = g x

lemma Flat.zero {i : Fin d} {g : E d → ℂ} (h : Flat i g) (hg : Differentiable ℝ g)
    (x : E d) : fderiv ℝ g x (e i) = 0 := by
  rw [← (hg x).lineDeriv_eq_fderiv, lineDeriv, funext (h x), deriv_const]

lemma dwg {b : ℝ} (hb : 1 ≤ b) (i : Fin d) {g : E d → ℂ} (hg : Differentiable ℝ g)
    (hf : Flat i g) (x : E d) :
    let F : E d → ℂ := fun y => g y * ↑(y i * W b (y i))
    DifferentiableAt ℝ F x ∧ fderiv ℝ F x (e i) = g x * ↑(W b (x i) * (2 * W b (x i) - 1)) := by
  have h := (hg x).hasFDerivAt.mul (Complex.ofRealCLM.hasFDerivAt.comp x
    ((dw hb (x i)).comp_hasFDerivAt x (EuclideanSpace.proj i).hasFDerivAt))
  refine ⟨h.differentiableAt, ?_⟩
  dsimp only
  erw [h.fderiv]
  simp [e, show (fderiv ℝ g x) (EuclideanSpace.single i 1) = 0 from hf.zero hg x]

def m (j : Bool) (b u : ℝ) := if j then W b u * (2 * W b u - 1) else W b u
lemma md (j : Bool) {b : ℝ} (hb : 1 ≤ b) : Differentiable ℝ (m j b) := by
  cases j
  · exact wd hb
  · exact (wd hb).mul ((differentiable_const _ |>.mul (wd hb)).sub (differentiable_const _))
lemma mb (j : Bool) {b : ℝ} (hb : 1 ≤ b) (u : ℝ) : |m j b u| ≤ W b u := by
  have H := wp hb u
  cases j
  · exact (abs_of_pos H).le
  · simp only [m, if_true, abs_mul, abs_of_pos H]
    exact mul_le_of_le_one_right H.le (abs_le.mpr ⟨by linarith, by linarith [wl hb u]⟩)

def step (j : Bool) (b : ℝ) (i : Fin d) (g : E d → ℂ) (x : E d) := g x * ↑(m j b (x i))
lemma sd (j : Bool) {b : ℝ} (hb : 1 ≤ b) (i : Fin d) {g : E d → ℂ}
    (hg : Differentiable ℝ g) : Differentiable ℝ (step j b i g) :=
  hg.mul (Complex.ofRealCLM.differentiable.comp
    ((md j hb).comp (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable))
lemma sb (j : Bool) {b : ℝ} (hb : 1 ≤ b) (i : Fin d) (g : E d → ℂ) (x : E d) :
    ‖step j b i g x‖ ≤ ‖g x‖ * W b (x i) := by
  rw [step, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mb j hb _) (norm_nonneg _)

lemma pzero (f : A d) : (P f).2 0 = 0 := by simp [P,a₁]
lemma qzero (f : A d) (h : f.2 0 = 0) (i : Fin d) : (Q i f).2 0 = 0 := by
  simp [Q,a₂,h]
lemma lzero (f : A d) (i : Fin d) : (L i f).2 0 = 0 := by simp [L]

lemma vanish (H : E d → ℂ) (i : Fin d) (hd : Differentiable ℝ H)
    (hi : Integrable H) (hj : Integrable (fun x => fderiv ℝ H x (e i))) :
    (∫ x, fderiv ℝ H x (e i)) = 0 := by
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := e i) (f := fun _ => (1 : ℂ)) (g := H)
    (by simp) (by simpa) (by simpa) (fun _ _ => differentiableAt_const _) (fun x _ => hd x)

lemma chooseC (T : ℝ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * Complex.I * T = ↑|T| := by
  rcases le_total 0 T with h|h
  · exact ⟨-Complex.I, by simp, by simp [abs_of_nonneg h]⟩
  · exact ⟨Complex.I, by simp, by simp [abs_of_nonpos h]⟩

lemma alg (T : ℝ) (c : ℂ) (hc : c * Complex.I * T = ↑|T|) (f : A d)
    (i : Fin d) (g : E d → ℂ) (x : E d) (hx : x ≠ 0) :
    c * (g x * ↑(x i * W (1+|T|) (x i)) * fderiv ℝ (K T (P f)) x (e i)) =
    g x * K T f x - step false (1+|T|) i g x * K T (Q i f) x +
    c * (step false (1+|T|) i g x * K T (L i f) x) := by
  have H := (dKP T f x hx).2 i
  have H' : (↑(W (1+|T|) (x i)) : ℂ) * (1 + (1 + (↑|T| : ℂ)) * (x i : ℂ)^2) = 1 := by
    unfold W
    exact_mod_cast inv_mul_cancel₀ (show 1 + (1+|T|)*(x i)^2 ≠ 0 by positivity)
  have he : K T (Q i f) x = (1 + (x i : ℂ)^2) * K T f x := by
    simp [Q,K,a₁,a₂]
    ring
  rw [he]
  simp only [step,m,Bool.false_eq_true,if_false,Complex.ofReal_mul]
  linear_combination c * g x * ↑(W (1+|T|) (x i)) * H + g x * K T f x * H' +
    g x * ↑(W (1+|T|) (x i)) * (x i : ℂ)^2 * K T f x * hc

lemma ibp (T : ℝ) (f : A d) (hz : f.2 0 = 0) (i : Fin d) (g : E d → ℂ)
    (hg : Differentiable ℝ g) (hf : Flat i g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    ‖∫ x, g x * K T f x‖ ≤
    ‖∫ x, step false (1+|T|) i g x * K T (Q i f) x‖ +
    ‖∫ x, step false (1+|T|) i g x * K T (L i f) x‖ +
    ‖∫ x, step true (1+|T|) i g x * K T (P f) x‖ := by
  obtain ⟨c,hc,he⟩ := chooseC T
  have h : 1 ≤ 1+|T| := le_add_of_nonneg_right (abs_nonneg _)
  let F : E d → ℂ := fun y => g y * ↑(y i * W (1+|T|) (y i))
  have hd : Differentiable ℝ F := fun x => (dwg h i hg hf x).1
  let G := K T (P f)
  have h0 : HasFDerivAt (fun x => F x * G x) (0 : E d →L[ℝ] ℂ) 0 := by
    apply dzero (hd 0)
    · unfold G
      rw [KP]
      unfold Z
      fun_prop
    · simp [F]
    · simp [G,K,P,a₂,hz]
  have dp : Differentiable ℝ (fun x => F x * G x) := by
    intro x
    by_cases hx : x = 0
    · exact hx.symm ▸ h0.differentiableAt
    exact (hd x).mul (dKP T f x hx).1
  have ip : Integrable (fun x => F x * G x) :=
    intK T (P f) (pzero f) hd.continuous (fun x => by
      unfold F
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_one₀ (hb x) (abs_nonneg _) (wy h _))
  have I (j : Bool) (p : A d) (hp : p.2 0 = 0) := intK T p hp (sd j h i hg).continuous
    (fun x => (sb j h i g x).trans (mul_le_one₀ (hb x) (wp h _).le (wl h _)))
  have iq := I false _ (qzero f hz i)
  have il := I false _ (lzero f i)
  have iz := I true _ (pzero f)
  have ig := intK T f hz hg.continuous hb
  let V := fun x => fderiv ℝ (fun y => F y * G y) x (e i)
  have eq : (fun x => c * V x) = fun x =>
      g x * K T f x - step false (1+|T|) i g x * K T (Q i f) x +
      c * (step false (1+|T|) i g x * K T (L i f) x) +
      c * (step true (1+|T|) i g x * K T (P f) x) := by
    funext x
    unfold V
    by_cases hx : x = 0
    · subst x
      rw [h0.fderiv]
      simp [K,step,m,W,Q,L,P,a₁,a₂,hz]
    have H := (hd x).hasFDerivAt.mul
      (show DifferentiableAt ℝ G x from (dKP T f x hx).1).hasFDerivAt
    erw [H.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      show fderiv ℝ F x (e i) = _ from (dwg h i hg hf x).2, mul_add]
    rw [show c * (F x * fderiv ℝ G x (e i)) = _ from alg T c he f i g x hx]
    unfold G step m
    simp only [if_true,Bool.false_eq_true,if_false]
    ring
  have iv : Integrable V := by
    have H : Integrable (fun x => c * V x) := by
      rw [eq]
      exact (((ig.sub iq).add (il.const_mul c)).add (iz.const_mul c))
    have hn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
    simpa [← mul_assoc,hn] using H.const_mul c⁻¹
  have HH := congrArg (fun u : E d → ℂ => ∫ x, u x) eq
  erw [integral_const_mul, show (∫ x, V x) = 0 from vanish _ i dp ip iv, mul_zero,
    integral_add ((ig.sub iq).add (il.const_mul c)) (iz.const_mul c),
    integral_add (ig.sub iq) (il.const_mul c), integral_sub ig iq,
    integral_const_mul, integral_const_mul] at HH
  have aux (a b l p : ℂ) (ha : 0 = a-b+c*l+c*p) : ‖a‖ ≤ ‖b‖+‖l‖+‖p‖ := by
    rw [show a = b-c*l-c*p by linear_combination -ha]
    simpa [norm_mul,hc] using (norm_sub_le (b-c*l) (c*p)).trans
      (add_le_add_left (norm_sub_le b (c*l)) _)
  exact aux _ _ _ _ HH

variable [NeZero d]

def b (T : ℝ) (i : Fin d) : ℝ := if i = 0 then 1 else 1+T
lemma bl {T : ℝ} (ht : 0 ≤ T) (i : Fin d) : 1 ≤ b T i := by
  unfold b
  split <;> linarith

def weight (s : Finset (Fin d)) (T : ℝ) (x : E d) := ∏ i ∈ sᶜ, W (b T i) (x i)
def mass (d : ℕ) [NeZero d] (T : ℝ) := ∫ x : E d, weight ∅ T x

lemma wint {c : ℝ} (hc : 1 ≤ c) : Integrable (W c) := by
  apply integrable_inv_one_add_sq.mono' (wd hc).continuous.aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_pos (wp hc _), W]
  exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg u])

lemma weightInt {T : ℝ} (ht : 0 ≤ T) : Integrable (weight (d := d) ∅ T) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  simp only [Function.comp_def, weight, Finset.compl_empty]
  exact Integrable.fintype_prod (μ := fun _ => volume) (f := fun i : Fin d => W (b T i))
    (fun i => wint (bl ht i))

lemma wscale {c : ℝ} (hc : 1 ≤ c) :
    (∫ x, W c x) = (√c)⁻¹ * (∫ x, W 1 x) := by
  have he : W c = fun x : ℝ => W 1 (√c • x) := by
    funext x
    simp [W, mul_pow, sq_sqrt (show 0 ≤ c by linarith)]
  rw [he, Measure.integral_comp_smul]
  simp [abs_of_nonneg (sqrt_nonneg _)]

lemma mass_eq {T : ℝ} (ht : 0 ≤ T) :
    mass d T = (∫ x, W 1 x) ^ d * (√(1+T))⁻¹ ^ (d-1) := by
  unfold mass
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  simp only [weight, Finset.compl_empty]
  rw [integral_fintype_prod_volume_eq_prod (fun i : Fin d => W (b T i))]
  simp_rw [fun i : Fin d => wscale (bl ht i)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin d))]
  have hh : ∏ i ∈ Finset.univ.erase (0 : Fin d), (√(b T i))⁻¹ =
      (√(1+T))⁻¹ ^ (d-1) := by
    rw [Finset.prod_congr (s₂ := Finset.univ.erase (0 : Fin d))
      (g := fun _ => (√(1+T))⁻¹) rfl (fun i hi => by rw [b, if_neg (Finset.mem_erase.mp hi).1])]
    simp
  rw [hh]
  simp [b, mul_comm]

structure Good (s : Finset (Fin d)) (T : ℝ) (g : E d → ℂ) : Prop where
  diff : Differentiable ℝ g
  flat : ∀ i ∈ s, Flat i g
  bound : ∀ x, ‖g x‖ ≤ weight s T x

omit [NeZero d] in
lemma shift {i k : Fin d} (h : i ≠ k) (x : E d) (t : ℝ) :
    (x + t • e i) k = x k := by
  simp [e, Ne.symm h]

lemma advance {T : ℝ} (ht : 0 ≤ T) {s : Finset (Fin d)} {i : Fin d}
    (hi : i ∉ s) (hz : i ≠ 0) {g : E d → ℂ} (hg : Good (insert i s) T g) (j : Bool) :
    Good s T (step j (1+T) i g) := by
  have h : 1 ≤ 1+T := by linarith
  refine ⟨sd j h i hg.diff, ?_, ?_⟩
  · intro k hk x t
    have H : k ≠ i := by rintro rfl; contradiction
    simp only [step, hg.flat k (Finset.mem_insert_of_mem hk) x t, shift H]
  · intro x
    refine (sb j h i g x).trans ((mul_le_mul_of_nonneg_right (hg.bound x) (wp h _).le).trans_eq ?_)
    have eq : (insert i s)ᶜ = (sᶜ).erase i := by
      ext k
      simp
    unfold weight
    rw [eq, ← show b T i = 1+T by simp [b,hz], Finset.prod_erase_mul _ _ (by simpa using hi)]

lemma weight_le {T : ℝ} (ht : 0 ≤ T) (s : Finset (Fin d)) (x : E d) :
    weight s T x ≤ 1 :=
  Finset.prod_le_one (fun i _ => (wp (bl ht i) _).le) (fun i _ => wl (bl ht i) _)

lemma estimate (s : Finset (Fin d)) (hs : 0 ∉ s) (B : Set (A d)) (hB : IsVonNBounded ℝ B) :
    ∃ C > (0 : ℝ), ∀ f ∈ B, f.2 0 = 0 → ∀ T : ℝ, ∀ g, Good s |T| g →
      ‖∫ x, g x * K T f x‖ ≤ C * mass d |T| := by
  induction s using Finset.induction_on generalizing B with
  | empty =>
    obtain ⟨C,hC,h⟩ := uniformK hB
    refine ⟨C,hC,fun f hf hz T g hg => ?_⟩
    rw [mass, ← integral_const_mul]
    apply norm_integral_le_of_norm_le ((weightInt (abs_nonneg T)).const_mul C)
    filter_upwards with x
    rw [norm_mul, mul_comm]
    exact mul_le_mul (h f hf hz T x) (hg.bound x) (norm_nonneg _) hC.le
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, not_or] at hs
    obtain ⟨C,hC,H⟩ := ih hs.2 _ (hB.image (Q i))
    obtain ⟨M,hM,U⟩ := ih hs.2 _ (hB.image (L i))
    obtain ⟨D,hD,J⟩ := ih hs.2 _ (hB.image P)
    refine ⟨C+M+D, by positivity, fun f hf hz T g hg => ?_⟩
    have ht := abs_nonneg T
    rw [add_mul,add_mul]
    exact (ibp T f hz i g hg.diff (hg.flat i (by simp))
      (fun x => (hg.bound x).trans (weight_le ht _ _))).trans (add_le_add (add_le_add
      (H _ ⟨f,hf,rfl⟩ (qzero f hz i) T _ (advance ht hi (Ne.symm hs.1) hg false))
      (U _ ⟨f,hf,rfl⟩ (lzero f i) T _ (advance ht hi (Ne.symm hs.1) hg false)))
      (J _ ⟨f,hf,rfl⟩ (pzero f) T _ (advance ht hi (Ne.symm hs.1) hg true)))

def init : S d →L[ℝ] A d :=
  (ContinuousLinearMap.id ℝ (S d) + (Y 0).comp (Y 0)).prod 0

def phase (c : ℝ) (x : E d) := Complex.exp (↑(c * x 0) * Complex.I)
def axial (c : ℝ) (x : E d) := phase c x * (W 1 (x 0) : ℂ)

lemma axialGood (T c : ℝ) :
    Good (Finset.univ.erase (0 : Fin d)) T (axial c) := by
  have hd : Differentiable ℝ (fun x : E d => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).differentiable
  refine ⟨?_, ?_, ?_⟩
  · have H := (wd (le_refl (1:ℝ))).comp hd
    unfold axial phase
    fun_prop
  · intro i hi x t
    simp only [axial, phase, shift (Finset.mem_erase.mp hi).1]
  · intro x
    have H : (Finset.univ.erase (0 : Fin d))ᶜ = {0} := by ext; simp
    simp [axial, phase, weight, H, b, -Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I,
      abs_of_pos (wp (le_refl 1) (x 0))]

lemma cancel (T c : ℝ) (f : S d) (x : E d) :
    axial c x * K T (init f) x = phase c x * (Z T x * f x) := by
  have hw : (W 1 (x 0) : ℂ) * (1 + (x 0 : ℂ)^2) = 1 := by
    simp only [W, one_mul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_pow]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
  simp [axial, K, init]
  linear_combination phase c x * Z T x * f x * hw

lemma axis (x : E d) : ∃ R : E d ≃ₗᵢ[ℝ] E d, ∀ y, ⟪R y, x⟫ = ‖x‖ * y 0 := by
  let z : E d := ‖x‖ • e 0
  have hz : ‖z‖ = ‖x‖ := by simp [z, e, norm_smul]
  let R := (Submodule.span ℝ ({z-x} : Set (E d)))ᗮ.reflection
  have hr : R z = x := Submodule.reflection_sub hz
  refine ⟨R, fun y => ?_⟩
  calc
    _ = ⟪R y, R z⟫ := by rw [hr]
    _ = ⟪y, z⟫ := R.inner_map_map _ _
    _ = _ := by simp [z,e,inner_smul_right, EuclideanSpace.inner_single_right]

omit [NeZero d] in
lemma rescale (F : E d → ℂ) {a : ℝ} (ha : 0 < a) (R : E d ≃ₗᵢ[ℝ] E d) :
    (∫ x, F x) = a ^ d • ∫ y, F (a • R y) := by
  rw [R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun z => F (a • z)), Measure.integral_comp_smul]
  simp [E, abs_of_pos ha, ha.ne']

lemma decay (u : ℝ) :
    (√(1 + |u|))⁻¹ ^ (d-1) ≤
    (1 + u^2) ^ (-((d : ℝ) - 1) / 4) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have he : -((d : ℝ) - 1) / 2 = -(1/2 : ℝ) * ((d-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  have h : √(1+u^2) ≤ 1 + |u| := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs u, abs_nonneg u]⟩
  have H := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < √(1+u^2)) h
    (show -((d : ℝ) - 1) / 2 ≤ 0 by
      have : (1:ℝ) ≤ d := by exact_mod_cast hd
      linarith)
  rw [Real.sqrt_eq_rpow (1+u^2), ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (-((d : ℝ)-1)/2) = -((d : ℝ)-1)/4 by ring,
    he, Real.rpow_mul_natCast (by positivity), Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow] at H
  exact H

lemma posInt : 0 < ∫ x, W 1 x :=
  integral_pos_of_integrable_nonneg_nonzero (wd (le_refl 1)).continuous
    (wint (le_refl 1)) (fun x => (wp (le_refl 1) x).le) (wp (le_refl 1) 0).ne'

lemma transform (f : S d) {a : ℝ} (ha : 0 < a) (t : ℝ) (x : E d)
    (R : E d ≃ₗᵢ[ℝ] E d) (hr : ∀ y, ⟪R y, x⟫ = ‖x‖ * y 0) :
    OMA.S_mo_451412.wave d f a t x =
      a ^ d • ∫ y, axial (a * ‖x‖) y * K (a*t) (init (rot f R)) y := by
  rw [OMA.S_mo_451412.wave, rescale _ ha R]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [cancel, norm_smul, Real.norm_eq_abs, abs_of_pos ha, R.norm_map,
    inv_smul_smul₀ ha.ne', real_inner_comm (a • R y) x, real_inner_smul_left, hr,
    phase, Z, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_451412.main := by
  intro d hd f
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C,hC,H⟩ := estimate (Finset.univ.erase (0 : Fin d)) (by simp) _
    ((rotBound f).image init)
  refine ⟨C * (∫ x, W 1 x)^d, mul_pos hC (pow_pos posInt _), ?_⟩
  intro a t x ha
  obtain ⟨R,hr⟩ := axis x
  have h := H (init (rot f R)) ⟨_, ⟨R,rfl⟩, rfl⟩ (by simp [init])
    (a*t) _ (axialGood _ (a * ‖x‖))
  rw [mass_eq (abs_nonneg _)] at h
  rw [transform f ha t x R hr, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ha _)]
  refine (mul_le_mul_of_nonneg_left h (pow_pos ha d).le).trans ?_
  have hu := mul_le_mul_of_nonneg_left (decay (d := d) (a*t))
    (mul_pos (mul_pos hC (pow_pos posInt d)) (pow_pos ha d)).le
  exact le_trans (le_of_eq (by ring)) hu
