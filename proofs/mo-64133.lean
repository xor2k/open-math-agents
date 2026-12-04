import OMAStatements.S_mo_64133
open OMA.S_mo_64133
open scoped Matrix BigOperators
open Matrix Complex Set
open scoped ComplexConjugate
namespace MO64133

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def C (x : ℝ) : ℝ := (1 - x ^ 2) / (1 + x ^ 2)
noncomputable def S (x : ℝ) : ℝ := (2 * x) / (1 + x ^ 2)

lemma circle (x : ℝ) : C x ^ 2 + S x ^ 2 = 1 := by
  unfold C S
  field_simp
  ring

noncomputable def D (a p : ℝ) : M :=
  !![(a : ℂ) + (p : ℂ) * I, 0; 0, (a : ℂ) - (p : ℂ) * I]

noncomputable def E (b q : ℝ) : M :=
  !![(b : ℂ), (q : ℂ) * I; (q : ℂ) * I, (b : ℂ)]

lemma ddet (a p : ℝ) (h : a ^ 2 + p ^ 2 = 1) : (D a p).det = 1 := by
  have hc : (a : ℂ) ^ 2 + (p : ℂ) ^ 2 = 1 := by exact_mod_cast h
  simp [D, Matrix.det_fin_two]
  linear_combination hc - (p : ℂ)^2 * Complex.I_sq

lemma edet (b q : ℝ) (h : b ^ 2 + q ^ 2 = 1) : (E b q).det = 1 := by
  have hc : (b : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast h
  simp [E, Matrix.det_fin_two]
  linear_combination hc - (q : ℂ)^2 * Complex.I_sq

lemma dunit (a p : ℝ) (h : a ^ 2 + p ^ 2 = 1) : D a p ∈ U 2 := by
  have hc : (a : ℂ) ^ 2 + (p : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
    linear_combination hc - (p : ℂ)^2 * Complex.I_sq

lemma eunit (b q : ℝ) (h : b ^ 2 + q ^ 2 = 1) : E b q ∈ U 2 := by
  have hc : (b : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
    first | (ring; done) | linear_combination hc - (q : ℂ)^2 * Complex.I_sq

noncomputable def par (t : ℝ) : ℝ := 2 * (1 - t)
noncomputable def twist (t : ℝ) : ℝ := par t * (2 - par t) / 2

noncomputable def A (t : ℝ) : U 2 :=
  ⟨D (C (par t)) (S (par t)), dunit _ _ (circle _)⟩

noncomputable def B (t : ℝ) : U 2 :=
  ⟨E (C (twist t)) (S (twist t)), eunit _ _ (circle _)⟩

lemma Aone : A 1 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, D, C, S, par, Matrix.one_apply]

lemma Bone : B 1 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B, E, C, S, par, twist, Matrix.one_apply]

lemma Bzero : B 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B, E, C, S, par, twist, Matrix.one_apply]

noncomputable def coeff (i : Fin 2) (t : ℝ) : U 2 :=
  if i = 0 then (A t)⁻¹ else (B t)⁻¹

def powers (i : Fin 2) : ℤ := if i = 0 then 2 else -1

lemma coeffSmooth (i : Fin 2) : SmoothPath (coeff i) := by
  unfold SmoothPath
  apply ContDiff.contDiffOn
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro k
  have hc : ContDiff ℝ ⊤ C := by
    unfold C
    apply ContDiff.div <;> first | fun_prop | intro x; positivity
  have hs : ContDiff ℝ ⊤ S := by
    unfold S
    apply ContDiff.div <;> first | fun_prop | intro x; positivity
  have hp : ContDiff ℝ ⊤ par := by unfold par; fun_prop
  have ht : ContDiff ℝ ⊤ twist := by unfold twist par; fun_prop
  have hr : ContDiff ℝ ⊤ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hca := hr.comp (hc.comp hp)
  have hsa := hr.comp (hs.comp hp)
  have hcb := hr.comp (hc.comp ht)
  have hsb := hr.comp (hs.comp ht)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [coeff, A, B, D, E, Matrix.star_apply] <;> fun_prop

lemma wordEq {t : ℝ} {X : U 2}
    (h : wordMap (fun i => coeff i t) powers X = 1) :
    X ^ 2 = A t * X * B t := by
  have h' : (A t)⁻¹ * X ^ 2 * (B t)⁻¹ * X⁻¹ = 1 := by
    simpa [wordMap, List.ofFn_succ, coeff, powers, mul_assoc] using h
  have h₁ : (A t)⁻¹ * X ^ 2 * (B t)⁻¹ = X := by
    calc
      _ = ((A t)⁻¹ * X ^ 2 * (B t)⁻¹ * X⁻¹) * X := by simp [mul_assoc]
      _ = X := by rw [h', one_mul]
  have h₂ : (A t)⁻¹ * X ^ 2 = X * B t := by
    calc
      _ = ((A t)⁻¹ * X ^ 2 * (B t)⁻¹) * B t := by simp [mul_assoc]
      _ = _ := by rw [h₁]
  exact (inv_mul_eq_iff_eq_mul.mp h₂).trans (mul_assoc _ _ _).symm

lemma matrixEq {t : ℝ} {X : U 2} (h : X ^ 2 = A t * X * B t) :
    (X : M) * (X : M) =
      D (C (par t)) (S (par t)) * (X : M) * E (C (twist t)) (S (twist t)) := by
  simpa [pow_two, Matrix.UnitaryGroup.mul_apply, A, B] using
    congrArg (fun z : U 2 => (z : M)) h

lemma detX {t : ℝ} {X : U 2} (h : X ^ 2 = A t * X * B t) : (X : M).det = 1 := by
  have hd := congrArg Matrix.det (matrixEq h)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, ddet _ _ (circle _),
    edet _ _ (circle _), one_mul, mul_one] at hd
  have hu := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp X.property)
  rw [Matrix.det_mul, Matrix.det_one] at hu
  have hn : (X : M).det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hu
    exact zero_ne_one hu
  apply mul_left_cancel₀ hn
  simpa using hd


noncomputable def tr (X : U 2) : ℝ := 2 * ((X : M) 0 0).re

lemma trcont : Continuous tr := by
  exact continuous_const.mul (Complex.continuous_re.comp
    (continuous_subtype_val.matrix_elem 0 0))

lemma entry00 {X : U 2} (h : (X : M).det = 1) :
    (X : M) 0 0 + (X : M) 1 1 = (tr X : ℂ) := by
  let Z : M := X
  let Y : M := !![Z 1 1, -Z 0 1; -Z 1 0, Z 0 0]
  have hdet : Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 = 1 := by
    simpa [Matrix.det_fin_two, Z] using h
  have hy : Y * Z = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | (ring; done) | linear_combination hdet
  have hz : Z * star Z = 1 := Matrix.mem_unitaryGroup_iff.mp X.property
  have he : Y = star Z := by
    calc
      Y = (Y * Z) * star Z := by rw [mul_assoc, hz, mul_one]
      _ = star Z := by rw [hy, one_mul]
  have hh := congrArg (fun T : M => T 0 0) he
  change Z 1 1 = star Z 0 0 at hh
  rw [Matrix.star_apply, Complex.star_def] at hh
  change Z 0 0 + Z 1 1 = (tr X : ℂ)
  rw [hh, Complex.add_conj]
  norm_cast

lemma cayley {X : U 2} (h : (X : M).det = 1) :
    (X : M) * (X : M) = (tr X : ℂ) • (X : M) - 1 := by
  have hdet := h
  rw [Matrix.det_fin_two] at hdet
  rw [← entry00 h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply] <;>
    first | (ring; done) | linear_combination -hdet

lemma normrow (X : U 2) :
    normSq ((X : M) 0 0) + normSq ((X : M) 0 1) = 1 := by
  have h := congrArg (fun T : M => T 0 0) (Matrix.mem_unitaryGroup_iff.mp X.property)
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.mul_conj] at h
  exact_mod_cast h

lemma normpm (r s : ℂ) : normSq (r + s) + normSq (r - s) =
    2 * (normSq r + normSq s) := by
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

lemma scalarEq (y c : ℝ) (z u : ℂ) (hz : z.re = c) (hn : normSq z = 1)
    (h : ((y : ℂ) - z) * u = 1) :
    (1 + y ^ 2 - 2 * c * y) * normSq u = 1 ∧ u.re = (y - c) * normSq u := by
  constructor
  · have hh := congrArg normSq h
    rw [Complex.normSq_mul, Complex.normSq_one] at hh
    have hh' : normSq ((y : ℂ) - z) = 1 + y ^ 2 - 2 * c * y := by
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hz] at hn ⊢
      linear_combination hn
    rwa [hh'] at hh
  · have hh := congrArg (fun w : ℂ => (w * conj u).re) h
    simp only [one_mul, Complex.conj_re, mul_assoc, Complex.mul_conj, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re, hz] at hh
    exact hh.symm

lemma cubic {t : ℝ} {X : U 2} (h : X ^ 2 = A t * X * B t) :
    let a := C (par t)
    let p := S (par t)
    let b := C (twist t)
    let q := S (twist t)
    tr X ^ 3 - 4 * (a*b) * tr X ^ 2 +
      (1 + 4 * ((a*b)^2 - (p*q)^2)) * tr X - 2 * (a*b) = 0 := by
  intro a p b q
  let y := tr X
  let r := (X : M) 0 0
  let s := (X : M) 0 1
  let z : ℂ := (a : ℂ) + (p : ℂ) * I
  let w₁ : ℂ := (b : ℂ) + (q : ℂ) * I
  let w₂ : ℂ := (b : ℂ) - (q : ℂ) * I
  let c₁ := a*b - p*q
  let c₂ := a*b + p*q
  have he : (y : ℂ) • (X : M) - 1 = D a p * (X : M) * E b q :=
    (cayley (detX h)).symm.trans (matrixEq h)
  have h₀ := congrArg (fun T : M => T 0 0) he
  have h₁ := congrArg (fun T : M => T 0 1) he
  simp [Matrix.mul_apply, Fin.sum_univ_two, D, E, Matrix.vecMul, dotProduct] at h₀ h₁
  have hplus : ((y : ℂ) - z*w₁) * (r+s) = 1 := by
    dsimp [z, w₁, r, s]
    linear_combination h₀ + h₁
  have hminus : ((y : ℂ) - z*w₂) * (r-s) = 1 := by
    dsimp [z, w₂, r, s]
    linear_combination h₀ - h₁
  have hc₁ : (z*w₁).re = c₁ := by
    simp [z, w₁, c₁, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  have hc₂ : (z*w₂).re = c₂ := by
    simp [z, w₂, c₂, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
  have hz : normSq z = 1 := by
    simpa [z, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, pow_two] using circle (par t)
  have hw₁ : normSq w₁ = 1 := by
    simpa [w₁, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, pow_two] using circle (twist t)
  have hw₂ : normSq w₂ = 1 := by
    simpa [w₂, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, pow_two] using circle (twist t)
  obtain ⟨hd₁, hr₁⟩ := scalarEq y c₁ _ _ hc₁ (by simp [Complex.normSq_mul, hz, hw₁]) hplus
  obtain ⟨hd₂, hr₂⟩ := scalarEq y c₂ _ _ hc₂ (by simp [Complex.normSq_mul, hz, hw₂]) hminus
  have hsum : normSq (r+s) + normSq (r-s) = 2 := by rw [normpm, normrow X, mul_one]
  have hre : (r+s).re + (r-s).re = y := by
    simp [y, tr, r, Complex.add_re, Complex.sub_re]
    ring
  let d₁ := 1 + y ^ 2 - 2 * c₁ * y
  let d₂ := 1 + y ^ 2 - 2 * c₂ * y
  change d₁ * normSq (r+s) = 1 at hd₁
  change d₂ * normSq (r-s) = 1 at hd₂
  have hds : 2 * (d₁*d₂) = d₁+d₂ := by
    linear_combination d₂*hd₁ + d₁*hd₂ - (d₁*d₂)*hsum
  have hweighted : c₁ * normSq (r+s) + c₂ * normSq (r-s) = y := by
    linear_combination y*hsum + hr₁ + hr₂ - hre
  have hdw : y * (d₁*d₂) = c₁*d₂ + c₂*d₁ := by
    linear_combination c₁*d₂*hd₁ + c₂*d₁*hd₂ - (d₁*d₂)*hweighted
  have hf : y * (d₁+d₂) - 2 * (c₁*d₂ + c₂*d₁) = 0 := by
    linear_combination 2*hdw - y*hds
  dsimp [d₁, d₂, c₁, c₂] at hf
  change y^3 - 4*(a*b)*y^2 + (1+4*((a*b)^2-(p*q)^2))*y - 2*(a*b) = 0
  linear_combination hf / 2


lemma ccont : Continuous C := by
  unfold C
  apply Continuous.div <;> first | fun_prop | intro x; positivity

lemma scont : Continuous S := by
  unfold S
  apply Continuous.div <;> first | fun_prop | intro x; positivity

lemma parcont : Continuous par := by unfold par; fun_prop

lemma twistcont : Continuous twist := by unfold twist par; fun_prop

lemma bpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < C (twist t) := by
  have hx : 0 ≤ par t ∧ par t ≤ 2 := by
    constructor <;> unfold par <;> linarith [ht.1, ht.2]
  have h₀ : 0 ≤ twist t := by
    unfold twist
    exact div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by norm_num)
  have h₁ : twist t ≤ 1 / 2 := by
    unfold twist
    nlinarith [sq_nonneg (par t - 1)]
  unfold C
  apply div_pos _ (by positivity)
  nlinarith [mul_pos (show 0 < 1 - twist t by linarith) (show 0 < 1 + twist t by linarith)]

lemma apos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hm : 1 / 2 < t) :
    0 < C (par t) := by
  have hp : 0 ≤ par t := by unfold par; linarith [ht.2]
  have hq : par t < 1 := by unfold par; linarith
  unfold C
  apply div_pos _ (by positivity)
  nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1 + par t by linarith)]

lemma azero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : C (par t) = 0) : t = 1 / 2 := by
  have hp : 0 ≤ par t := by unfold par; linarith [ht.2]
  have hq : 1 - par t ^ 2 = 0 :=
    (div_eq_zero_iff.mp h).resolve_right (by positivity)
  have hf : (1 - par t) * (1 + par t) = 0 := by nlinarith
  have hh := (mul_eq_zero.mp hf).resolve_right (by positivity)
  unfold par at hh
  linarith

lemma tr_at_zero {X : U 2} (h : X ^ 2 = A 0 * X * B 0) : tr X = -6 / 5 := by
  have hx : X = A 0 := by
    rw [Bzero, mul_one, pow_two] at h
    exact mul_right_cancel h
  rw [hx]
  norm_num [tr, A, D, C, S, par, Complex.add_re, Complex.mul_re]

lemma tr_at_one {X : U 2} (h : X ^ 2 = A 1 * X * B 1) : tr X = 2 := by
  have hx : X = 1 := by
    apply mul_right_cancel (b := X)
    simpa [Aone, Bone, pow_two] using h
  rw [hx]
  norm_num [tr]

lemma impossible (v : ℝ → U 2) (hv : ContinuousOn v (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (v t) ^ 2 = A t * v t * B t) : False := by
  let y : ℝ → ℝ := fun t => tr (v t)
  let m : ℝ → ℝ := fun t => C (par t) * C (twist t)
  let p : ℝ → ℝ := fun t => S (par t) * S (twist t)
  let f : ℝ → ℝ := fun t => y t ^ 2 + (1 + 4 * (m t ^ 2 - p t ^ 2))
  have hy : ContinuousOn y (Icc 0 1) := trcont.comp_continuousOn hv
  have hm : Continuous m := (ccont.comp parcont).mul (ccont.comp twistcont)
  have hp : Continuous p := (scont.comp parcont).mul (scont.comp twistcont)
  have hf : ContinuousOn f (Icc 0 1) :=
    (hy.pow 2).add (continuousOn_const.add
      (continuousOn_const.mul ((hm.pow 2).continuousOn.sub (hp.pow 2).continuousOn)))
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      y t * f t = 4 * m t * y t ^ 2 + 2 * m t := by
    have hh := cubic (h t ht)
    change y t ^ 3 - 4 * m t * y t ^ 2 +
      (1 + 4 * (m t ^ 2 - p t ^ 2)) * y t - 2 * m t = 0 at hh
    dsimp [f]
    linear_combination hh
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (he : y t = 0) : t = 1 / 2 := by
    have hh := hc t ht
    rw [he] at hh
    have hn : m t = 0 := by linarith
    exact azero ht ((mul_eq_zero.mp hn).resolve_right (ne_of_gt (bpos ht)))
  have h0 : y 0 = -6 / 5 := tr_at_zero (h 0 (by norm_num))
  have h1 : y 1 = 2 := tr_at_one (h 1 (by norm_num))
  obtain ⟨t, ht, hyt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hy
    (show (0 : ℝ) ∈ Icc (y 0) (y 1) by rw [h0, h1]; norm_num)
  have hmid : y (1 / 2) = 0 := by rwa [hz t ht hyt] at hyt
  have hpos (t : ℝ) (ht : t ∈ Ioc (1 / 2 : ℝ) 1) : 0 < y t := by
    by_contra! hyt'
    obtain ⟨x, hx, hyx⟩ :=
      intermediate_value_Icc ht.2 (hy.mono (Icc_subset_Icc (by linarith [ht.1]) le_rfl))
        (show (0 : ℝ) ∈ Icc (y t) (y 1) from ⟨hyt', by rw [h1]; norm_num⟩)
    have hxe := hz x ⟨by linarith [ht.1, hx.1], hx.2⟩ hyx
    linarith [ht.1, hx.1]
  have hfpos (t : ℝ) (ht : t ∈ Ioo (1 / 2 : ℝ) 1) : 0 ≤ f t := by
    have hti : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
    have hmt : 0 < m t := mul_pos (apos hti ht.1) (bpos hti)
    have he := hc t hti
    have hprod : 0 ≤ y t * f t := by rw [he]; positivity
    exact nonneg_of_mul_nonneg_right hprod (hpos t ⟨ht.1, ht.2.le⟩)
  have hmem : (1 / 2 : ℝ) ∈ closure (Ioo (1 / 2 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    norm_num
  have := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hl : ContinuousWithinAt f (Ioo (1 / 2 : ℝ) 1) (1 / 2) :=
    (hf (1 / 2) (by norm_num)).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))
  have hn : 0 ≤ f (1 / 2) :=
    ge_of_tendsto hl ((Filter.eventually_iff_exists_mem.mpr
      ⟨_, self_mem_nhdsWithin, hfpos⟩))
  norm_num [f, hmid, m, p, C, S, par, twist] at hn

end MO64133

open MO64133 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64133.main) := by
  intro h
  obtain ⟨v, hv, he⟩ := h 2 2 powers (by norm_num [Fin.sum_univ_two, powers])
    (fun i => coeff i 0) coeff (fun _ => rfl)
    (by intro i; fin_cases i <;> simp [coeff, Aone, Bone]) coeffSmooth
  exact impossible v hv (fun t ht => wordEq (he t ht))
