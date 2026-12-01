import OMAStatements.S_mo_429392
import Mathlib

open OMA.S_mo_429392
open Complex Filter Set
open scoped Topology

private abbrev LatticePoint := {p : ℤ × ℤ // p ≠ (0, 0)}

private def lattice (p : ℤ × ℤ) (x y : ℝ) : ℂ :=
  (p.1 : ℂ) + ((x : ℂ) + (y : ℂ) * I) * (p.2 : ℂ)

private lemma lattice_im (p : ℤ × ℤ) (x y : ℝ) :
    (lattice p x y).im = y * (p.2 : ℝ) := by
  simp [lattice, Complex.add_im, Complex.mul_im]

private lemma lattice_ne_zero (p : LatticePoint) (x y : ℝ) (hy : 0 < y) :
    lattice p.1 x y ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [lattice_im, Complex.zero_im, mul_eq_zero] at him
  have hn : p.1.2 = 0 := by exact_mod_cast him.resolve_left hy.ne'
  have hm : p.1.1 = 0 := by simpa [lattice, hn] using h
  exact p.2 (Prod.ext hm hn)

private lemma normSq_rpow (z : ℂ) (a : ℝ) :
    normSq z ^ a = ‖z‖ ^ (2 * a) := by
  rw [normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

-- Write the radial factor as a power of the squared norm before differentiating.
private lemma hasDerivAt_termAlong {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) (hz : f t ≠ 0) (s : ℝ) :
    HasDerivAt (fun u ↦ (f u) ^ (-2 : ℤ) * (↑(‖f u‖ ^ (-s)) : ℂ))
      (((-2 : ℂ) * (f t) ^ (-3 : ℤ) * v) * (↑(‖f t‖ ^ (-s)) : ℂ) +
        (f t) ^ (-2 : ℤ) *
          (↑((-s) * ‖f t‖ ^ (-s - 2) * ((f t).re * v.re + (f t).im * v.im)) : ℂ)) t := by
  have hre : HasDerivAt (fun u ↦ (f u).re) v.re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun u ↦ (f u).im) v.im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : HasDerivAt (fun u ↦ normSq (f u))
      (2 * ((f t).re * v.re + (f t).im * v.im)) t := by
    convert (hre.mul hre).add (him.mul him) using 1 <;> first | rfl | ring
  have hrad := (hsq.rpow_const (p := -s / 2) (Or.inl (normSq_pos.mpr hz).ne')).ofReal_comp
  simp_rw [normSq_rpow, show 2 * (-s / 2) = -s by ring,
    show 2 * (-s / 2 - 1) = -s - 2 by ring] at hrad
  have hpow : HasDerivAt (fun u ↦ f u ^ (-2 : ℤ))
      ((-2 : ℂ) * (f t) ^ (-3 : ℤ) * v) t := by
    simpa [Function.comp_def] using (hasDerivAt_zpow (-2 : ℤ) (x := f t) (Or.inl hz)).comp t hf
  convert hpow.mul hrad using 1 <;> first | rfl | (push_cast; ring)

private lemma dbar_formula (s : ℝ) (p : LatticePoint) (x y : ℝ) (hy : 0 < y) :
    dbarTerm s p.1 x y = (↑(-s / 2 * (p.1.2 : ℝ)) : ℂ) *
      (lattice p.1 x y)⁻¹ * (↑(‖lattice p.1 x y‖ ^ (-s - 2)) : ℂ) := by
  let z := lattice p.1 x y
  let n : ℂ := (p.1.2 : ℂ)
  have hz : z ≠ 0 := lattice_ne_zero p x y hy
  have hx : HasDerivAt (fun t ↦ lattice p.1 t y) n x := by
    simpa [lattice, n] using
      ((ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)).mul_const
        (p.1.2 : ℂ) |>.const_add (p.1.1 : ℂ)
  have hy' : HasDerivAt (fun t ↦ lattice p.1 x t) (I * n) y := by
    simpa [lattice, n] using
      (((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)).mul_const
        (p.1.2 : ℂ) |>.const_add (p.1.1 : ℂ)
  have dx := (hasDerivAt_termAlong hx hz s).deriv
  have dy := (hasDerivAt_termAlong hy' hz s).deriv
  change (1 / 2 : ℂ) * (deriv (fun t : ℝ ↦ lattice p.1 t y ^ (-2 : ℤ) *
    (↑(‖lattice p.1 t y‖ ^ (-s)) : ℂ)) x + I *
    deriv (fun t : ℝ ↦ lattice p.1 x t ^ (-2 : ℤ) *
    (↑(‖lattice p.1 x t‖ ^ (-s)) : ℂ)) y) = _
  rw [dx, dy]
  change (1 / 2 : ℂ) * (((-2 : ℂ) * z ^ (-3 : ℤ) * n) * (↑(‖z‖ ^ (-s)) : ℂ) +
      z ^ (-2 : ℤ) * (↑((-s) * ‖z‖ ^ (-s - 2) * (z.re * n.re + z.im * n.im)) : ℂ) +
    I * (((-2 : ℂ) * z ^ (-3 : ℤ) * (I * n)) * (↑(‖z‖ ^ (-s)) : ℂ) +
      z ^ (-2 : ℤ) *
        (↑((-s) * ‖z‖ ^ (-s - 2) * (z.re * (I * n).re + z.im * (I * n).im)) : ℂ))) =
    (↑(-s / 2 * (p.1.2 : ℝ)) : ℂ) * z⁻¹ * (↑(‖z‖ ^ (-s - 2)) : ℂ)
  -- The contributions from differentiating the holomorphic factor cancel.
  have hI : I * I = -1 := Complex.I_mul_I
  have hrec : (z.re : ℂ) + I * (z.im : ℂ) = z := by
    simpa [mul_comm] using re_add_im z
  have hpow : z ^ (-2 : ℤ) * z = z⁻¹ := by
    calc
      _ = z ^ (-2 : ℤ) * z ^ (1 : ℤ) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ hz]; norm_num
  simp only [n, Complex.intCast_re, Complex.intCast_im, Complex.I_mul_re, Complex.I_mul_im,
    mul_zero, neg_zero, add_zero, zero_add]
  push_cast
  calc
    _ = (-(s : ℂ) / 2 * (p.1.2 : ℂ)) * (z ^ (-2 : ℤ) *
        ((z.re : ℂ) + I * (z.im : ℂ))) * (↑(‖z‖ ^ (-s - 2)) : ℂ) := by
      linear_combination ((-2 : ℂ) * z ^ (-3 : ℤ) * (p.1.2 : ℂ) *
        (↑(‖z‖ ^ (-s)) : ℂ) / 2) * hI
    _ = _ := by rw [hrec, hpow]

private lemma dbar_im (s : ℝ) (p : LatticePoint) (x y : ℝ) (hy : 0 < y) :
    (dbarTerm s p.1 x y).im =
      (s * y / 2) * (p.1.2 : ℝ) ^ 2 * ‖lattice p.1 x y‖ ^ (-s - 4) := by
  have hz : 0 < ‖lattice p.1 x y‖ := norm_pos_iff.mpr (lattice_ne_zero p x y hy)
  rw [dbar_formula s p x y hy, im_mul_ofReal, im_ofReal_mul, inv_im, lattice_im,
    normSq_eq_norm_sq, show -s - 4 = (-s - 2) - 2 by ring,
    Real.rpow_sub hz (-s - 2) 2]
  norm_num [Real.rpow_natCast]
  ring

private lemma dbar_norm_bound (s : ℝ) (hs : 0 < s) (p : LatticePoint) (x y : ℝ) (hy : 0 < y) :
    ‖dbarTerm s p.1 x y‖ ≤ (s / (2 * y)) * ‖lattice p.1 x y‖ ^ (-(s + 2)) := by
  have hz : 0 < ‖lattice p.1 x y‖ := norm_pos_iff.mpr (lattice_ne_zero p x y hy)
  have hn := Complex.abs_im_le_norm (lattice p.1 x y)
  rw [lattice_im, abs_mul, abs_of_pos hy] at hn
  have hb : |(p.1.2 : ℝ)| ≤ ‖lattice p.1 x y‖ / y := by
    apply (le_div_iff₀ hy).mpr
    simpa [mul_comm] using hn
  rw [dbar_formula s p x y hy, norm_mul, norm_mul, norm_inv, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonpos (by linarith : -s / 2 ≤ 0),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), show -(s + 2) = -s - 2 by ring]
  calc
    _ ≤ (s / 2 * (‖lattice p.1 x y‖ / y)) * ‖lattice p.1 x y‖⁻¹ *
        ‖lattice p.1 x y‖ ^ (-s - 2) := by gcongr; linarith
    _ = _ := by field_simp [hy.ne', hz.ne']

private lemma summable_dbar_norm (x y : ℝ) (hy : 0 < y) (s : ℝ) (hs : 0 < s) :
    Summable fun p : LatticePoint ↦ ‖dbarTerm s p.1 x y‖ := by
  let τ : UpperHalfPlane := ⟨(x : ℂ) + (y : ℂ) * I, by simpa [Complex.add_im, Complex.mul_im]⟩
  let e : LatticePoint → Fin 2 → ℤ := fun p ↦ (finTwoArrowEquiv ℤ).symm (p.1.2, p.1.1)
  have he : Function.Injective e := by
    intro a b h
    have h' := (finTwoArrowEquiv ℤ).symm.injective h
    exact Subtype.ext (Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h'))
  have hsum := ((EisensteinSeries.summable_one_div_norm_rpow (by linarith : 2 < s + 2)).mul_left
    ((s / (2 * y)) * EisensteinSeries.r τ ^ (-(s + 2)))).comp_injective he
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
  refine (dbar_norm_bound s hs p x y hy).trans ?_
  have hb := EisensteinSeries.summand_bound τ (by positivity : 0 ≤ s + 2) (e p)
  have hlat : (e p 0 : ℂ) * (τ : ℂ) + (e p 1 : ℂ) = lattice p.1 x y := by
    simp [e, τ, lattice, finTwoArrowEquiv_symm_apply, add_comm, mul_comm]
  rw [hlat] at hb
  simpa only [Function.comp_apply, mul_assoc] using
    mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ s / (2 * y))

private lemma inv_le_tsum_rpow (s : ℝ) (hs : 0 < s) :
    s⁻¹ ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s - 1) := by
  have hexp : -s - 1 < -1 := by linarith
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-s - 1)) (Ici (1 : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) hab (by linarith)
  have hnonneg : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ t ^ (-s - 1) := by
    intro t ht
    exact Real.rpow_nonneg (zero_lt_one.trans ht).le _
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-s - 1)) := Real.summable_nat_rpow.mpr hexp
  have h := AntitoneOn.integral_le_tsum_comp_add (f := fun t : ℝ ↦ t ^ (-s - 1)) 1
    (by simpa only [Nat.cast_one] using hanti) hsum
    (by simpa only [Nat.cast_one] using hnonneg)
  have heval : (∫ t in Ioi (1 : ℝ), t ^ (-s - 1)) = s⁻¹ := by
    rw [integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow,
      show -s - 1 + 1 = -s by ring, neg_div_neg_eq, one_div]
  simpa only [Nat.cast_one, heval] using h

-- The row at height n contains the n lattice points with 0 ≤ m < n.
private def wedge (a : Σ k : ℕ, Fin (k + 1)) : LatticePoint :=
  ⟨((a.2.val : ℤ), ((a.1 + 1 : ℕ) : ℤ)), by
    intro h
    have he := congrArg Prod.snd h
    simp at he
    exact (by positivity : 0 < (a.1 : ℤ) + 1).ne' he⟩

private lemma wedge_injective : Function.Injective wedge := by
  rintro ⟨k, a⟩ ⟨l, b⟩ h
  have hkl : k = l := by
    have he := congrArg (fun p : LatticePoint ↦ p.1.2) h
    change ((k + 1 : ℕ) : ℤ) = ((l + 1 : ℕ) : ℤ) at he
    exact Nat.add_right_cancel (Int.ofNat_inj.mp he)
  subst l
  have he := congrArg (fun p : LatticePoint ↦ p.1.1) h
  change (a.val : ℤ) = (b.val : ℤ) at he
  rw [show a = b from Fin.ext (Int.ofNat_inj.mp he)]

private noncomputable def latticeConstant (x y : ℝ) : ℝ :=
  1 + ‖(x : ℂ) + (y : ℂ) * I‖

private lemma one_le_latticeConstant (x y : ℝ) : 1 ≤ latticeConstant x y := by
  unfold latticeConstant
  linarith [norm_nonneg ((x : ℂ) + (y : ℂ) * I)]

private lemma wedge_norm_bound (x y : ℝ) (a : Σ k : ℕ, Fin (k + 1)) :
    ‖lattice (wedge a).1 x y‖ ≤ latticeConstant x y * ((a.1 + 1 : ℕ) : ℝ) := by
  let τ := (x : ℂ) + (y : ℂ) * I
  have ha : (a.2.val : ℝ) ≤ ((a.1 + 1 : ℕ) : ℝ) := by exact_mod_cast a.2.isLt.le
  calc
    _ ≤ ‖((a.2.val : ℤ) : ℂ)‖ + ‖τ * (((a.1 + 1 : ℕ) : ℤ) : ℂ)‖ := norm_add_le _ _
    _ ≤ ((a.1 + 1 : ℕ) : ℝ) + ‖τ‖ * ((a.1 + 1 : ℕ) : ℝ) := by
      simpa only [norm_mul, Int.cast_natCast, Complex.norm_natCast, add_le_add_iff_right] using ha
    _ = _ := by change _ = (1 + ‖τ‖) * _; ring

private lemma wedge_im_bound (x y : ℝ) (hy : 0 < y) (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1)
    (a : Σ k : ℕ, Fin (k + 1)) :
    (s * (y / 2 * latticeConstant x y ^ (-5 : ℝ))) * ((a.1 + 1 : ℕ) : ℝ) ^ (-s - 2) ≤
      (dbarTerm s (wedge a).1 x y).im := by
  let C := latticeConstant x y
  let N : ℝ := ((a.1 + 1 : ℕ) : ℝ)
  have hC : 1 ≤ C := one_le_latticeConstant x y
  have hn : 0 < N := by dsimp [N]; positivity
  have hz : 0 < ‖lattice (wedge a).1 x y‖ := norm_pos_iff.mpr (lattice_ne_zero (wedge a) x y hy)
  have hb := Real.rpow_le_rpow_of_nonpos hz (wedge_norm_bound x y a) (by linarith : -s - 4 ≤ 0)
  have hb' : C ^ (-5 : ℝ) ≤ C ^ (-s - 4) := Real.rpow_le_rpow_of_exponent_le hC (by linarith)
  rw [dbar_im s (wedge a) x y hy]
  change s * (y / 2 * C ^ (-5 : ℝ)) * N ^ (-s - 2) ≤
    (s * y / 2) * N ^ 2 * ‖lattice (wedge a).1 x y‖ ^ (-s - 4)
  calc
    _ = (s * y / 2) * N ^ 2 * (C ^ (-5 : ℝ) * N ^ (-s - 4)) := by
      rw [show -s - 2 = 2 + (-s - 4) by ring, Real.rpow_add hn]
      norm_num [Real.rpow_natCast]
      ring
    _ ≤ (s * y / 2) * N ^ 2 * ((C * N) ^ (-s - 4)) := by
      rw [Real.mul_rpow (zero_le_one.trans hC) hn.le]
      gcongr
    _ ≤ _ := by gcongr

private lemma tsum_im_lower_bound (x y : ℝ) (hy : 0 < y) (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    y / 2 * latticeConstant x y ^ (-5 : ℝ) ≤
      (∑' p : LatticePoint, dbarTerm s p.1 x y).im := by
  let K := y / 2 * latticeConstant x y ^ (-5 : ℝ)
  let F : LatticePoint → ℝ := fun p ↦ (dbarTerm s p.1 x y).im
  let g : (Σ k : ℕ, Fin (k + 1)) → ℝ :=
    fun a ↦ (s * K) * ((a.1 + 1 : ℕ) : ℝ) ^ (-s - 2)
  have hC := one_le_latticeConstant x y
  have hK : 0 < K := mul_pos (by positivity) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hC) _)
  have hsum := (summable_dbar_norm x y hy s hs).of_norm
  have hF : Summable F := imCLM.summable hsum
  have hF₀ (p : LatticePoint) : 0 ≤ F p := by
    change 0 ≤ (dbarTerm s p.1 x y).im
    rw [dbar_im s p x y hy]
    positivity
  have hle (a : Σ k : ℕ, Fin (k + 1)) : g a ≤ F (wedge a) := wedge_im_bound x y hy s hs hs' a
  have hg : Summable g := (hF.comp_injective wedge_injective).of_nonneg_of_le
    (fun a ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) hle
  have hp : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-s - 1)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  calc
    K = (s * K) * s⁻¹ := by field_simp [hs.ne']
    _ ≤ (s * K) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-s - 1) :=
      mul_le_mul_of_nonneg_left (inv_le_tsum_rpow s hs) (by positivity)
    _ = ∑' a, g a := by
      rw [← hp.tsum_mul_left, hg.tsum_sigma]
      apply tsum_congr
      intro k
      simp only [g, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [show -s - 1 = (-s - 2) + 1 by ring, Real.rpow_add_one hn.ne']
      ring
    _ ≤ ∑' p, F p := Summable.tsum_le_tsum_of_inj wedge wedge_injective (fun p _ ↦ hF₀ p) hle hg hF
    _ = _ := (imCLM.map_tsum hsum).symm

theorem OMA.solution : type_of% @OMA.S_mo_429392.main := by
  intro x y hy
  refine ⟨fun s hs ↦ (summable_dbar_norm x y hy s hs).of_norm, ?_⟩
  intro h
  have him : Tendsto (fun s : ℝ ↦ (∑' p : LatticePoint, dbarTerm s p.1 x y).im)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_im] using
      (Complex.continuous_im.tendsto (0 : ℂ)).comp h
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), y / 2 * latticeConstant x y ^ (-5 : ℝ) ≤
      (∑' p : LatticePoint, dbarTerm s p.1 x y).im := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with s hs hs'
    exact tsum_im_lower_bound x y hy s hs hs'.le
  have hK := ge_of_tendsto him hbound
  have hC := one_le_latticeConstant x y
  exact (not_le_of_gt (mul_pos (by positivity : 0 < y / 2)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hC) (-5 : ℝ)))) hK
