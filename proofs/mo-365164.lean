import OMAStatements.S_mo_365164

/-!
For `p > 0`, the discrete Klein–Gordon Green function
`G(z) = ∫_{[-π, π]^d} exp(i k · z) / (γ(k) + p) dk / (2π)^d`
is real by reflection symmetry `k ↦ -k`, and expanding `1 / (γ(k) + p)` as a uniformly
convergent geometric series in `(2 ∑_j cos k_j) / (2d + p)` yields Fourier integrals that
vanish whenever the expansion order `n` is strictly less than `‖z‖_∞`, giving the
exponential decay bound `‖G(z)‖ ≤ (1 / p) (2d / (2d + p))^{‖z‖_∞}`.
-/

namespace MO365164Proof

open scoped MeasureTheory

noncomputable def box (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi)

lemma measurableSet_box (d : ℕ) : MeasurableSet (box d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma isCompact_box (d : ℕ) : IsCompact (box d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma volume_box (d : ℕ) : MeasureTheory.volume (box d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  rw [box, show (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)) =
      MeasureTheory.Measure.pi fun _ => MeasureTheory.volume from rfl,
    MeasureTheory.Measure.pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith [Real.pi_pos])]
  congr 2; ring

lemma volume_real_box (d : ℕ) : MeasureTheory.volume.real (box d) = (2 * Real.pi) ^ d := by
  rw [MeasureTheory.measureReal_def, volume_box, ENNReal.toReal_ofReal (by positivity)]

lemma volume_box_lt_top (d : ℕ) : MeasureTheory.volume (box d) < ⊤ := by
  rw [volume_box]
  exact ENNReal.ofReal_lt_top

lemma gam_nonneg {d : ℕ} (k : Fin d → ℝ) : 0 ≤ OMA.S_mo_365164.gam k := by
  unfold OMA.S_mo_365164.gam
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ?_)
  linarith [Real.cos_le_one (k j)]

lemma continuous_gam (d : ℕ) : Continuous (OMA.S_mo_365164.gam (d := d)) := by
  unfold OMA.S_mo_365164.gam
  fun_prop

lemma gam_neg {d : ℕ} (k : Fin d → ℝ) : OMA.S_mo_365164.gam (-k) = OMA.S_mo_365164.gam k := by
  simp [OMA.S_mo_365164.gam, Real.cos_neg]

lemma neg_mem_box_iff {d : ℕ} {k : Fin d → ℝ} : -k ∈ box d ↔ k ∈ box d := by
  simp only [box, Set.mem_pi, Set.mem_univ, forall_true_left, Pi.neg_apply, Set.mem_Icc,
    neg_le_neg_iff]
  constructor <;> intro h j <;> exact ⟨by linarith [(h j).2], by linarith [(h j).1]⟩

noncomputable def integrand (d : ℕ) (p : ℝ) (z : Fin d → ℤ) (k : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) /
      ((OMA.S_mo_365164.gam k + p : ℝ) : ℂ) / (((2 * Real.pi) ^ d : ℝ) : ℂ)

lemma integrableOn_integrand {d : ℕ} {p : ℝ} (hp : 0 < p) (z : Fin d → ℤ) :
    MeasureTheory.IntegrableOn (integrand d p z) (box d) := by
  have hcont : Continuous (integrand d p z) := by
    unfold integrand
    refine Continuous.div ?_ continuous_const (fun _ => Complex.ofReal_ne_zero.mpr (by positivity))
    refine Continuous.div ?_ ?_ fun k => ?_
    · fun_prop
    · exact Complex.continuous_ofReal.comp ((continuous_gam d).add continuous_const)
    · exact Complex.ofReal_ne_zero.mpr (by linarith [gam_nonneg k])
  exact hcont.continuousOn.integrableOn_compact (isCompact_box d)

lemma G_im_zero {d : ℕ} {p : ℝ} (hp : 0 < p) (z : Fin d → ℤ) :
    (OMA.S_mo_365164.G d p z).im = 0 := by
  change (∫ k in box d, integrand d p z k).im = 0
  have him : (∫ k in box d, integrand d p z k).im = ∫ k in box d, (integrand d p z k).im :=
    (Complex.imCLM.integral_comp_comm (integrableOn_integrand hp z)).symm
  rw [him]
  let g : (Fin d → ℝ) → ℝ := fun k => (integrand d p z k).im
  have hexp : ∀ (c : ℝ) (θ : ℝ),
      (Complex.exp (Complex.I * (θ : ℂ)) / (c : ℂ) / (((2 * Real.pi) ^ d : ℝ) : ℂ)).im =
        Real.sin θ / c / (2 * Real.pi) ^ d := by
    intro c θ
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I, div_eq_mul_inv, div_eq_mul_inv,
      ← Complex.ofReal_inv, ← Complex.ofReal_inv, mul_assoc, ← Complex.ofReal_mul]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hodd : ∀ k : Fin d → ℝ, g (-k) = -g k := by
    intro k
    dsimp [g, integrand]
    have hθ : ∑ j, ((-k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ) =
        ((-(∑ j, k j * (z j : ℝ)) : ℝ) : ℂ) := by
      push_cast
      simp [Finset.sum_neg_distrib]
    have hθ' : ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ) =
        ((∑ j, k j * (z j : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hθ, hθ', gam_neg, hexp, hexp, Real.sin_neg]
    ring
  have hself : ∫ k in box d, g k = ∫ k in box d, g (-k) := by
    rw [← MeasureTheory.integral_indicator (measurableSet_box d),
      ← MeasureTheory.integral_indicator (measurableSet_box d)]
    rw [← MeasureTheory.integral_neg_eq_self (fun k => (box d).indicator g k)]
    congr 1; ext k
    by_cases hk : k ∈ box d
    · simp [Set.indicator_of_mem hk, Set.indicator_of_mem (neg_mem_box_iff.mpr hk)]
    · simp [Set.indicator_of_notMem hk, Set.indicator_of_notMem (mt neg_mem_box_iff.mp hk)]
  have hneg : ∫ k in box d, g (-k) = -(∫ k in box d, g k) := by
    simp_rw [hodd]
    exact MeasureTheory.integral_neg _
  linarith

lemma norm_fin_int_eq_sup {d : ℕ} (hd : 0 < d) (z : Fin d → ℤ) :
    ‖z‖ = ((Finset.univ.sup (fun j : Fin d => (z j).natAbs) : ℕ) : ℝ) := by
  let M : ℕ := Finset.univ.sup (fun j : Fin d => (z j).natAbs)
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)]
    intro j
    rw [Int.norm_eq_abs]
    have hle : (z j).natAbs ≤ M :=
      Finset.le_sup (f := fun j : Fin d => (z j).natAbs) (Finset.mem_univ j)
    have habs : |(z j : ℝ)| = ((z j).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      rfl
    rw [habs]
    exact Nat.cast_le.mpr hle
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin d => (z j).natAbs)
    have hle : ((z j₀).natAbs : ℝ) ≤ ‖z‖ := by
      have habs : ((z j₀).natAbs : ℝ) = ‖z j₀‖ := by
        rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
        rfl
      rw [habs]
      exact norm_le_pi_norm z j₀
    simpa [M, ← hj₀] using hle

lemma integral_exp_I_mul_int (m : ℤ) (hm : m ≠ 0) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * (x : ℂ) * (m : ℂ)) = 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  let c : ℂ := Complex.I * (m : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
  let F : ℝ → ℂ := fun x => Complex.exp ((x : ℂ) * c) / c
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt F (Complex.exp (Complex.I * (x : ℂ) * (m : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * c) c x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const c)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * c))
        (Complex.exp ((x : ℂ) * c) * c) x := h1.cexp
    have h3 : HasDerivAt F (Complex.exp ((x : ℂ) * c) * c / c) x := h2.div_const c
    convert h3 using 1
    · rw [mul_div_cancel_right₀ _ hc]
      congr 1; dsimp [c]; ring
  have hint_c : IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) * (m : ℂ)))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) * (m : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c]
  have hexp_eq : Complex.exp ((Real.pi : ℂ) * c) = Complex.exp (((-Real.pi : ℝ) : ℂ) * c) := by
    have hdiff : (Real.pi : ℂ) * c = (((-Real.pi : ℝ) : ℂ) * c) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [c]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  dsimp [F]
  rw [hexp_eq, sub_self]

lemma setIntegral_box_prod {d : ℕ} (f : Fin d → ℝ → ℂ) :
    ∫ k in box d, (∏ j : Fin d, f j (k j)) =
      ∏ j : Fin d, ∫ x in Set.Icc (-Real.pi) Real.pi, f j x := by
  rw [← MeasureTheory.integral_indicator (measurableSet_box d)]
  have hind : (fun k : Fin d → ℝ => (box d).indicator (fun k => ∏ j : Fin d, f j (k j)) k) =
      fun k => ∏ j : Fin d, (Set.Icc (-Real.pi) Real.pi).indicator (f j) (k j) := by
    ext k
    by_cases hk : k ∈ box d
    · have hk' : ∀ j, k j ∈ Set.Icc (-Real.pi) Real.pi := fun j => hk j (Set.mem_univ j)
      rw [Set.indicator_of_mem hk]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hk' j)]
    · rw [Set.indicator_of_notMem hk]
      simp only [box, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hk
      obtain ⟨j₀, hj₀⟩ := hk
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ (f j₀))).symm
  rw [hind, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_indicator measurableSet_Icc]

lemma two_cos_eq_exp_add (x : ℝ) :
    ((2 * Real.cos x : ℝ) : ℂ) =
      Complex.exp (Complex.I * (x : ℂ) * 1) + Complex.exp (Complex.I * (x : ℂ) * (-1)) := by
  have h1 := Complex.exp_ofReal_mul_I x
  have h2 := Complex.exp_ofReal_mul_I (-x)
  rw [mul_one, mul_comm Complex.I (x : ℂ), h1, mul_neg, mul_one,
    show -((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    h2, Real.cos_neg, Real.sin_neg]
  push_cast; ring

noncomputable def walkDisp {d n : ℕ} (w : Fin n → Fin d × Bool) (j : Fin d) : ℤ :=
  ∑ t : Fin n, if (w t).1 = j then (if (w t).2 then 1 else -1) else 0

lemma natAbs_walkDisp_le {d n : ℕ} (w : Fin n → Fin d × Bool) (j : Fin d) :
    (walkDisp w j).natAbs ≤ n := by
  unfold walkDisp
  have h1 : |∑ t : Fin n, (if (w t).1 = j then (if (w t).2 then (1 : ℤ) else -1) else 0)| ≤
      ∑ _t : Fin n, (1 : ℤ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t _ => ?_)
    split_ifs <;> norm_num
  have h2 : ∑ _t : Fin n, (1 : ℤ) = (n : ℤ) := by simp
  rw [h2, Int.abs_eq_natAbs] at h1
  exact Int.ofNat_le.mp h1

lemma term_integral_eq_zero {d : ℕ} (z : Fin d → ℤ) (n : ℕ)
    (hn : ∃ j₀ : Fin d, n < (z j₀).natAbs) :
    ∫ k in box d,
        Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) *
          ((2 * ∑ j : Fin d, Real.cos (k j) : ℝ) : ℂ) ^ n = 0 := by
  obtain ⟨j₀, hj₀⟩ := hn
  have hcos : ∀ k : Fin d → ℝ,
      ((2 * ∑ j : Fin d, Real.cos (k j) : ℝ) : ℂ) =
        ∑ s : Fin d × Bool,
          Complex.exp (Complex.I * (k s.1 : ℂ) * (if s.2 then (1 : ℂ) else -1)) := by
    intro k
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ← two_cos_eq_exp_add]
    push_cast
    rw [Finset.mul_sum]
  have hexpand : ∀ k : Fin d → ℝ,
      Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) *
          ((2 * ∑ j : Fin d, Real.cos (k j) : ℝ) : ℂ) ^ n =
        ∑ w : Fin n → Fin d × Bool,
          ∏ j : Fin d, Complex.exp (Complex.I * (k j : ℂ) * ((z j + walkDisp w j : ℤ) : ℂ)) := by
    intro k
    rw [hcos k, Finset.sum_pow', Fintype.piFinset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hprod_exp : ∏ t : Fin n,
          Complex.exp (Complex.I * (k (w t).1 : ℂ) * (if (w t).2 then (1 : ℂ) else -1)) =
        Complex.exp (∑ t : Fin n,
          Complex.I * (k (w t).1 : ℂ) * (if (w t).2 then (1 : ℂ) else -1)) :=
      (Complex.exp_sum Finset.univ _).symm
    rw [hprod_exp, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    have hsplit : ∑ t : Fin n, Complex.I * (k (w t).1 : ℂ) * (if (w t).2 then (1 : ℂ) else -1) =
        ∑ j : Fin d, Complex.I * (k j : ℂ) * ((walkDisp w j : ℤ) : ℂ) := by
      have hite : ∀ t : Fin n,
          Complex.I * (k (w t).1 : ℂ) * (if (w t).2 then (1 : ℂ) else -1) =
            ∑ j : Fin d, if (w t).1 = j then
              Complex.I * (k j : ℂ) * (if (w t).2 then (1 : ℂ) else -1) else 0 := by
        intro t
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [walkDisp]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  simp_rw [hexpand]
  have hint_w : ∀ w : Fin n → Fin d × Bool,
      MeasureTheory.IntegrableOn
        (fun k : Fin d → ℝ => ∏ j : Fin d,
          Complex.exp (Complex.I * (k j : ℂ) * ((z j + walkDisp w j : ℤ) : ℂ)))
        (box d) := by
    intro w
    have hcont : Continuous (fun k : Fin d → ℝ => ∏ j : Fin d,
        Complex.exp (Complex.I * (k j : ℂ) * ((z j + walkDisp w j : ℤ) : ℂ))) := by
      fun_prop
    exact hcont.continuousOn.integrableOn_compact (isCompact_box d)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun w _ => hint_w w)]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [setIntegral_box_prod (fun j x => Complex.exp (Complex.I * (x : ℂ) * ((z j + walkDisp w j : ℤ) : ℂ)))]
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  refine integral_exp_I_mul_int (z j₀ + walkDisp w j₀) ?_
  intro hzero
  have heq : z j₀ = -walkDisp w j₀ := eq_neg_of_add_eq_zero_left hzero
  have hnat : (z j₀).natAbs = (walkDisp w j₀).natAbs := by
    rw [heq, Int.natAbs_neg]
  have hle : (walkDisp w j₀).natAbs ≤ n := natAbs_walkDisp_le w j₀
  omega

end MO365164Proof

theorem OMA.solution : type_of% @OMA.S_mo_365164.main := by
  intro d p hp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1 / p, 1, one_div_pos.mpr hp, one_pos, fun x y => ?_⟩
    have hxy : x - y = 0 := Subsingleton.elim _ _
    have hnorm : ‖x - y‖ = 0 := by rw [hxy, norm_zero]
    have hG : OMA.S_mo_365164.G 0 p (x - y) = ((1 / p : ℝ) : ℂ) := by
      unfold OMA.S_mo_365164.G OMA.S_mo_365164.gam
      have hbox : (Set.pi Set.univ (fun _ : Fin 0 => Set.Icc (-Real.pi) Real.pi) :
          Set (Fin 0 → ℝ)) = Set.univ := by
        ext k; simp
      rw [hbox, MeasureTheory.setIntegral_univ]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add, pow_zero,
        Complex.exp_zero, MeasureTheory.integral_const]
      have hvol : MeasureTheory.volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        rw [MeasureTheory.measureReal_def,
          show (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ => Set.univ by ext; simp,
          show (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ)) =
            MeasureTheory.Measure.pi fun _ => MeasureTheory.volume from rfl,
          MeasureTheory.Measure.pi_pi]
        simp
      rw [hvol, one_smul, one_div]
      push_cast; simp
    rw [hG, hnorm]
    simp [Real.exp_zero, abs_of_pos hp]
  · let A : ℝ := 2 * (d : ℝ) + p
    have hA : 0 < A := by positivity
    let r : ℝ := (2 * (d : ℝ)) / A
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hr_pos : 0 < r := div_pos (by positivity) hA
    have hr_lt : r < 1 := (div_lt_one hA).mpr (by dsimp [A]; linarith)
    let K : ℝ := 1 / p
    let α : ℝ := -Real.log r
    have hK : 0 < K := one_div_pos.mpr hp
    have hα : 0 < α := neg_pos.mpr (Real.log_neg hr_pos hr_lt)
    refine ⟨K, α, hK, hα, fun x y => ?_⟩
    let z : Fin d → ℤ := x - y
    let M : ℕ := Finset.univ.sup (fun j : Fin d => (z j).natAbs)
    have hneg_bound : ‖OMA.S_mo_365164.G d p z‖ ≤ K * Real.exp (-α * ‖z‖) := by
      have hnorm : ‖z‖ = (M : ℝ) := MO365164Proof.norm_fin_int_eq_sup hd z
      have hexp : Real.exp (-α * ‖z‖) = r ^ M := by
        rw [hnorm]
        dsimp [α]
        rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr_pos]
      rw [hexp]
      let c : (Fin d → ℝ) → ℝ := fun k => 2 * ∑ j : Fin d, Real.cos (k j)
      have hc_bound : ∀ k : Fin d → ℝ, |c k| ≤ 2 * (d : ℝ) := by
        intro k
        dsimp [c]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc |∑ j : Fin d, Real.cos (k j)|
            ≤ ∑ j : Fin d, |Real.cos (k j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
          _ = (d : ℝ) := by simp
      have hgam_eq : ∀ k : Fin d → ℝ, OMA.S_mo_365164.gam k + p = A - c k := by
        intro k
        unfold OMA.S_mo_365164.gam
        dsimp [A, c]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        ring
      let term : ℕ → (Fin d → ℝ) → ℂ := fun n k =>
        Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) * (c k : ℂ) ^ n /
          ((A ^ (n + 1) * (2 * Real.pi) ^ d : ℝ) : ℂ)
      have hpoint : ∀ k : Fin d → ℝ,
          MO365164Proof.integrand d p z k = ∑' n : ℕ, term n k := by
        intro k
        let q : ℂ := (c k : ℂ) / (A : ℂ)
        have hq_norm : ‖q‖ ≤ r := by
          rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hA]
          exact div_le_div_of_nonneg_right (hc_bound k) hA.le
        have hq_lt : ‖q‖ < 1 := lt_of_le_of_lt hq_norm hr_lt
        have hgeom := hasSum_geometric_of_norm_lt_one hq_lt
        have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
        have hinv : ((OMA.S_mo_365164.gam k + p : ℝ) : ℂ)⁻¹ =
            (A : ℂ)⁻¹ * (1 - q)⁻¹ := by
          rw [hgam_eq k]
          dsimp [q]
          have h1 : ((A - c k : ℝ) : ℂ) = (A : ℂ) * (1 - (c k : ℂ) / (A : ℂ)) := by
            push_cast; field_simp
          rw [h1, mul_inv]
        have hhas : HasSum (fun n : ℕ => term n k) (MO365164Proof.integrand d p z k) := by
          have h1 := hgeom.mul_left
            (Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) * (A : ℂ)⁻¹ /
              (((2 * Real.pi) ^ d : ℝ) : ℂ))
          have hsum_eq :
              Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) * (A : ℂ)⁻¹ /
                (((2 * Real.pi) ^ d : ℝ) : ℂ) * (1 - q)⁻¹ =
              MO365164Proof.integrand d p z k := by
            dsimp [MO365164Proof.integrand]
            rw [div_eq_mul_inv (Complex.exp _), hinv]
            ring
          rw [hsum_eq] at h1
          refine h1.congr_fun fun n => ?_
          dsimp [term, q]
          push_cast
          rw [div_pow]
          ring
        exact hhas.tsum_eq.symm
      have hterm_norm : ∀ n : ℕ, ∀ k : Fin d → ℝ,
          ‖term n k‖ ≤ (1 / A) * r ^ n / (2 * Real.pi) ^ d := by
        intro n k
        dsimp [term]
        have hexp_norm : ‖Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ))‖ = 1 := by
          have heq : Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ) =
              ((∑ j, k j * (z j : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
        rw [norm_div, norm_mul, hexp_norm, one_mul, norm_pow, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < A ^ (n + 1) * (2 * Real.pi) ^ d)]
        calc |c k| ^ n / (A ^ (n + 1) * (2 * Real.pi) ^ d)
            ≤ (2 * (d : ℝ)) ^ n / (A ^ (n + 1) * (2 * Real.pi) ^ d) := by
              gcongr
              exact hc_bound k
          _ = (1 / A) * r ^ n / (2 * Real.pi) ^ d := by
              dsimp [r]
              rw [div_pow, pow_succ]
              ring
      let μ := MeasureTheory.volume.restrict (MO365164Proof.box d)
      have hmeas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (term n) μ := by
        intro n
        apply Continuous.aestronglyMeasurable
        dsimp [term, c]
        fun_prop
      have hbound : ∑' n : ℕ, ∫⁻ k, ‖term n k‖ₑ ∂μ ≠ ⊤ := by
        have hterm_le : ∀ n : ℕ, ∫⁻ k, ‖term n k‖ₑ ∂μ ≤ ENNReal.ofReal ((1 / A) * r ^ n) := by
          intro n
          have hC : 0 ≤ (1 / A) * r ^ n / (2 * Real.pi) ^ d := by positivity
          calc ∫⁻ k, ‖term n k‖ₑ ∂μ
              ≤ ∫⁻ _, ENNReal.ofReal ((1 / A) * r ^ n / (2 * Real.pi) ^ d) ∂μ := by
                refine MeasureTheory.lintegral_mono fun k => ?_
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hterm_norm n k)
            _ = ENNReal.ofReal ((1 / A) * r ^ n / (2 * Real.pi) ^ d) * μ Set.univ :=
                MeasureTheory.lintegral_const _
            _ = ENNReal.ofReal ((1 / A) * r ^ n) := by
                have hμ : μ Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
                  simp [μ, MO365164Proof.volume_box]
                rw [hμ, ← ENNReal.ofReal_mul hC]
                congr 1
                have hpi : (2 * Real.pi) ^ d ≠ 0 := by positivity
                field_simp
        refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm_le) ?_)
        have hsum_r : Summable (fun n : ℕ => (1 / A) * r ^ n) :=
          (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (1 / A)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_r]
        exact ENNReal.ofReal_lt_top
      have hG_tsum : OMA.S_mo_365164.G d p z = ∑' n : ℕ, ∫ k in MO365164Proof.box d, term n k := by
        change ∫ k in MO365164Proof.box d, MO365164Proof.integrand d p z k =
          ∑' n : ℕ, ∫ k in MO365164Proof.box d, term n k
        simp_rw [hpoint]
        exact MeasureTheory.integral_tsum hmeas hbound
      have hterm_int_norm : ∀ n : ℕ,
          ‖∫ k in MO365164Proof.box d, term n k‖ ≤ (1 / A) * r ^ n := by
        intro n
        have : MeasureTheory.IsFiniteMeasure μ :=
          ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact MO365164Proof.volume_box_lt_top d⟩
        have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
          (μ := μ) (C := (1 / A) * r ^ n / (2 * Real.pi) ^ d)
          (MeasureTheory.ae_of_all μ fun k => hterm_norm n k)
        calc ‖∫ k in MO365164Proof.box d, term n k‖
            ≤ ((1 / A) * r ^ n / (2 * Real.pi) ^ d) * (MeasureTheory.volume.real (MO365164Proof.box d)) := by
              simpa [μ, MeasureTheory.Measure.real, MeasureTheory.Measure.restrict_apply_univ] using h1
          _ = (1 / A) * r ^ n := by
              rw [MO365164Proof.volume_real_box]
              have hpi : (2 * Real.pi) ^ d ≠ 0 := by positivity
              field_simp
      have hterm_zero : ∀ n : ℕ, n < M → ∫ k in MO365164Proof.box d, term n k = 0 := by
        intro n hnM
        have hex : ∃ j₀ : Fin d, n < (z j₀).natAbs := by
          by_contra hno
          push Not at hno
          have hle : M ≤ n := Finset.sup_le fun j _ => hno j
          omega
        have hdiv : (fun k : Fin d → ℝ => term n k) = fun k =>
            (Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) * (c k : ℂ) ^ n) /
              ((A ^ (n + 1) * (2 * Real.pi) ^ d : ℝ) : ℂ) := rfl
        rw [hdiv, MeasureTheory.integral_div]
        rw [MO365164Proof.term_integral_eq_zero z n hex, zero_div]
      have hsum_norm : Summable (fun n : ℕ => ‖∫ k in MO365164Proof.box d, term n k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_int_norm
          ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (1 / A))
      have htail_le : ∀ n : ℕ, ‖∫ k in MO365164Proof.box d, term n k‖ ≤
          if n < M then 0 else (1 / A) * r ^ n := by
        intro n
        split_ifs with hnM
        · simp [hterm_zero n hnM]
        · exact hterm_int_norm n
      have htail_sum : Summable (fun n : ℕ => if n < M then (0 : ℝ) else (1 / A) * r ^ n) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs <;> [positivity; exact le_rfl])
          ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (1 / A))
      have hshift : (∑' n : ℕ, if n < M then (0 : ℝ) else (1 / A) * r ^ n) =
          (1 / A) * r ^ M * (1 - r)⁻¹ := by
        rw [← htail_sum.sum_add_tsum_nat_add M]
        have hpref : ∑ i ∈ Finset.range M, (if i < M then (0 : ℝ) else (1 / A) * r ^ i) = 0 :=
          Finset.sum_eq_zero fun i hi => if_pos (Finset.mem_range.mp hi)
        rw [hpref, zero_add]
        have hsuf : (fun m : ℕ => if m + M < M then (0 : ℝ) else (1 / A) * r ^ (m + M)) =
            fun m : ℕ => ((1 / A) * r ^ M) * r ^ m := by
          ext m
          rw [if_neg (by omega), pow_add]
          ring
        rw [hsuf, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
      have hcoeff : (1 / A) * r ^ M * (1 - r)⁻¹ = K * r ^ M := by
        dsimp [K, r, A]
        have hsub : 1 - 2 * (d : ℝ) / (2 * (d : ℝ) + p) = p / (2 * (d : ℝ) + p) := by
          field_simp; ring
        rw [hsub, inv_div]
        field_simp
      calc ‖OMA.S_mo_365164.G d p z‖
          = ‖∑' n : ℕ, ∫ k in MO365164Proof.box d, term n k‖ := by rw [hG_tsum]
        _ ≤ ∑' n : ℕ, ‖∫ k in MO365164Proof.box d, term n k‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' n : ℕ, (if n < M then (0 : ℝ) else (1 / A) * r ^ n) :=
            hsum_norm.tsum_le_tsum htail_le htail_sum
        _ = K * r ^ M := by rw [hshift, hcoeff]
    refine ⟨MO365164Proof.G_im_zero hp z, hneg_bound, ?_⟩
    have hle : -α * ‖z‖ ≤ α * ‖z‖ := by
      nlinarith [norm_nonneg z]
    exact le_trans hneg_bound (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hK.le)
