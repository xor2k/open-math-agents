import OMAStatements.S_mo_233216
import Mathlib

namespace OMA.P_mo_233216
open MeasureTheory Set Filter

abbrev E3 := ℝ × ℝ × ℝ

noncomputable def Llin : E3 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  map_add' := by intro p q; ext i; fin_cases i <;> simp
  map_smul' := by intro c p; ext i; fin_cases i <;> simp
  left_inv := by intro p; simp
  right_inv := by intro v; ext i; fin_cases i <;> simp

noncomputable def L : E3 ≃L[ℝ] (Fin 3 → ℝ) := Llin.toContinuousLinearEquiv

/-- the forms y^2 + z^2 + e x^2 -/
noncomputable def q (e : ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.C e * MvPolynomial.X 0 ^ 2

lemma q_hom (e : ℝ) : (q e).IsHomogeneous 2 := by
  unfold q
  refine ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).pow 2).add
    ((MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)).pow 2) |>.add ?_
  have h := (MvPolynomial.isHomogeneous_C (Fin 3) e).mul
    ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).pow 2)
  simpa using h

noncomputable def qf (e : ℝ) : OMA.S_mo_233216.Form 3 2 := ⟨q e, q_hom e⟩

noncomputable def fe (e : ℝ) (p : E3) : ℝ := p.2.1 ^ 2 + p.2.2 ^ 2 + e * p.1 ^ 2

lemma eval_q (e : ℝ) : (fun x : E3 => MvPolynomial.eval (L x) (qf e).val) = fe e := by
  funext p
  simp [qf, q, L, Llin, fe]

lemma qf_cont : @Continuous ℝ (OMA.S_mo_233216.Form 3 2) _ (OMA.S_mo_233216.coeffTopology 3 2) qf := by
  refine continuous_induced_rng.2 (continuous_pi fun d => ?_)
  simp only [Function.comp_def, qf, q, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
  fun_prop

lemma null1 : volume {p : E3 | p.2.1 = 0} = 0 := by
  have : {p : E3 | p.2.1 = 0} = univ ×ˢ (({0} : Set ℝ) ×ˢ univ) := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma null2 : volume {p : E3 | p.2.2 = 0} = 0 := by
  have : {p : E3 | p.2.2 = 0} = univ ×ˢ (univ ×ˢ ({0} : Set ℝ)) := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma null0 : volume {p : E3 | p.1 = 0} = 0 := by
  have : {p : E3 | p.1 = 0} = ({0} : Set ℝ) ×ˢ univ := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma ball_eq (r : ℝ) : Metric.ball (0 : E3) r =
    Metric.ball (0 : ℝ) r ×ˢ (Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : ℝ) r) := by
  rw [ball_prod_same, ball_prod_same]; rfl

lemma box_int (f1 f2 f3 : ℝ → ℝ) (A B C : Set ℝ) (h1 : IntegrableOn f1 A)
    (h2 : IntegrableOn f2 B) (h3 : IntegrableOn f3 C) :
    IntegrableOn (fun p : E3 => f1 p.1 * (f2 p.2.1 * f3 p.2.2)) (A ×ˢ (B ×ˢ C)) := by
  unfold IntegrableOn
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  exact Integrable.mul_prod h1 (Integrable.mul_prod h2 h3)

lemma sq_rpow (x u : ℝ) : (x ^ 2) ^ (-(u / 2)) = |x| ^ (-u) := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; push_cast; ring

lemma abs_int (u r : ℝ) (hu : u < 1) :
    IntegrableOn (fun x : ℝ => (x ^ 2) ^ (-(u / 2))) (Metric.ball 0 r) := by
  have h0 : ∀ a : ℝ, IntervalIntegrable (fun x : ℝ => x ^ (-u)) volume 0 a :=
    fun a => intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have key : ∀ a : ℝ, 0 ≤ a → IntegrableOn (fun x : ℝ => |x| ^ (-u)) (Ioc 0 a) := by
    intro a ha
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1 (h0 a)
    refine this.congr_fun (fun x hx => ?_) measurableSet_Ioc
    simp [abs_of_pos hx.1]
  by_cases hr : 0 < r
  · have hpos := key r hr.le
    have hneg : IntegrableOn (fun x : ℝ => |x| ^ (-u)) (Ico (-r) 0) := by
      have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
        Measure.measurePreserving_neg volume
      have := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
        (f := fun x : ℝ => |x| ^ (-u)) (s := Ioc 0 r)).2 hpos
      have e : (fun x : ℝ => -x) ⁻¹' Ioc 0 r = Ico (-r) 0 := by
        ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro h <;>
          constructor <;> linarith [h.1, h.2]
      rw [e] at this
      refine this.congr_fun (fun x _ => ?_) measurableSet_Ico
      simp
    have hz : IntegrableOn (fun x : ℝ => |x| ^ (-u)) ({0} : Set ℝ) := by
      rw [integrableOn_singleton_iff]; simp
    have hall := (hneg.union hz).union hpos
    have : (fun x : ℝ => (x ^ 2) ^ (-(u / 2))) = fun x : ℝ => |x| ^ (-u) := by
      funext x; exact sq_rpow x u
    rw [this]
    refine hall.mono_set ?_
    intro x hx
    rw [Real.ball_eq_Ioo] at hx
    simp only [mem_union, mem_Ico, mem_singleton_iff, mem_Ioc]
    rcases lt_trichotomy x 0 with h | h | h
    · left; left; exact ⟨by linarith [hx.1], h⟩
    · left; right; exact h
    · right; exact ⟨h, by linarith [hx.2]⟩
  · rw [Metric.ball_eq_empty.2 (not_lt.1 hr)]; exact integrableOn_empty

lemma two_le (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    (a + b) ^ (-(2 * t)) ≤ a ^ (-t) * b ^ (-t) := by
  have hab : 0 < a + b := by linarith
  have e : (a + b) ^ (-(2 * t)) = (a + b) ^ (-t) * (a + b) ^ (-t) := by
    rw [← Real.rpow_add hab]; congr 1; ring
  rw [e]
  have h1 : (a + b) ^ (-t) ≤ a ^ (-t) :=
    Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith)
  have h2 : (a + b) ^ (-t) ≤ b ^ (-t) :=
    Real.rpow_le_rpow_of_nonpos hb (by linarith) (by linarith)
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hab.le _) (Real.rpow_nonneg ha.le _)

lemma three_le (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ t) :
    (a + b + c) ^ (-(3 * t)) ≤ c ^ (-t) * (a ^ (-t) * b ^ (-t)) := by
  have hab : 0 < a + b + c := by linarith
  have e : (a + b + c) ^ (-(3 * t)) =
      (a + b + c) ^ (-t) * ((a + b + c) ^ (-t) * (a + b + c) ^ (-t)) := by
    rw [← Real.rpow_add hab, ← Real.rpow_add hab]; congr 1; ring
  rw [e]
  have h1 : (a + b + c) ^ (-t) ≤ a ^ (-t) :=
    Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith)
  have h2 : (a + b + c) ^ (-t) ≤ b ^ (-t) :=
    Real.rpow_le_rpow_of_nonpos hb (by linarith) (by linarith)
  have h3 : (a + b + c) ^ (-t) ≤ c ^ (-t) :=
    Real.rpow_le_rpow_of_nonpos hc (by linarith) (by linarith)
  have hn := Real.rpow_nonneg hab.le (-t)
  exact mul_le_mul h3 (mul_le_mul h1 h2 hn (Real.rpow_nonneg ha.le _)) (mul_nonneg hn hn)
    (Real.rpow_nonneg hc.le _)

lemma ae1 : ∀ᵐ p : E3, p.2.1 ≠ 0 := by rw [ae_iff]; simpa using null1
lemma ae2 : ∀ᵐ p : E3, p.2.2 ≠ 0 := by rw [ae_iff]; simpa using null2
lemma ae0 : ∀ᵐ p : E3, p.1 ≠ 0 := by rw [ae_iff]; simpa using null0

lemma fe_meas (e s : ℝ) : Measurable (fun p : E3 => |fe e p| ^ (-s)) := by
  unfold fe; fun_prop

lemma zero_null (e : ℝ) (he : 0 ≤ e) (r : ℝ) :
    volume (Metric.ball (0 : E3) r ∩ fe e ⁻¹' {0}) = 0 := by
  refine measure_mono_null ?_ null1
  rintro p ⟨_, hp⟩
  simp only [mem_preimage, mem_singleton_iff, fe] at hp
  have : p.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2, mul_nonneg he (sq_nonneg p.1)]
  simpa using this

/-- for e > 0 the exponent 5/4 is admissible -/
lemma adm_pos (e : ℝ) (he : 0 < e) : OMA.S_mo_233216.admissible volume (fe e) (5 / 4) := by
  refine ⟨by norm_num, 1, one_pos, zero_null e he.le 1, ?_⟩
  have hG := box_int (fun x => e ^ (-(5 / 12 : ℝ)) * (x ^ 2) ^ (-((5 / 6 : ℝ) / 2)))
    (fun x => (x ^ 2) ^ (-((5 / 6 : ℝ) / 2))) (fun x => (x ^ 2) ^ (-((5 / 6 : ℝ) / 2)))
    _ _ _ ((abs_int (5 / 6) 1 (by norm_num)).const_mul _) (abs_int (5 / 6) 1 (by norm_num))
    (abs_int (5 / 6) 1 (by norm_num))
  rw [← ball_eq] at hG
  refine Integrable.mono' hG (fe_meas e _).aestronglyMeasurable ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [ae0, ae1, ae2] with p h0 h1 h2
  have ha : 0 < p.2.1 ^ 2 := by positivity
  have hb : 0 < p.2.2 ^ 2 := by positivity
  have hc : 0 < e * p.1 ^ 2 := by positivity
  have hf : 0 < fe e p := by unfold fe; linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_pos hf]
  have := three_le _ _ _ (5 / 12) ha hb hc (by norm_num)
  rw [Real.mul_rpow he.le (sq_nonneg _)] at this
  have e1 : (-(3 * (5 / 12)) : ℝ) = -(5 / 4) := by norm_num
  have e2 : (-((5 / 6 : ℝ) / 2)) = -(5 / 12) := by norm_num
  rw [e1] at this
  simp only [e2]
  exact this

/-- for 0 < s < 1 the exponent s is admissible for y^2 + z^2 -/
lemma adm_zero (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    OMA.S_mo_233216.admissible volume (fe 0) s := by
  refine ⟨hs, 1, one_pos, zero_null 0 le_rfl 1, ?_⟩
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Metric.ball (0 : ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_ball])
  have hG := box_int (fun _ => (1 : ℝ))
    (fun x => (x ^ 2) ^ (-(s / 2))) (fun x => (x ^ 2) ^ (-(s / 2)))
    _ _ _ hc (abs_int s 1 hs1) (abs_int s 1 hs1)
  rw [← ball_eq] at hG
  refine Integrable.mono' hG (fe_meas 0 _).aestronglyMeasurable ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [ae1, ae2] with p h1 h2
  have ha : 0 < p.2.1 ^ 2 := by positivity
  have hb : 0 < p.2.2 ^ 2 := by positivity
  have hf : fe 0 p = p.2.1 ^ 2 + p.2.2 ^ 2 := by unfold fe; ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hf, abs_of_pos (by linarith)]
  have := two_le _ _ (s / 2) ha hb (by linarith)
  have e1 : (-(2 * (s / 2)) : ℝ) = -s := by ring
  rw [e1] at this
  simpa using this

/-- for s > 1 the function (y^2+z^2)^(-s) is not integrable on any ball -/
lemma not_int (s : ℝ) (hs : 1 < s) (r : ℝ) (hr : 0 < r)
    (h : IntegrableOn (fun p : E3 => |fe 0 p| ^ (-s)) (Metric.ball 0 r)) : False := by
  have hsub : Ioo 0 r ⊆ Metric.ball (0 : ℝ) r := by
    intro x hx; rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [ball_eq] at h
  have h' := h.mono_set (prod_mono hsub (prod_mono hsub hsub))
  unfold IntegrableOn at h'
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at h'
  set μ : Measure ℝ := volume.restrict (Ioo 0 r) with hμ
  haveI : NeBot (ae μ) := ae_neBot.2 (by simp [hμ, Measure.restrict_eq_zero, hr])
  obtain ⟨z, hz⟩ := (h'.prod_right_ae).exists
  -- hz : the two-variable function is integrable on the square
  have hsl := hz.prod_right_ae
  have hH := hz.integral_prod_left
  have hbound : ∀ᵐ x ∂μ, ‖x ^ (1 - 2 * s)‖ ≤
      (2 : ℝ) ^ s * ∫ y, (fun p : E3 => |fe 0 p| ^ (-s)) (z, (x, y)) ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsl] with x hx hslx
    have hx0 : 0 < x := hx.1
    have hslx' : IntegrableOn (fun y => (fun p : E3 => |fe 0 p| ^ (-s)) (z, (x, y))) (Ioo 0 r) :=
      hslx
    have s1 : ∫ y in Ioo 0 x, (fun p : E3 => |fe 0 p| ^ (-s)) (z, (x, y)) ≤
        ∫ y in Ioo 0 r, (fun p : E3 => |fe 0 p| ^ (-s)) (z, (x, y)) := by
      refine setIntegral_mono_set hslx' ?_ ?_
      · exact Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _
      · exact (Ioo_subset_Ioo le_rfl hx.2.le).eventuallyLE
    have s2 : ∫ y in Ioo 0 x, (2 * x ^ 2) ^ (-s) ≤
        ∫ y in Ioo 0 x, (fun p : E3 => |fe 0 p| ^ (-s)) (z, (x, y)) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hslx'.mono_set (Ioo_subset_Ioo le_rfl hx.2.le)) measurableSet_Ioo ?_
      intro y hy
      have hf : fe 0 (z, (x, y)) = x ^ 2 + y ^ 2 := by unfold fe; ring
      have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
      show (2 * x ^ 2) ^ (-s) ≤ |fe 0 (z, (x, y))| ^ (-s)
      rw [hf, abs_of_pos hpos]
      refine Real.rpow_le_rpow_of_nonpos hpos ?_ (by linarith)
      nlinarith [hy.1, hy.2]
    have s3 : ∫ y in Ioo 0 x, (2 * x ^ 2) ^ (-s) = x * (2 * x ^ 2) ^ (-s) := by
      rw [setIntegral_const]; simp [Measure.real, hx0.le]
    have s4 : (2 : ℝ) ^ s * (x * (2 * x ^ 2) ^ (-s)) = x ^ (1 - 2 * s) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg x), ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx0.le]
      have e1 : (1 - 2 * s : ℝ) = 1 + ((2 : ℕ) : ℝ) * -s := by push_cast; ring
      rw [e1, Real.rpow_add hx0, Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) s).ne'
      field_simp
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), ← s4]
    have h2 : (0 : ℝ) ≤ 2 ^ s := Real.rpow_nonneg (by norm_num) s
    have : x * (2 * x ^ 2) ^ (-s) ≤ ∫ y, (fun p : E3 => |fe 0 p| ^ (-s)) (z, (x, y)) ∂μ := by
      rw [← s3]; exact s2.trans s1
    exact mul_le_mul_of_nonneg_left this h2
  have hfin : Integrable (fun x : ℝ => x ^ (1 - 2 * s)) μ := by
    refine Integrable.mono' (hH.const_mul ((2 : ℝ) ^ s)) ?_ hbound
    exact (by fun_prop : Measurable fun x : ℝ => x ^ (1 - 2 * s)).aestronglyMeasurable
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).1 hfin
  linarith

lemma lub_zero : IsLUB {s | OMA.S_mo_233216.admissible volume (fe 0) s} 1 := by
  constructor
  · rintro s ⟨_, r, hr, _, hint⟩
    by_contra hs
    exact not_int s (not_le.1 hs) r hr hint
  · intro b hb
    by_contra hb1
    have hb1 := not_le.1 hb1
    have hmem := adm_zero (max ((b + 1) / 2) (1 / 2))
      (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (max_lt (by linarith) (by norm_num))
    have := hb hmem
    have := le_max_left ((b + 1) / 2) (1 / 2)
    linarith

instance haar2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

instance haar3 : (volume : Measure E3).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

end OMA.P_mo_233216

theorem OMA.solution : type_of% @OMA.S_mo_233216.main := by
  intro h
  have hU := h 3 2 OMA.P_mo_233216.E3 OMA.P_mo_233216.L MeasureTheory.volume
  have hpre := (@continuous_def _ _ _ (OMA.S_mo_233216.coeffTopology 3 2)
    OMA.P_mo_233216.qf).1 OMA.P_mo_233216.qf_cont _ hU
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hpre 0 (by
    show IsLUB _ 1
    rw [OMA.P_mo_233216.eval_q]
    exact OMA.P_mo_233216.lub_zero)
  have hmem : d / 2 ∈ Metric.ball (0 : ℝ) d := by
    rw [Real.ball_eq_Ioo]; constructor <;> linarith
  have hl := hball hmem
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hl
  rw [OMA.P_mo_233216.eval_q] at hl
  have := hl.1 (OMA.P_mo_233216.adm_pos (d / 2) (by linarith))
  norm_num at this
