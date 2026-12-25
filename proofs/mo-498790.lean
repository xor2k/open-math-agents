import OMAStatements.S_mo_498790
import Mathlib

namespace OMA.P498790
open OMA.S_mo_498790 Topology

section general
variable {X : Type} [TopologicalSpace X] {f : X → ℂ}

lemma half_ne (x : Half f) : f x.1 ≠ 0 := by
  intro h; have := x.2; simp [h] at this

lemma half_slit (x : Half f) : f x.1 ∈ Complex.slitPlane := Or.inl x.2

lemma cont_log (hf : Continuous f) : Continuous fun x : Half f => Complex.log (f x.1) :=
  Continuous.clog (hf.comp continuous_subtype_val) half_slit

lemma cont_arg (hf : Continuous f) : Continuous fun x : Half f => Complex.arg (f x.1) := by
  have := Complex.continuous_im.comp (cont_log hf)
  exact this.congr fun x => Complex.log_im _

lemma exp_shift (z : ℂ) (k : ℤ) : Complex.exp (z + k * (2 * Real.pi * Complex.I)) = Complex.exp z :=
  Complex.exp_eq_exp_iff_exists_int.2 ⟨k, rfl⟩

/-- The sheet number of a point of the cover over the half U. -/
lemma sheet (q : {q : Cover f // 0 < (f q.1.1).re}) :
    ∃ k : ℤ, q.1.1.2 = Complex.log (f q.1.1.1) + k * (2 * Real.pi * Complex.I) := by
  refine Complex.exp_eq_exp_iff_exists_int.1 ?_
  rw [Complex.exp_log (half_ne (⟨q.1.1.1, q.2⟩ : Half f))]
  exact q.1.2.symm

lemma im_shift (z : ℂ) (k : ℤ) :
    ((z + k * (2 * Real.pi * Complex.I)) - z).im / (2 * Real.pi) = k := by
  have : (z + k * (2 * Real.pi * Complex.I)) - z = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.im_ofReal_mul, Complex.I_im]
  field_simp

noncomputable def sheets (hf : Continuous f) : (Half f × ℤ) ≃ₜ {q : Cover f // 0 < (f q.1.1).re} where
  toFun p := ⟨⟨(p.1.1, Complex.log (f p.1.1) + p.2 * (2 * Real.pi * Complex.I)), by
    simp only; rw [exp_shift, Complex.exp_log (half_ne p.1)]⟩, p.1.2⟩
  invFun q := (⟨q.1.1.1, q.2⟩, (sheet q).choose)
  left_inv p := by
    refine Prod.ext rfl ?_
    have h := (sheet (⟨⟨(p.1.1, Complex.log (f p.1.1) + p.2 * (2 * Real.pi * Complex.I)), by
      simp only; rw [exp_shift, Complex.exp_log (half_ne p.1)]⟩, p.1.2⟩ :
        {q : Cover f // 0 < (f q.1.1).re})).choose_spec
    have h2 := congrArg (fun z => (z - Complex.log (f p.1.1)).im / (2 * Real.pi)) h
    simp only [im_shift] at h2
    exact_mod_cast h2.symm
  right_inv q := by
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext rfl (sheet q).choose_spec.symm
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (continuous_subtype_val.comp continuous_fst).prodMk ?_
    refine ((cont_log hf).comp continuous_fst).add ?_
    exact ((continuous_of_discreteTopology (f := fun k : ℤ => (k : ℂ))).comp continuous_snd).mul
      continuous_const
  continuous_invFun := by
    have h1 : Continuous fun q : {q : Cover f // 0 < (f q.1.1).re} => (⟨q.1.1.1, q.2⟩ : Half f) :=
      Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _
    refine h1.prodMk ?_
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have h2 : (fun q : {q : Cover f // 0 < (f q.1.1).re} => (((sheet q).choose : ℤ) : ℝ))
        = fun q => (q.1.1.2 - Complex.log (f q.1.1.1)).im / (2 * Real.pi) := by
      funext q
      conv_rhs => rw [(sheet q).choose_spec]
      rw [im_shift]
    show Continuous fun q : {q : Cover f // 0 < (f q.1.1).re} => (((sheet q).choose : ℤ) : ℝ)
    rw [h2]
    refine (Complex.continuous_im.comp (Continuous.sub ?_ ((cont_log hf).comp h1))).div_const _
    exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)

lemma sheets_apply (hf : Continuous f) (x : Half f) (k : ℤ) :
    (sheets hf (x, k)).1.1 = (x.1, Complex.log (f x.1) + k * (2 * Real.pi * Complex.I)) := rfl

theorem part1 (hf : Continuous f) :
    (∃ s : Half f → Cover f, (∀ x, (s x).1 = (x.1, Complex.log (f x.1))) ∧ IsOpenEmbedding s) ∧
      ∃ h : (Half f × ℤ) ≃ₜ {q : Cover f // 0 < (f q.1.1).re},
        ∀ x k, (h (x, k)).1.1 = (x.1, Complex.log (f x.1) + k * (2 * Real.pi * Complex.I)) := by
  refine ⟨⟨fun x => (sheets hf (x, 0)).1, fun x => ?_, ?_⟩, sheets hf, sheets_apply hf⟩
  · rw [sheets_apply]; simp
  · have h1 : IsOpenEmbedding fun x : Half f => (x, (0 : ℤ)) := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_id.prodMk continuous_const)
        (fun x y h => (Prod.ext_iff.1 h).1) fun U hU => ?_
      have : (fun x : Half f => (x, (0 : ℤ))) '' U = U ×ˢ {0} := by
        ext ⟨x, k⟩
        simp only [Set.mem_image, Prod.mk.injEq, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨y, hy, rfl, rfl⟩; exact ⟨hy, rfl⟩
        · rintro ⟨h, rfl⟩; exact ⟨x, h, rfl, rfl⟩
      rw [this]
      exact hU.prod (isOpen_discrete _)
    have h2 : IsOpen {q : Cover f | 0 < (f q.1.1).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp
        (hf.comp (continuous_fst.comp continuous_subtype_val)))
    exact h2.isOpenEmbedding_subtypeVal.comp ((sheets hf).isOpenEmbedding.comp h1)

lemma exp_re_pos {z : ℂ} (h : z.im = 0) : 0 < (Complex.exp z).re := by
  rw [Complex.exp_re, h, Real.cos_zero, mul_one]; exact Real.exp_pos _

/-- Sliding a point of the cover along θ. -/
lemma slide {θ : ℝ × X → X} (hθ : ∀ t x, f (θ (t, x)) = Complex.exp (t * Complex.I) * f x)
    (q : Cover f) (t : ℝ) : f (θ (t, q.1.1)) = Complex.exp (q.1.2 + t * Complex.I) := by
  rw [hθ, q.2, ← Complex.exp_add, add_comm]

lemma slide_half {θ : ℝ × X → X} (hθ : ∀ t x, f (θ (t, x)) = Complex.exp (t * Complex.I) * f x)
    (x : Half f) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 < (f (θ (-(1 - u) * Complex.arg (f x.1), x.1))).re := by
  have e : f x.1 = Complex.exp (Complex.log (f x.1)) := (Complex.exp_log (half_ne x)).symm
  have h2 := slide hθ (⟨(x.1, Complex.log (f x.1)), e⟩ : Cover f) (-(1 - u) * Complex.arg (f x.1))
  simp only at h2
  rw [h2, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (Complex.log (f x.1) + ((-(1 - u) * Complex.arg (f x.1) : ℝ) : ℂ) * Complex.I).im
      = u * Complex.arg (f x.1) := by
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, Complex.log_im]; ring
  rw [him]
  have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl x.2))
  have hpi := Real.pi_pos
  constructor
  · nlinarith [ha.1, ha.2]
  · nlinarith [ha.1, ha.2]

theorem part2 (θ : ℝ × X → X) (hf : Continuous f) (hc : Continuous θ) (h0 : ∀ x, θ (0, x) = x)
    (hθ : ∀ t x, f (θ (t, x)) = Complex.exp (t * Complex.I) * f x) :
    ∃ e : ContinuousMap.HomotopyEquiv (Half f) (Cover f),
      ∀ x, (e x).1 = (x.1, Complex.log (f x.1)) := by
  let σ : C(Half f, Cover f) := ⟨fun x => ⟨(x.1, Complex.log (f x.1)), (Complex.exp_log (half_ne x)).symm⟩,
    Continuous.subtype_mk (continuous_subtype_val.prodMk (cont_log hf)) _⟩
  have c1 : Continuous fun q : Cover f => q.1.1 := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous fun q : Cover f => q.1.2 := continuous_snd.comp continuous_subtype_val
  have hρ : ∀ q : Cover f, f (θ (-q.1.2.im, q.1.1)) = Complex.exp (q.1.2.re : ℂ) := by
    intro q
    rw [slide hθ]
    congr 1
    apply Complex.ext <;> simp
  have hρ' : ∀ q : Cover f, 0 < (f (θ (-q.1.2.im, q.1.1))).re := fun q => by
    rw [hρ]; exact exp_re_pos (Complex.ofReal_im _)
  let ρ : C(Cover f, Half f) := ⟨fun q => ⟨θ (-q.1.2.im, q.1.1), hρ' q⟩,
    Continuous.subtype_mk (hc.comp ((Complex.continuous_im.comp c2).neg.prodMk c1)) hρ'⟩
  refine ⟨⟨σ, ρ, ⟨⟨⟨fun p => ⟨θ (-(1 - (p.1 : ℝ)) * Complex.arg (f p.2.1), p.2.1),
      slide_half hθ p.2 p.1.2.1 p.1.2.2⟩, ?_⟩, ?_, ?_⟩⟩,
    ⟨⟨⟨fun p => ⟨(θ (-(1 - (p.1 : ℝ)) * p.2.1.2.im, p.2.1.1),
        p.2.1.2 + ((-(1 - (p.1 : ℝ)) * p.2.1.2.im : ℝ) : ℂ) * Complex.I), slide hθ p.2 _⟩, ?_⟩, ?_, ?_⟩⟩⟩,
    fun x => rfl⟩
  · refine Continuous.subtype_mk (hc.comp (Continuous.prodMk ?_ (continuous_subtype_val.comp continuous_snd))) _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).neg).mul
      ((cont_arg hf).comp continuous_snd)
  · intro x
    apply Subtype.ext
    simp [σ, ρ, Complex.log_im]
  · intro x
    apply Subtype.ext
    simp [h0]
  · have c3 : Continuous fun p : unitInterval × Cover f => -(1 - (p.1 : ℝ)) * p.2.1.2.im :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).neg).mul
        (Complex.continuous_im.comp (c2.comp continuous_snd))
    refine Continuous.subtype_mk (Continuous.prodMk (hc.comp (c3.prodMk (c1.comp continuous_snd))) ?_) _
    exact (c2.comp continuous_snd).add ((Complex.continuous_ofReal.comp c3).mul continuous_const)
  · intro q
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · simp [σ, ρ]
    · show _ = Complex.log (f (θ (-q.1.2.im, q.1.1)))
      rw [hρ, ← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      apply Complex.ext <;> simp
  · intro q
    apply Subtype.ext
    refine Prod.ext ?_ ?_ <;> simp [h0]

end general

lemma eval_scale {n m : ℕ} (w : Fin n → ℕ) (p : MvPolynomial (Fin n) ℂ) (hm : m ≠ 0)
    (hp : MvPolynomial.IsWeightedHomogeneous w p m) (t : ℝ) (x : Fin n → ℂ) :
    MvPolynomial.eval (fun i => Complex.exp ((t * w i / m : ℝ) * Complex.I) * x i) p
      = Complex.exp (t * Complex.I) * MvPolynomial.eval x p := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : (∑ i, d i * w i) = m := by
    have := hp (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  have : ∏ i, Complex.exp ((t * w i / m : ℝ) * Complex.I) ^ d i = Complex.exp (t * Complex.I) := by
    simp_rw [← Complex.exp_nat_mul]
    rw [← Complex.exp_sum]
    congr 1
    have h2 : ((∑ i, d i * w i : ℕ) : ℂ) = m := by rw [hw]
    push_cast at h2 ⊢
    calc _ = (∑ i, (d i : ℂ) * w i) * (t / m * Complex.I) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [h2]; field_simp
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, this]
  ring

theorem part3 (n m : ℕ) (w : Fin n → ℕ) (p : MvPolynomial (Fin n) ℂ) (r : ℝ) (hm : m ≠ 0)
    (hp : MvPolynomial.IsWeightedHomogeneous w p m) :
    ∃ e : ContinuousMap.HomotopyEquiv
        (Half fun x : {x : EuclideanSpace ℂ (Fin n) // ‖x‖ < r} => MvPolynomial.eval (fun i => x.1 i) p)
        (Cover fun x : {x : EuclideanSpace ℂ (Fin n) // ‖x‖ < r} => MvPolynomial.eval (fun i => x.1 i) p),
      ∀ x, (e x).1 = (x.1, Complex.log (MvPolynomial.eval (fun i => x.1.1 i) p)) := by
  have hcoord : Continuous fun x : {x : EuclideanSpace ℂ (Fin n) // ‖x‖ < r} => fun i => x.1 i :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  let rot : ℝ × {x : EuclideanSpace ℂ (Fin n) // ‖x‖ < r} → EuclideanSpace ℂ (Fin n) := fun q =>
    WithLp.toLp 2 fun i => Complex.exp ((q.1 * w i / m : ℝ) * Complex.I) * q.2.1 i
  have hnorm : ∀ q, ‖rot q‖ = ‖q.2.1‖ := by
    intro q
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [rot, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hrot : Continuous rot := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Continuous.mul ?_ ((continuous_apply i).comp (hcoord.comp continuous_snd))
    refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    exact (continuous_fst.mul continuous_const).div_const _
  have hlt : ∀ q, ‖rot q‖ < r := fun q => by rw [hnorm]; exact q.2.2
  refine part2 (fun q => ⟨rot q, hlt q⟩)
    ((MvPolynomial.continuous_eval p).comp hcoord) (Continuous.subtype_mk hrot hlt) ?_ ?_
  · intro x
    apply Subtype.ext
    ext i
    simp [rot]
  · intro t x
    exact eval_scale w p hm hp t fun i => x.1 i

end OMA.P498790

theorem OMA.solution : type_of% @OMA.S_mo_498790.main :=
  ⟨fun _ _ _ hf => OMA.P498790.part1 hf, fun _ _ _ θ hf hc h0 h => OMA.P498790.part2 θ hf hc h0 h,
    OMA.P498790.part3⟩
