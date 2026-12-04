import OMAStatements.S_mo_372338

open OMA.S_mo_372338

private abbrev Mo372338Phase := ↥(Metric.sphere (0 : ℂ) 1)

private abbrev Mo372338Ambient := WithLp 2 (ℂ × ℂ)

private lemma mo372338_phase (u : ℂ) :
    u ∈ Metric.sphere (0 : ℂ) 1 ↔ Complex.normSq u = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← Complex.sq_norm]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have hu := norm_nonneg u
    nlinarith

private lemma mo372338_sphere (x : Mo372338Ambient) :
    x ∈ Metric.sphere (0 : Mo372338Ambient) 1 ↔
      Complex.normSq (WithLp.ofLp x).1 + Complex.normSq (WithLp.ofLp x).2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, WithLp.prod_norm_eq_of_L2,
    Complex.sq_norm, Complex.sq_norm]
  change Real.sqrt (Complex.normSq (WithLp.ofLp x).1 + Complex.normSq (WithLp.ofLp x).2) = 1 ↔ _
  constructor
  · intro h
    have hs := Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg (WithLp.ofLp x).1)
      (Complex.normSq_nonneg (WithLp.ofLp x).2))
    rw [h] at hs
    linarith
  · intro h
    rw [h, Real.sqrt_one]

private lemma mo372338_s3_connected : PathConnectedSpace S3 := by
  have hr : 1 < Module.rank ℝ Mo372338Ambient := by
    rw [← Module.finrank_eq_rank, (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq,
      Module.finrank_prod, Complex.finrank_real_complex]
    norm_num
  letI : PathConnectedSpace ↥(Metric.sphere (0 : Mo372338Ambient) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hr 0 (by norm_num))
  let f : ↥(Metric.sphere (0 : Mo372338Ambient) 1) → S3 :=
    fun x => ⟨WithLp.ofLp x.val, (mo372338_sphere x.val).mp x.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (WithLp.prod_continuous_ofLp 2 ℂ ℂ).comp continuous_subtype_val
  have hs : Function.Surjective f := by
    intro x
    refine ⟨⟨WithLp.toLp 2 x.val, (mo372338_sphere _).mpr x.property⟩, ?_⟩
    exact Subtype.ext (by rfl)
  exact hs.pathConnectedSpace hf

private lemma mo372338_phase_connected : PathConnectedSpace Mo372338Phase := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hr 0 (by norm_num))

private def mo372338_rotate (z : S3) (u : Mo372338Phase) : S3 :=
  ⟨(u.val * z.val.1, u.val * z.val.2), by
    have hu := (mo372338_phase u.val).mp u.property
    simpa [Complex.normSq_mul, hu] using z.property⟩

private lemma mo372338_rotate_hopf (z : S3) (u : Mo372338Phase) :
    hopf (mo372338_rotate z u) = hopf z := by
  have hu := (mo372338_phase u.val).mp u.property
  have he : u.val * star u.val = 1 := by
    calc
      u.val * star u.val = (Complex.normSq u.val : ℂ) := Complex.mul_conj _
      _ = 1 := by simp [hu]
  apply Prod.ext
  · change Complex.normSq (u.val * z.val.1) - Complex.normSq (u.val * z.val.2) =
      Complex.normSq z.val.1 - Complex.normSq z.val.2
    simp [Complex.normSq_mul, hu]
  · change 2 * (u.val * z.val.1) * star (u.val * z.val.2) =
      2 * z.val.1 * star z.val.2
    rw [star_mul]
    calc
      _ = (u.val * star u.val) * (2 * z.val.1 * star z.val.2) := by ring
      _ = _ := by rw [he, one_mul]

private lemma mo372338_fiber (z w : S3) (h : hopf w = hopf z) :
    ∃ u : Mo372338Phase, mo372338_rotate z u = w := by
  obtain ⟨⟨a, b⟩, hab⟩ := z
  obtain ⟨⟨c, d⟩, hcd⟩ := w
  change Complex.normSq a + Complex.normSq b = 1 at hab
  change Complex.normSq c + Complex.normSq d = 1 at hcd
  have h₁ : Complex.normSq c - Complex.normSq d =
      Complex.normSq a - Complex.normSq b := congrArg Prod.fst h
  have h₂ : (2 : ℂ) * c * star d = 2 * a * star b := congrArg Prod.snd h
  have hcross : c * star d = a * star b := by
    linear_combination h₂ / 2
  have hcross' : d * star c = b * star a := by
    simpa only [star_mul, star_star] using congrArg (star : ℂ → ℂ) hcross
  have hc : Complex.normSq c = Complex.normSq a := by linarith
  have hd : Complex.normSq d = Complex.normSq b := by linarith
  have hsum : (Complex.normSq a : ℂ) + (Complex.normSq b : ℂ) = 1 := by
    exact_mod_cast hab
  let u := c * star a + d * star b
  have ha : u * a = c := by
    calc
      u * a = c * (a * star a) + d * (a * star b) := by dsimp [u]; ring
      _ = c * (Complex.normSq a : ℂ) + c * (d * star d) := by
        rw [← hcross, show a * star a = (Complex.normSq a : ℂ) from Complex.mul_conj a]
        ring
      _ = c := by
        rw [show d * star d = (Complex.normSq d : ℂ) from Complex.mul_conj d, hd,
          ← mul_add, hsum, mul_one]
  have hb : u * b = d := by
    calc
      u * b = c * (b * star a) + d * (b * star b) := by dsimp [u]; ring
      _ = d * (c * star c) + d * (Complex.normSq b : ℂ) := by
        rw [← hcross', show b * star b = (Complex.normSq b : ℂ) from Complex.mul_conj b]
        ring
      _ = d := by
        rw [show c * star c = (Complex.normSq c : ℂ) from Complex.mul_conj c, hc,
          ← mul_add, hsum, mul_one]
  have hu : Complex.normSq u = 1 := by
    calc
      Complex.normSq u = Complex.normSq u * (Complex.normSq a + Complex.normSq b) := by
        rw [hab, mul_one]
      _ = Complex.normSq c + Complex.normSq d := by
        rw [mul_add, ← Complex.normSq_mul, ← Complex.normSq_mul, ha, hb]
      _ = 1 := hcd
  refine ⟨⟨u, (mo372338_phase u).mpr hu⟩, ?_⟩
  apply Subtype.ext
  exact Prod.ext ha hb

private def mo372338_param (n : ℕ) (p : S3 × (Fin (n + 1) → Mo372338Phase)) : Cech n :=
  ⟨fun i => mo372338_rotate p.1 (p.2 i), by
    intro i
    rw [mo372338_rotate_hopf, mo372338_rotate_hopf]⟩

private lemma mo372338_param_continuous (n : ℕ) : Continuous (mo372338_param n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).mul
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
    ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).mul
    (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))

private lemma mo372338_param_surjective (n : ℕ) : Function.Surjective (mo372338_param n) := by
  intro q
  have h : ∀ i, ∃ u : Mo372338Phase, mo372338_rotate (q.val 0) u = q.val i :=
    fun i => mo372338_fiber _ _ (q.property i)
  choose u hu using h
  refine ⟨(q.val 0, u), ?_⟩
  apply Subtype.ext
  exact funext hu

theorem OMA.solution : type_of% @OMA.S_mo_372338.main := by
  intro n
  letI := mo372338_s3_connected
  letI := mo372338_phase_connected
  letI : PathConnectedSpace (Cech n) :=
    (mo372338_param_surjective n).pathConnectedSpace (mo372338_param_continuous n)
  exact ⟨inferInstance, inferInstance⟩
