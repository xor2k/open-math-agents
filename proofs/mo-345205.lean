import OMAStatements.S_mo_345205
open OMA.S_mo_345205
open Set Metric Filter MeasureTheory

private def moDomain : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ ≠ 1 ∨ p.2 ≠ 0}

private def moKernel (p q : ℂ × ℂ) : ℂ :=
  (1 - p.1 * star q.1)^2 + p.2 * star q.2

private lemma moOpen : IsOpen moDomain := by
  change IsOpen (({1} : Set ℝ)ᶜ.preimage (fun p : ℂ × ℂ => ‖p.1‖) ∪
    ({0} : Set ℂ)ᶜ.preimage Prod.snd)
  exact (isClosed_singleton.isOpen_compl.preimage continuous_fst.norm).union
    (isClosed_singleton.isOpen_compl.preimage continuous_snd)

private lemma moConnected : IsConnected moDomain := by
  have hc : IsConnected (({0} : Set ℂ)ᶜ) :=
    isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
  have hd : Dense ((univ : Set ℂ) ×ˢ ({0} : Set ℂ)ᶜ) :=
    dense_univ.prod (dense_compl_singleton 0)
  apply (isConnected_univ.prod hc).subset_closure
  · intro p hp
    exact Or.inr (by simpa using hp.2)
  · rw [hd.closure_eq]
    exact subset_univ _

private lemma moPositive (p : ℂ × ℂ) (hp : p ∈ moDomain) :
    0 < (moKernel p p).re := by
  change ‖p.1‖ ≠ 1 ∨ p.2 ≠ 0 at hp
  change 0 < ((1 - p.1 * (starRingEnd ℂ) p.1)^2 +
    p.2 * (starRingEnd ℂ) p.2).re
  rw [Complex.mul_conj, Complex.mul_conj]
  have he : (((1 - (Complex.normSq p.1 : ℂ))^2 + (Complex.normSq p.2 : ℂ)).re) =
      (1 - Complex.normSq p.1)^2 + Complex.normSq p.2 := by norm_cast
  rw [he, ← Complex.sq_norm, ← Complex.sq_norm]
  rcases hp with h | h
  · have hn := norm_nonneg p.1
    have hh : 1 - ‖p.1‖^2 ≠ 0 := by
      intro hz
      have hh' : ‖p.1‖ = 1 := by nlinarith
      exact h hh'
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hh) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))

private lemma moSymm (p q : ℂ × ℂ) : moKernel q p = star (moKernel p q) := by
  simp only [moKernel, star_add, star_pow, star_sub, star_one, star_mul, star_star]

private lemma moDiff (q : ℂ × ℂ) : Differentiable ℂ (fun p => moKernel p q) := by
  unfold moKernel
  fun_prop

private lemma moExtend {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (g : ℂ × ℂ → H) (hg : DifferentiableOn ℂ g moDomain) :
    ∃ G : ℂ → H, Continuous G ∧ ∀ z, ‖z‖ ≠ 1 → G z = g (z, 0) := by
  let k : ℂ := 2 * ↑Real.pi * Complex.I
  let G : ℂ → H := fun z => k⁻¹ • circleIntegral (fun b => b⁻¹ • g (z, b)) 0 1
  refine ⟨G, ?_, ?_⟩
  · have hn (t : ℝ) : circleMap 0 1 t ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_circleMap_zero]
      norm_num
    have hc : Continuous (fun p : ℂ × ℝ => g (p.1, circleMap 0 1 p.2)) :=
      hg.continuousOn.comp_continuous
        (continuous_fst.prodMk ((continuous_circleMap 0 1).comp continuous_snd))
        (fun p => Or.inr (hn p.2))
    unfold G circleIntegral
    apply continuous_const.smul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
    change Continuous (fun p : ℂ × ℝ => deriv (circleMap 0 1) p.2 •
      ((circleMap 0 1 p.2)⁻¹ • g (p.1, circleMap 0 1 p.2)))
    simp only [deriv_circleMap]
    have hm : Continuous (fun p : ℂ × ℝ => circleMap 0 1 p.2) :=
      (continuous_circleMap 0 1).comp continuous_snd
    exact (hm.mul continuous_const).smul ((hm.inv₀ (fun p => hn p.2)).smul hc)
  · intro z hz
    have hm : Differentiable ℂ (fun b : ℂ => (z, b)) := by fun_prop
    have hb : DifferentiableOn ℂ (fun b : ℂ => g (z, b)) univ :=
      hg.comp hm.differentiableOn (fun _ _ => Or.inl hz)
    have hbc : DiffContOnCl ℂ (fun b : ℂ => g (z, b)) (ball 0 1) :=
      (hb.mono (subset_univ _)).diffContOnCl
    have hi := hbc.circleIntegral_sub_inv_smul (w := 0) (mem_ball_self (by norm_num))
    simp only [sub_zero] at hi
    change k⁻¹ • circleIntegral (fun b => b⁻¹ • g (z, b)) 0 1 = g (z, 0)
    rw [hi, ← smul_assoc]
    change (k⁻¹ * k) • g (z, 0) = g (z, 0)
    rw [inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

private lemma moBoundary {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : ℂ × ℂ → H) (G : ℂ → H) (hG : Continuous G)
    (he : ∀ z, ‖z‖ ≠ 1 → G z = g (z, 0))
    (ho : ∀ p ∈ moDomain, ∀ q ∈ moDomain, moKernel p q = 0 →
      inner ℂ (g p) (g q) = 0)
    (z : ℂ) (hz : ‖z‖ = 1) : G z = 0 := by
  let a : ℝ → ℂ := fun t => (t : ℂ) * z
  let b : ℝ → ℂ := fun t => (t : ℂ)⁻¹ * z
  let S : Set ℝ := Ioo (0 : ℝ) 1
  have ha : Continuous a := Complex.continuous_ofReal.mul continuous_const
  have hb : ContinuousAt b 1 :=
    (Complex.continuous_ofReal.continuousAt.inv₀ (by norm_num)).mul continuousAt_const
  have ha1 : a 1 = z := by simp [a]
  have hb1 : b 1 = z := by simp [b]
  have hc : ContinuousAt (fun t => inner ℂ (G (a t)) (G (b t))) 1 :=
    continuous_inner.continuousAt.comp
      ((hG.continuousAt.comp ha.continuousAt).prodMk (hG.continuousAt.comp hb))
  have hs : (1 : ℝ) ∈ closure S := by
    change (1 : ℝ) ∈ closure (Ioo 0 1)
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  letI : (nhdsWithin (1 : ℝ) S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs
  have hlim : Tendsto (fun t => inner ℂ (G (a t)) (G (b t)))
      (nhdsWithin (1 : ℝ) S) (nhds (inner ℂ (G z) (G z))) := by
    have ht := hc.continuousWithinAt (s := S)
    unfold ContinuousWithinAt at ht
    simpa only [ha1, hb1] using ht
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  apply isClosed_singleton.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := S)] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have htn : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have han : ‖a t‖ ≠ 1 := by
    simp [a, norm_mul, hz, abs_of_pos ht0, ht1.ne]
  have hbn : ‖b t‖ ≠ 1 := by
    simp [b, norm_mul, norm_inv, hz, abs_of_pos ht0, ht1.ne]
  have hzz : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hz]
    norm_num
  have hab : a t * (starRingEnd ℂ) (b t) = 1 := by
    simp only [a, b, map_mul, map_inv₀, Complex.conj_ofReal]
    calc
      (t : ℂ) * z * ((t : ℂ)⁻¹ * (starRingEnd ℂ) z) =
          ((t : ℂ) * (t : ℂ)⁻¹) * (z * (starRingEnd ℂ) z) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ htn, hzz, mul_one]
  rw [mem_singleton_iff, he _ han, he _ hbn]
  apply ho (a t, 0) (Or.inl han) (b t, 0) (Or.inl hbn)
  change (1 - a t * (starRingEnd ℂ) (b t))^2 + 0 * star (0 : ℂ) = 0
  simp [hab]

private lemma moImpossible {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (g : ℂ × ℂ → H) (hg : DifferentiableOn ℂ g moDomain)
    (hn : ∀ p ∈ moDomain, g p ≠ 0)
    (ho : ∀ p ∈ moDomain, ∀ q ∈ moDomain, moKernel p q = 0 →
      inner ℂ (g p) (g q) = 0) : False := by
  obtain ⟨G, hc, he⟩ := moExtend g hg
  have hh : DifferentiableOn ℂ G (ball (0 : ℂ) 1) := by
    have hm : Differentiable ℂ (fun z : ℂ => (z, (0 : ℂ))) := by fun_prop
    have hmem : ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ ≠ 1 := by
      intro z hz
      exact (by simpa [mem_ball, dist_zero_right] using hz : ‖z‖ < 1).ne
    exact (hg.comp hm.differentiableOn (fun z hz => Or.inl (hmem z hz))).congr
      (fun z hz => he z (hmem z hz))
  have hb : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖G z‖ ≤ 0 := by
    rw [frontier_ball 0 one_ne_zero]
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz
    rw [moBoundary g G hc he ho z hz', norm_zero]
  have h0 : (0 : ℂ) ∈ closure (ball (0 : ℂ) 1) :=
    subset_closure (mem_ball_self (by norm_num))
  have hzero := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ⟨hh, hc.continuousOn⟩ hb h0
  rw [he 0 (by simp)] at hzero
  exact hn (0, 0) (Or.inl (by simp)) (norm_le_zero_iff.mp hzero)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345205.main) := by
  intro h
  let e := ContinuousLinearEquiv.piFinTwo ℂ (fun _ : Fin 2 => ℂ)
  let X := e ⁻¹' moDomain
  let L := fun x y => moKernel (e x) (e y)
  have hopen : IsOpen X := moOpen.preimage e.continuous
  have hconn : IsConnected X := e.toHomeomorph.isConnected_preimage.mpr moConnected
  have hd (y : Fin 2 → ℂ) : DifferentiableOn ℂ (fun x => L x y) X :=
    ((moDiff (e y)).comp e.differentiable).differentiableOn
  obtain ⟨H, instN, instI, instC, f, hf, hn, ho⟩ :=
    h 2 X L hopen hconn (fun x hx => moPositive (e x) hx)
      (fun x _ y _ => moSymm (e x) (e y)) (fun y _ => hd y)
  letI := instN
  letI := instI
  letI := instC
  have hm : MapsTo e.symm moDomain X := by
    intro p hp
    change e (e.symm p) ∈ moDomain
    simpa only [e.apply_symm_apply] using hp
  apply moImpossible (fun p => f (e.symm p))
    (hf.comp e.symm.differentiable.differentiableOn hm)
    (fun p hp => hn (e.symm p) (hm hp))
  intro p hp q hq hz
  apply (ho (e.symm p) (hm hp) (e.symm q) (hm hq)).mpr
  simpa only [L, e.apply_symm_apply] using hz
