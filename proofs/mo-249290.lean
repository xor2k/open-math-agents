import OMAStatements.S_mo_249290

open Polynomial Filter Topology Metric

namespace OMA.P249290

theorem hurwitz (q : ℂ → ℂ → ℂ) (hc : Continuous (fun p : ℂ × ℂ => q p.1 p.2))
    (hd : ∀ w, Differentiable ℂ (fun z => q z w)) (z0 : ℂ)
    (h0 : q z0 0 = 0) (hiso : ∀ᶠ z in 𝓝[≠] z0, q z 0 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ → ∃ z, ‖z - z0‖ < ε ∧ q z w = 0 := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hiso
  obtain ⟨r0, hr0, hr0'⟩ := hiso
  set r := min (ε / 2) (r0 / 2) with hr
  have hrpos : 0 < r := lt_min (by linarith) (by linarith)
  have hK : IsCompact (sphere z0 r) := isCompact_sphere z0 r
  have hKne : (sphere z0 r).Nonempty := NormedSpace.sphere_nonempty.mpr hrpos.le
  have hcont0 : Continuous (fun z => q z 0) := hc.comp (Continuous.prodMk continuous_id continuous_const)
  obtain ⟨zm, hzm, hmin⟩ := hK.exists_isMinOn hKne (hcont0.norm.continuousOn)
  set m := ‖q zm 0‖ with hm
  have hne : ∀ z ∈ sphere z0 r, q z 0 ≠ 0 := by
    intro z hz
    apply hr0'
    · rw [mem_sphere] at hz; rw [hz]; have := min_le_right (ε/2) (r0/2); linarith
    · intro h; rw [Set.mem_singleton_iff] at h; subst h; simp at hz; linarith
  have hmpos : 0 < m := norm_pos_iff.mpr (hne zm hzm)
  have hmle : ∀ z ∈ sphere z0 r, m ≤ ‖q z 0‖ := fun z hz => hmin hz
  -- tube lemma
  have hn : IsOpen {p : ℂ × ℂ | m / 2 < ‖q p.1 p.2‖} :=
    isOpen_lt continuous_const hc.norm
  have hsub : sphere z0 r ×ˢ ({0} : Set ℂ) ⊆ {p : ℂ × ℂ | m / 2 < ‖q p.1 p.2‖} := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    simp only [Set.mem_singleton_iff] at hw
    subst hw
    simp only [Set.mem_setOf_eq]
    have := hmle z hz; linarith
  obtain ⟨u, v, hu, hv, hKu, h0v, huv⟩ :=
    generalized_tube_lemma hK isCompact_singleton hn hsub
  have hv0 : (0 : ℂ) ∈ v := h0v rfl
  obtain ⟨ρ2, hρ2, hρ2'⟩ := Metric.isOpen_iff.mp hv 0 hv0
  have hcz0 : Continuous (fun w => q z0 w) := hc.comp (Continuous.prodMk continuous_const continuous_id)
  have : ∀ᶠ w in 𝓝 (0:ℂ), ‖q z0 w‖ < m / 2 := by
    have h := hcz0.continuousAt (x := 0)
    have : ∀ᶠ w in 𝓝 (0:ℂ), q z0 w ∈ ball (0:ℂ) (m/2) := by
      apply h.preimage_mem_nhds
      rw [h0]; exact ball_mem_nhds _ (by linarith)
    filter_upwards [this] with w hw
    simpa using hw
  obtain ⟨ρ1, hρ1, hρ1'⟩ := Metric.eventually_nhds_iff.mp this
  refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, ?_⟩
  intro w hw
  by_contra hcon
  push Not at hcon
  have hnz : ∀ z ∈ closedBall z0 r, q z w ≠ 0 := by
    intro z hz
    apply hcon
    rw [mem_closedBall, dist_eq_norm] at hz
    have := min_le_left (ε/2) (r0/2); linarith
  have hwv : w ∈ v := hρ2' (by rw [mem_ball, dist_zero_right]; exact lt_of_lt_of_le hw (min_le_right _ _))
  have hsph : ∀ z ∈ sphere z0 r, m / 2 < ‖q z w‖ := by
    intro z hz
    exact huv (Set.mk_mem_prod (hKu hz) hwv)
  have hdiff : DiffContOnCl ℂ (fun z => (q z w)⁻¹) (ball z0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z0 hrpos.ne']
    intro z hz
    exact ((hd w) z).differentiableWithinAt.inv (hnz z hz)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hdiff
    (C := 2 / m) (by
      intro z hz
      rw [frontier_ball z0 hrpos.ne'] at hz
      have := hsph z hz
      rw [norm_inv]
      rw [inv_le_comm₀ (by linarith) (by positivity)]
      rw [inv_div]; linarith)
    (z := z0) (subset_closure (mem_ball_self hrpos))
  have h1 : ‖q z0 w‖ < m / 2 := hρ1' (by rw [dist_zero_right]; exact lt_of_lt_of_le hw (min_le_left _ _))
  have hq0 : q z0 w ≠ 0 := hnz z0 (mem_closedBall_self hrpos.le)
  rw [norm_inv] at hmax
  have hpos : 0 < ‖q z0 w‖ := norm_pos_iff.mpr hq0
  rw [inv_le_comm₀ hpos (by positivity), inv_div] at hmax
  linarith

def UF (P : ℂ[X]) : Prop := ∀ w : ℂ, 0 < w.im → P.eval w ≠ 0

theorem gl (P : ℂ[X]) (hP : UF P) (hd : derivative P ≠ 0) : UF (derivative P) := by
  intro w hw h
  have hdeg : 0 < P.degree := by
    by_contra hc
    push Not at hc
    exact hd (derivative_of_natDegree_zero (natDegree_eq_zero_iff_degree_le_zero.mpr hc))
  have hmem : w ∈ (derivative P).rootSet ℂ := by
    rw [mem_rootSet]; exact ⟨hd, by simpa using h⟩
  have hconv : Convex ℝ {z : ℂ | z.im ≤ 0} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    nlinarith
  have hsub : P.rootSet ℂ ⊆ {z : ℂ | z.im ≤ 0} := by
    intro z hz
    rw [mem_rootSet] at hz
    simp only [Set.mem_setOf_eq]
    by_contra hc
    push Not at hc
    exact hP z hc (by simpa using hz.2)
  have := convexHull_min hsub hconv (rootSet_derivative_subset_convexHull_rootSet hdeg hmem)
  simp only [Set.mem_setOf_eq] at this
  linarith

theorem gl_iter (j : ℕ) : ∀ P : ℂ[X], UF P → derivative^[j] P ≠ 0 → UF (derivative^[j] P) := by
  induction j with
  | zero => intro P hP _; simpa using hP
  | succ j ih =>
    intro P hP hne
    rw [Function.iterate_succ, Function.comp_apply] at hne ⊢
    have hd : derivative P ≠ 0 := by
      intro h; rw [h] at hne; apply hne
      clear ih hne h
      induction j with
      | zero => simp
      | succ j ih2 => rw [Function.iterate_succ, Function.comp_apply, derivative_zero, ih2]
    exact ih _ (gl P hP hd) hne

theorem iso (P : ℂ[X]) (hP : P ≠ 0) (z0 : ℂ) : ∀ᶠ z in 𝓝[≠] z0, P.eval z ≠ 0 := by
  have hfin : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOf_isRoot hP
  have hcl : IsClosed ({z : ℂ | P.IsRoot z} \ {z0}) := (hfin.subset Set.diff_subset).isClosed
  have hmem : ({z : ℂ | P.IsRoot z} \ {z0})ᶜ ∈ 𝓝 z0 :=
    hcl.isOpen_compl.mem_nhds (by simp)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hmem] with z hz hne h
  exact hz ⟨h, hne⟩

theorem conj_eval (p : ℝ[X]) (z : ℂ) :
    p.eval₂ Complex.ofRealHom ((starRingEnd ℂ) z) = (starRingEnd ℂ) (p.eval₂ Complex.ofRealHom z) := by
  rw [hom_eval₂]
  congr 1
  ext x
  simp

theorem splits_of_noUHP : ∀ (n : ℕ) (p : ℝ[X]), p.natDegree = n →
    (∀ z : ℂ, 0 < z.im → p.eval₂ Complex.ofRealHom z ≠ 0) → p.Splits := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hpn hp
    by_cases hn : n = 0
    · subst hn
      rw [natDegree_eq_zero] at hpn
      obtain ⟨c, rfl⟩ := hpn
      exact Splits.C c
    · have hdeg : (p.map Complex.ofRealHom).degree ≠ 0 := by
        rw [degree_map]; intro h
        exact hn (hpn ▸ natDegree_eq_of_degree_eq_some h)
      obtain ⟨z, hz⟩ := Complex.exists_root (f := p.map Complex.ofRealHom) (by
        rw [degree_map]
        have : p.natDegree ≠ 0 := hpn ▸ hn
        exact natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero this))
      rw [IsRoot.def, ← eval₂_eq_eval_map] at hz
      have hzim : z.im = 0 := by
        rcases lt_trichotomy z.im 0 with h | h | h
        · exfalso
          apply hp ((starRingEnd ℂ) z) (by simp; linarith)
          rw [conj_eval, hz, map_zero]
        · exact h
        · exact absurd hz (hp z h)
      have hzre : z = (z.re : ℂ) := by
        apply Complex.ext <;> simp [hzim]
      have hroot : p.IsRoot z.re := by
        rw [hzre] at hz
        have : p.eval₂ Complex.ofRealHom (z.re : ℂ) = ((p.eval z.re : ℝ) : ℂ) := by
          rw [← Complex.ofRealHom_eq_coe, eval₂_at_apply]; rfl
        rw [this] at hz
        exact_mod_cast hz
      rw [← mul_divByMonic_eq_iff_isRoot.mpr hroot] at hp ⊢
      rw [splits_X_sub_C_mul_iff]
      have hp0 : p ≠ 0 := by intro h; rw [h] at hpn; simp at hpn; exact hn hpn.symm
      refine ih (p /ₘ (X - C z.re)).natDegree ?_ _ rfl ?_
      · rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]; omega
      · intro w hw h
        apply hp w hw
        rw [eval₂_mul, h, mul_zero]

theorem hurwitz_app (q : ℂ → ℂ → ℂ) (hc : Continuous (fun p : ℂ × ℂ => q p.1 p.2))
    (hd : ∀ w, Differentiable ℂ (fun z => q z w)) (z0 : ℂ) (hz0 : 0 < z0.im)
    (P : ℂ[X]) (hP : P ≠ 0) (hq0 : ∀ z, q z 0 = P.eval z) (hroot : P.eval z0 = 0) :
    ∃ z w : ℂ, 0 < z.im ∧ 0 < w.im ∧ q z w = 0 := by
  have hiso : ∀ᶠ z in 𝓝[≠] z0, q z 0 ≠ 0 := by
    filter_upwards [iso P hP z0] with z hz
    rwa [hq0]
  obtain ⟨ρ, hρ, h⟩ := hurwitz q hc hd z0 (by rw [hq0]; exact hroot) hiso z0.im hz0
  obtain ⟨z, hz, hq⟩ := h ((ρ / 2 : ℝ) * Complex.I) (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]; linarith)
  refine ⟨z, _, ?_, ?_, hq⟩
  · have h1 := Complex.abs_im_le_norm (z - z0)
    rw [Complex.sub_im] at h1
    have := neg_abs_le (z.im - z0.im)
    linarith
  · simp; linarith

theorem im_neg_inv (u : ℂ) (hu : 0 < u.im) : 0 < (-1 / u).im := by
  have hne : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  rw [Complex.div_im]
  simp
  rw [neg_div]; exact neg_neg_of_pos (div_pos hu (Complex.normSq_pos.mpr hne))

noncomputable def phi (t : ℝ) (z : ℂ) : ℝ := Complex.arg (-Complex.I * (z - t)) + Real.pi / 2

theorem phi_exp (t : ℝ) (z : ℂ) :
    ((‖z - t‖ : ℝ) : ℂ) * Complex.exp ((phi t z : ℂ) * Complex.I) = z - t := by
  have h := Complex.norm_mul_exp_arg_mul_I (-Complex.I * (z - t))
  have hn : ‖-Complex.I * (z - t)‖ = ‖z - t‖ := by simp
  rw [hn] at h
  unfold phi
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← mul_assoc, h]
  ring_nf; simp; ring

noncomputable def Theta {j : ℕ} (r : Fin j → ℝ) (s : Fin (j + 1) → ℝ) (z : ℂ) : ℝ :=
  ∑ i, phi (s i) z - ∑ i, phi (r i) z

theorem prod_phi {n : ℕ} (v : Fin n → ℝ) (z : ℂ) :
    ∏ i, (z - v i) = ((∏ i, ‖z - v i‖ : ℝ) : ℂ) * Complex.exp ((∑ i, phi (v i) z : ℝ) * Complex.I) := by
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [phi_exp]

theorem im_formula {j : ℕ} (r : Fin j → ℝ) (s : Fin (j + 1) → ℝ) (κ : ℝ) (z : ℂ)
    (hz : 0 < z.im) :
    ∃ R : ℝ, 0 < R ∧ ((κ : ℂ) * (∏ i, (z - s i)) / ∏ i, (z - r i)).im = κ * R * Real.sin (Theta r s z) := by
  have hne : ∀ t : ℝ, z - t ≠ 0 := by
    intro t h; have := congrArg Complex.im h; simp at this; linarith
  have hpos : ∀ t : ℝ, 0 < ‖z - t‖ := fun t => norm_pos_iff.mpr (hne t)
  refine ⟨(∏ i, ‖z - s i‖) / ∏ i, ‖z - r i‖, div_pos (Finset.prod_pos fun i _ => hpos _)
    (Finset.prod_pos fun i _ => hpos _), ?_⟩
  rw [prod_phi s, prod_phi r]
  have hQ : ((∏ i, ‖z - r i‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun i _ => hpos (r i)).ne'
  have : (κ : ℂ) * (((∏ i, ‖z - s i‖ : ℝ) : ℂ) * Complex.exp ((∑ i, phi (s i) z : ℝ) * Complex.I)) /
      (((∏ i, ‖z - r i‖ : ℝ) : ℂ) * Complex.exp ((∑ i, phi (r i) z : ℝ) * Complex.I)) =
      ((κ * ((∏ i, ‖z - s i‖) / ∏ i, ‖z - r i‖) : ℝ) : ℂ) * Complex.exp ((Theta r s z : ℝ) * Complex.I) := by
    unfold Theta
    push_cast
    rw [sub_mul, Complex.exp_sub]
    field_simp
  rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem phi_contAt (t : ℝ) (z : ℂ) (h : 0 < z.im ∨ z.re ≠ t) : ContinuousAt (phi t) z := by
  unfold phi
  have hs : -Complex.I * (z - t) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    simp
    rcases h with h | h
    · left; exact h
    · right; intro h'; exact h (by linarith)
  apply ContinuousAt.add _ continuousAt_const
  exact (Complex.continuousAt_arg hs).comp (f := fun z : ℂ => -Complex.I * (z - t)) (by fun_prop)

theorem Theta_contAt {j : ℕ} (r : Fin j → ℝ) (s : Fin (j + 1) → ℝ) (z : ℂ)
    (h : 0 < z.im ∨ ((∀ i, z.re ≠ s i) ∧ ∀ i, z.re ≠ r i)) : ContinuousAt (Theta r s) z := by
  unfold Theta
  apply ContinuousAt.sub
  · exact tendsto_finset_sum _ (fun i _ => phi_contAt _ _ (by tauto))
  · exact tendsto_finset_sum _ (fun i _ => phi_contAt _ _ (by tauto))

theorem phi_real (t x : ℝ) (h : x ≠ t) : phi t x = if x < t then Real.pi else 0 := by
  unfold phi
  rcases lt_or_gt_of_ne h with h | h
  · rw [if_pos h]
    have : -Complex.I * ((x : ℂ) - t) = ((t - x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.arg_real_mul _ (by linarith), Complex.arg_I]; ring
  · rw [if_neg (by linarith)]
    have : -Complex.I * ((x : ℂ) - t) = ((x - t : ℝ) : ℂ) * (-Complex.I) := by push_cast; ring
    rw [this, Complex.arg_real_mul _ (by linarith), Complex.arg_neg_I]; ring

theorem sum_phi_real {n : ℕ} (v : Fin n → ℝ) (x : ℝ) (h : ∀ i, x ≠ v i) :
    ∑ i, phi (v i) x = Real.pi * ((Finset.univ.filter (fun i => x < v i)).card : ℝ) := by
  rw [Finset.sum_congr rfl (fun i _ => phi_real (v i) x (h i))]
  rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul]
  ring

theorem near (F : ℂ → ℝ) (x : ℝ) (hF : ContinuousAt F (x : ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℂ, 0 < z.im ∧ |F z - F x| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hF ε hε
  refine ⟨(x : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I, by simp; linarith, ?_⟩
  have := h (x := (x : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I) (by
    rw [dist_eq_norm]; simp; rw [abs_of_pos (by linarith)]; linarith)
  rwa [Real.dist_eq] at this

theorem card_ge {n : ℕ} (v : Fin n → ℝ) (hv : Monotone v) (x : ℝ) (i : Fin n) (h : x < v i) :
    n - (i : ℕ) ≤ (Finset.univ.filter (fun k => x < v k)).card := by
  rw [← Fin.card_Ici]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_Ici] at hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact lt_of_lt_of_le h (hv hk)

theorem card_le {n : ℕ} (v : Fin n → ℝ) (hv : Monotone v) (x : ℝ) (i : Fin n) (h : v i ≤ x) :
    (Finset.univ.filter (fun k => x < v k)).card ≤ n - 1 - (i : ℕ) := by
  rw [← Fin.card_Ioi]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  simp only [Finset.mem_Ioi]
  by_contra hc
  push Not at hc
  have := hv hc
  linarith

theorem core {j : ℕ} (r : Fin j → ℝ) (s : Fin (j + 1) → ℝ) (hr : Monotone r) (hs : Monotone s)
    (κ : ℝ) (hκ : κ ≠ 0)
    (him : ∀ z : ℂ, 0 < z.im → ((κ : ℂ) * (∏ i, (z - s i)) / ∏ i, (z - r i)).im ≤ 0) :
    ∀ i : Fin j, s i.castSucc ≤ r i ∧ r i ≤ s i.succ := by
  have hsin : ∀ z : ℂ, 0 < z.im → κ * Real.sin (Theta r s z) ≤ 0 := by
    intro z hz
    obtain ⟨R, hR, hf⟩ := im_formula r s κ z hz
    have := him z hz
    rw [hf] at this
    by_contra hc
    push Not at hc
    have : 0 < κ * R * Real.sin (Theta r s z) := by
      have := mul_pos hc hR; nlinarith
    linarith
  set U := {z : ℂ | 0 < z.im} with hUdef
  have hU : IsPreconnected U := by
    apply Convex.isPreconnected
    intro x hx y hy a b ha hb hab
    simp only [hUdef, Set.mem_setOf_eq] at hx hy ⊢
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with h | h
    · subst h; simp at hab; subst hab; simpa using hy
    · nlinarith
  have hI : IsPreconnected (Theta r s '' U) :=
    hU.image _ (fun z hz => (Theta_contAt r s z (Or.inl hz)).continuousWithinAt)
  set M : ℝ := 1 + ∑ i, |r i| + ∑ i, |s i| with hM
  have hrM : ∀ i, |r i| ≤ ∑ i, |r i| := fun i =>
    Finset.single_le_sum (f := fun i => |r i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hsM : ∀ i, |s i| ≤ ∑ i, |s i| := fun i =>
    Finset.single_le_sum (f := fun i => |s i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hr0 : 0 ≤ ∑ i, |r i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hs0 : 0 ≤ ∑ i, |s i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hThreal : ∀ x : ℝ, (∀ i, x ≠ s i) → (∀ i, x ≠ r i) →
      Theta r s x = Real.pi * ((Finset.univ.filter (fun i => x < s i)).card : ℝ) -
        Real.pi * ((Finset.univ.filter (fun i => x < r i)).card : ℝ) := by
    intro x h1 h2
    unfold Theta
    rw [sum_phi_real s x h1, sum_phi_real r x h2]
  have hcontR : ∀ x : ℝ, (∀ i, x ≠ s i) → (∀ i, x ≠ r i) → ContinuousAt (Theta r s) (x : ℂ) := by
    intro x h1 h2
    apply Theta_contAt
    right; simp only [Complex.ofReal_re]; exact ⟨h1, h2⟩
  -- point x0 = M
  have hx0s : ∀ i, M ≠ s i := by
    intro i h; have := hsM i; have := le_abs_self (s i); linarith
  have hx0r : ∀ i, M ≠ r i := by
    intro i h; have := hrM i; have := le_abs_self (r i); linarith
  have hTh0 : Theta r s M = 0 := by
    rw [hThreal M hx0s hx0r]
    have e1 : Finset.univ.filter (fun i => M < s i) = ∅ := by
      apply Finset.filter_false_of_mem; intro i _ h; have := hsM i; have := le_abs_self (s i); linarith
    have e2 : Finset.univ.filter (fun i => M < r i) = ∅ := by
      apply Finset.filter_false_of_mem; intro i _ h; have := hrM i; have := le_abs_self (r i); linarith
    rw [e1, e2]; simp
  have hx1s : ∀ i, -M ≠ s i := by
    intro i h; have := hsM i; have := neg_abs_le (s i); linarith
  have hx1r : ∀ i, -M ≠ r i := by
    intro i h; have := hrM i; have := neg_abs_le (r i); linarith
  have hTh1 : Theta r s (-M : ℝ) = Real.pi := by
    rw [hThreal (-M) hx1s hx1r]
    have e1 : Finset.univ.filter (fun i => -M < s i) = Finset.univ := by
      apply Finset.filter_true_of_mem; intro i _; have := hsM i; have := neg_abs_le (s i); linarith
    have e2 : Finset.univ.filter (fun i => -M < r i) = Finset.univ := by
      apply Finset.filter_true_of_mem; intro i _; have := hrM i; have := neg_abs_le (r i); linarith
    rw [e1, e2]; simp; ring
  obtain ⟨z0, hz0, ht0⟩ := near (Theta r s) M (hcontR M hx0s hx0r) (Real.pi / 4) (by positivity)
  obtain ⟨z1, hz1, ht1⟩ := near (Theta r s) (-M) (hcontR (-M) hx1s hx1r) (Real.pi / 4) (by positivity)
  rw [hTh0] at ht0
  rw [hTh1] at ht1
  have hpi := Real.pi_pos
  have ht0' := abs_lt.mp ht0
  have ht1' := abs_lt.mp ht1
  have hmem0 : Theta r s z0 ∈ Theta r s '' U := ⟨z0, hz0, rfl⟩
  have hmem1 : Theta r s z1 ∈ Theta r s '' U := ⟨z1, hz1, rfl⟩
  have hκneg : κ < 0 := by
    rcases lt_or_gt_of_ne hκ with h | h
    · exact h
    · exfalso
      have : Real.pi / 2 ∈ Theta r s '' U :=
        hI.Icc_subset hmem0 hmem1 ⟨by linarith, by linarith⟩
      obtain ⟨z, hz, hzt⟩ := this
      have := hsin z hz
      rw [hzt, Real.sin_pi_div_two] at this
      linarith
  have hsinpos : ∀ z : ℂ, 0 < z.im → 0 ≤ Real.sin (Theta r s z) := by
    intro z hz
    have := hsin z hz
    by_contra hc; push Not at hc
    nlinarith
  have ht0pos : 0 ≤ Theta r s z0 := by
    by_contra hc; push Not at hc
    have := hsinpos z0 hz0
    have := Real.sin_neg_of_neg_of_neg_pi_lt hc (by linarith)
    linarith
  have hrange : ∀ z : ℂ, 0 < z.im → Theta r s z ∈ Set.Icc 0 Real.pi := by
    intro z hz
    constructor
    · by_contra hc; push Not at hc
      set u := max (Theta r s z) (-(Real.pi / 2))
      have hu : u ∈ Theta r s '' U :=
        hI.Icc_subset ⟨z, hz, rfl⟩ hmem0 ⟨le_max_left _ _, by
          apply max_le <;> linarith⟩
      obtain ⟨z', hz', hz't⟩ := hu
      have h1 := hsinpos z' hz'
      rw [hz't] at h1
      have : Real.sin u < 0 := Real.sin_neg_of_neg_of_neg_pi_lt
        (max_lt hc (by linarith)) (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      linarith
    · by_contra hc; push Not at hc
      set u := min (Theta r s z) (3 * Real.pi / 2)
      have hu : u ∈ Theta r s '' U :=
        hI.Icc_subset hmem0 ⟨z, hz, rfl⟩ ⟨by apply le_min <;> linarith, min_le_left _ _⟩
      obtain ⟨z', hz', hz't⟩ := hu
      have h1 := hsinpos z' hz'
      rw [hz't] at h1
      have hu1 : Real.pi < u := lt_min hc (by linarith)
      have hu2 : u ≤ 3 * Real.pi / 2 := min_le_right _ _
      have : 0 < Real.sin (u - Real.pi) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
  have hcountR : ∀ x : ℝ, (∀ i, x ≠ s i) → (∀ i, x ≠ r i) →
      (Finset.univ.filter (fun i => x < r i)).card ≤ (Finset.univ.filter (fun i => x < s i)).card ∧
      (Finset.univ.filter (fun i => x < s i)).card ≤ (Finset.univ.filter (fun i => x < r i)).card + 1 := by
    intro x h1 h2
    have hc := hcontR x h1 h2
    have hTx : Theta r s x ∈ Set.Icc 0 Real.pi := by
      constructor
      · by_contra hneg; push Not at hneg
        obtain ⟨z, hz, hzx⟩ := near _ x hc (-(Theta r s x)) (by linarith)
        have := (hrange z hz).1
        have := (abs_lt.mp hzx).2
        linarith
      · by_contra hneg; push Not at hneg
        obtain ⟨z, hz, hzx⟩ := near _ x hc (Theta r s x - Real.pi) (by linarith)
        have := (hrange z hz).2
        have := (abs_lt.mp hzx).1
        linarith
    rw [hThreal x h1 h2] at hTx
    obtain ⟨ha, hb⟩ := hTx
    have key : ∀ A B : ℝ, 0 ≤ Real.pi * A - Real.pi * B → Real.pi * A - Real.pi * B ≤ Real.pi →
        B ≤ A ∧ A ≤ B + 1 := by
      intro A B h1 h2
      constructor <;> nlinarith
    obtain ⟨h3, h4⟩ := key _ _ ha hb
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  have hcount : ∀ x : ℝ,
      (Finset.univ.filter (fun i => x < r i)).card ≤ (Finset.univ.filter (fun i => x < s i)).card ∧
      (Finset.univ.filter (fun i => x < s i)).card ≤ (Finset.univ.filter (fun i => x < r i)).card + 1 := by
    intro x
    have hev : ∀ᶠ x' in 𝓝[>] x, x < x' ∧ (∀ i, x < s i → x' < s i) ∧ (∀ i, x < r i → x' < r i) := by
      refine (eventually_mem_nhdsWithin).and ((Filter.eventually_all.mpr ?_).and (Filter.eventually_all.mpr ?_))
      · intro i
        by_cases h : x < s i
        · filter_upwards [Ioo_mem_nhdsGT h] with x' hx' _ using hx'.2
        · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
      · intro i
        by_cases h : x < r i
        · filter_upwards [Ioo_mem_nhdsGT h] with x' hx' _ using hx'.2
        · exact Filter.Eventually.of_forall (fun _ h' => absurd h' h)
    obtain ⟨x', hxx', hs', hr'⟩ := hev.exists
    have e1 : Finset.univ.filter (fun i => x < s i) = Finset.univ.filter (fun i => x' < s i) := by
      apply Finset.filter_congr; intro i _
      exact ⟨hs' i, fun h => lt_trans hxx' h⟩
    have e2 : Finset.univ.filter (fun i => x < r i) = Finset.univ.filter (fun i => x' < r i) := by
      apply Finset.filter_congr; intro i _
      exact ⟨hr' i, fun h => lt_trans hxx' h⟩
    rw [e1, e2]
    apply hcountR
    · intro i h
      by_cases hi : x < s i
      · have := hs' i hi; linarith
      · push Not at hi; linarith
    · intro i h
      by_cases hi : x < r i
      · have := hr' i hi; linarith
      · push Not at hi; linarith
  intro i
  constructor
  · by_contra h
    push Not at h
    have h1 := card_ge s hs (r i) i.castSucc h
    have h2 := card_le r hr (r i) i le_rfl
    have h3 := (hcount (r i)).2
    simp only [Fin.coe_castSucc] at h1
    have := i.isLt
    omega
  · by_contra h
    push Not at h
    have h1 := card_le s hs (s i.succ) i.succ le_rfl
    have h2 := card_ge r hr (s i.succ) i h
    have h3 := (hcount (s i.succ)).1
    simp only [Fin.val_succ] at h1
    have := i.isLt
    omega

theorem low2 (P : ℂ[X]) (hP : UF P) (e : ℕ) (hdeg : P.natDegree ≤ e + 1) (h0 : P.coeff 0 ≠ 0) :
    ∀ w : ℂ, 0 < w.im → ((e + 1 : ℕ) : ℂ) * P.coeff 0 * w - P.coeff 1 ≠ 0 := by
  let R : ℂ[X] := ∑ m ∈ Finset.range (e + 2), C (P.coeff m * (-1) ^ m) * X ^ (e + 1 - m)
  have hRUF : UF R := by
    intro u hu hR
    have hune : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
    apply hP (-1 / u) (im_neg_inv u hu)
    have h1 : P.eval (-1 / u) = ∑ m ∈ Finset.range (e + 2), P.coeff m * (-1 / u) ^ m :=
      eval_eq_sum_range' (by omega) _
    have h2 : R.eval u = u ^ (e + 1) * P.eval (-1 / u) := by
      rw [h1, Finset.mul_sum]
      simp only [R, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
      apply Finset.sum_congr rfl
      intro m hm
      simp at hm
      rw [show u ^ (e + 1) = u ^ (e + 1 - m) * u ^ m by rw [← pow_add]; congr 1; omega]
      rw [div_pow]
      field_simp
    rw [h2] at hR
    exact (mul_eq_zero.mp hR).resolve_left (pow_ne_zero _ hune)
  have hev : ∀ w : ℂ, (derivative^[e] R).eval w =
      (e.factorial : ℂ) * (((e + 1 : ℕ) : ℂ) * P.coeff 0 * w - P.coeff 1) := by
    intro w
    simp only [R, iterate_derivative_sum, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_smul,
      eval_finset_sum, eval_mul, eval_C, eval_smul, eval_pow, eval_X, smul_eq_mul]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    rw [Finset.sum_eq_zero]
    · have e1 : (e + 1 - 0).descFactorial e = (e + 1).factorial := by
        have := Nat.factorial_mul_descFactorial (n := e + 1) (k := e) (by omega)
        rw [show e + 1 - e = 1 by omega, Nat.factorial_one, one_mul] at this
        simpa using this
      have e2 : (e + 1 - (0 + 1)).descFactorial e = e.factorial := by
        simp [Nat.descFactorial_self]
      rw [e1, e2]
      simp [Nat.factorial_succ]
      ring
    · intro m hm
      simp only [Finset.mem_range] at hm
      have : (e + 1 - (m + 1 + 1)).descFactorial e = 0 := by
        rw [Nat.descFactorial_eq_zero_iff_lt]; omega
      simp [this]
      try (right; omega)
  have hne : derivative^[e] R ≠ 0 := by
    intro h
    have a1 := hev 0
    have a2 := hev 1
    rw [h, eval_zero] at a1 a2
    have hf : (e.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero e
    have b1 := (mul_eq_zero.mp a1.symm).resolve_left hf
    have b2 := (mul_eq_zero.mp a2.symm).resolve_left hf
    apply h0
    have : (e : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
    simp at b1
    rw [b1] at b2
    simp at b2
    exact b2.resolve_left this
  intro w hw h
  apply gl_iter e R hRUF hne w hw
  rw [hev, h, mul_zero]

section main
variable (f : ℕ → ℝ[X]) (N : ℕ)
  (hdeg : ∀ j, j ≤ N → f j ≠ 0 ∧ (f j).natDegree = j)
  (hstab : OMA.S_mo_249290.StableSection f N)

noncomputable def Pk (k : ℕ) : ℂ[X] := (f k).map Complex.ofRealHom

include hdeg in
theorem Pk_ne (k : ℕ) (hk : k ≤ N) : Pk f k ≠ 0 := by
  unfold Pk
  exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr (hdeg k hk).1

theorem stab' (hstab : OMA.S_mo_249290.StableSection f N) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    ∑ k ∈ Finset.range (N + 1), (Pk f k).eval z * w ^ k ≠ 0 := by
  have := hstab z w hz hw
  simpa [Pk, eval₂_eq_eval_map] using this

include hdeg hstab in
theorem top_noroot (z0 : ℂ) (hz0 : 0 < z0.im) : (Pk f N).eval z0 ≠ 0 := by
  intro hroot
  let q : ℂ → ℂ → ℂ := fun z u => ∑ k ∈ Finset.range (N + 1), (Pk f k).eval z * (-1) ^ k * u ^ (N - k)
  have hc : Continuous (fun p : ℂ × ℂ => q p.1 p.2) := by
    apply continuous_finset_sum _ (fun k _ => ?_)
    exact (((Pk f k).continuous.comp continuous_fst).mul continuous_const).mul
      (continuous_snd.pow _)
  have hd : ∀ w, Differentiable ℂ (fun z => q z w) := by
    intro w
    apply Differentiable.fun_sum (fun k _ => ?_)
    exact ((Pk f k).differentiable.mul (differentiable_const _)).mul (differentiable_const _)
  obtain ⟨z, u, hz, hu, hq⟩ := hurwitz_app q hc hd z0 hz0 (C ((-1 : ℂ) ^ N) * Pk f N)
    (mul_ne_zero (by simp) (Pk_ne f N hdeg N le_rfl))
    (by
      intro z
      simp only [q, eval_mul, eval_C]
      rw [Finset.sum_eq_single N]
      · simp; ring
      · intro k hk hkN
        have : N - k ≠ 0 := by simp at hk; omega
        simp [zero_pow this]
      · simp)
    (by simp [hroot])
  apply stab' f N hstab z (-1 / u) hz (im_neg_inv u hu)
  have hune : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have : q z u = u ^ N * ∑ k ∈ Finset.range (N + 1), (Pk f k).eval z * (-1 / u) ^ k := by
    simp only [q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp at hk
    rw [show u ^ N = u ^ (N - k) * u ^ k by rw [← pow_add]; congr 1; omega]
    rw [div_pow]
    field_simp
  rw [this] at hq
  exact (mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ hune)

noncomputable def G (z : ℂ) : ℂ[X] := ∑ k ∈ Finset.range (N + 1), C ((Pk f k).eval z) * X ^ k

theorem G_eval (z w : ℂ) : (G f N z).eval w = ∑ k ∈ Finset.range (N + 1), (Pk f k).eval z * w ^ k := by
  simp [G, eval_finset_sum]

theorem G_coeff (z : ℂ) : (G f N z).coeff N = (Pk f N).eval z := by
  simp [G, finset_sum_coeff, coeff_C_mul, coeff_X_pow]

theorem G_iter_eval (j : ℕ) (z w : ℂ) : (derivative^[j] (G f N z)).eval w =
    ∑ k ∈ Finset.range (N + 1), (Pk f k).eval z * (k.descFactorial j : ℂ) * w ^ (k - j) := by
  simp only [G, iterate_derivative_sum, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_smul,
    eval_finset_sum, eval_mul, eval_C, eval_smul, eval_X_pow, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_eq_mul, mul_assoc]

include hdeg hstab in
theorem G_iter_UF (j : ℕ) (hj : j ≤ N) (z : ℂ) (hz : 0 < z.im) : UF (derivative^[j] (G f N z)) := by
  apply gl_iter
  · intro w hw
    rw [G_eval]
    exact stab' f N hstab z w hz hw
  · intro h
    have := congrArg (fun p => p.coeff (N - j)) h
    simp only [coeff_iterate_derivative, coeff_zero] at this
    rw [show N - j + j = N by omega, G_coeff] at this
    rw [nsmul_eq_mul] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · have : N.descFactorial j ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
      exact this (by exact_mod_cast h1)
    · exact top_noroot f N hdeg hstab z hz h1

include hdeg hstab in
theorem all_noroot (j : ℕ) (hj : j ≤ N) (z0 : ℂ) (hz0 : 0 < z0.im) : (Pk f j).eval z0 ≠ 0 := by
  intro hroot
  let q : ℂ → ℂ → ℂ := fun z w =>
    ∑ k ∈ Finset.range (N + 1), (Pk f k).eval z * (k.descFactorial j : ℂ) * w ^ (k - j)
  have hc : Continuous (fun p : ℂ × ℂ => q p.1 p.2) := by
    apply continuous_finset_sum _ (fun k _ => ?_)
    exact (((Pk f k).continuous.comp continuous_fst).mul continuous_const).mul
      (continuous_snd.pow _)
  have hd : ∀ w, Differentiable ℂ (fun z => q z w) := by
    intro w
    apply Differentiable.fun_sum (fun k _ => ?_)
    exact ((Pk f k).differentiable.mul (differentiable_const _)).mul (differentiable_const _)
  obtain ⟨z, w, hz, hw, hq⟩ := hurwitz_app q hc hd z0 hz0 (C ((j.factorial : ℂ)) * Pk f j)
    (mul_ne_zero (by simp [Nat.factorial_ne_zero]) (Pk_ne f N hdeg j hj))
    (by
      intro z
      simp only [q, eval_mul, eval_C]
      rw [Finset.sum_eq_single j]
      · simp [Nat.descFactorial_self]; ring
      · intro k hk hkj
        rcases lt_or_gt_of_ne hkj with h | h
        · have : k.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h
          simp [this]
        · have : k - j ≠ 0 := by omega
          simp [zero_pow this]
      · intro h; simp at h; omega)
    (by simp [hroot])
  apply G_iter_UF f N hdeg hstab j hj z hz w hw
  rw [G_iter_eval]
  exact hq

include hdeg hstab in
theorem partA (j : ℕ) (hj : j ≤ N) : (f j).Splits := by
  apply splits_of_noUHP _ (f j) rfl
  intro z hz
  rw [eval₂_eq_eval_map]
  exact all_noroot f N hdeg hstab j hj z hz

theorem G_coeff' (z : ℂ) (k : ℕ) (hk : k ≤ N) : (G f N z).coeff k = (Pk f k).eval z := by
  simp [G, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  intro h; omega

theorem G_natDegree (z : ℂ) : (G f N z).natDegree ≤ N := by
  unfold G
  apply natDegree_sum_le_of_forall_le
  intro k hk
  simp at hk
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le k).trans (by omega))

include hdeg hstab in
theorem ratio_im (j : ℕ) (hj : j < N) (z : ℂ) (hz : 0 < z.im) :
    ((Pk f (j + 1)).eval z / (Pk f j).eval z).im ≤ 0 := by
  set P := derivative^[j] (G f N z)
  have hUF := G_iter_UF f N hdeg hstab j hj.le z hz
  have hc0 : P.coeff 0 = (j.factorial : ℂ) * (Pk f j).eval z := by
    simp only [P, coeff_iterate_derivative, zero_add, nsmul_eq_mul, Nat.descFactorial_self]
    rw [G_coeff' f N z j hj.le]
  have hc1 : P.coeff 1 = ((j + 1).factorial : ℂ) * (Pk f (j + 1)).eval z := by
    simp only [P, coeff_iterate_derivative, nsmul_eq_mul]
    rw [add_comm 1 j, G_coeff' f N z (j + 1) hj]
    congr 2
    have := Nat.factorial_mul_descFactorial (n := j + 1) (k := j) (by omega)
    rw [show j + 1 - j = 1 by omega] at this; simpa using this
  have hEj := all_noroot f N hdeg hstab j hj.le z hz
  have hdegP : P.natDegree ≤ (N - j - 1) + 1 := by
    have h1 : P.natDegree ≤ (G f N z).natDegree - j := natDegree_iterate_derivative _ _
    have := G_natDegree f N z
    omega
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [hc0]; exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero j) hEj
  have key := low2 P hUF (N - j - 1) hdegP hP0
  by_contra hcon
  push Not at hcon
  set c : ℝ := ((j + 1).factorial : ℝ) / ((N - j - 1 + 1 : ℕ) * (j.factorial : ℝ))
  have hcpos : 0 < c := by
    apply div_pos (by exact_mod_cast Nat.factorial_pos _)
    apply mul_pos (by exact_mod_cast Nat.succ_pos _) (by exact_mod_cast Nat.factorial_pos _)
  apply key ((c : ℂ) * ((Pk f (j + 1)).eval z / (Pk f j).eval z)) (by
    rw [Complex.im_ofReal_mul]; exact mul_pos hcpos hcon)
  rw [hc0, hc1]
  have hjf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hN : ((N - j - 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N - j - 1)
  simp only [c]
  push_cast
  field_simp
  ring

theorem ordered (p : ℝ[X]) (hp : p.Splits) (n : ℕ) (hn : p.natDegree = n) :
    ∃ r : Fin n → ℝ, OMA.S_mo_249290.HasOrderedRoots p r := by
  subst hn
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.mp hp
  set l := p.roots.sort (· ≤ ·) with hldef
  have hl : l.length = p.natDegree := by rw [hldef, Multiset.length_sort, hcard]
  refine ⟨fun i => l[i.1]'(by rw [hl]; exact i.2), ?_, ?_⟩
  · intro a b hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · have := (Multiset.pairwise_sort p.roots (· ≤ ·)).rel_get_of_lt
        (a := ⟨a.1, by rw [hl]; exact a.2⟩) (b := ⟨b.1, by rw [hl]; exact b.2⟩) h
      simpa using this
  · conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
    congr 1
    have hroots : p.roots = (l : Multiset ℝ) := (Multiset.sort_eq _ _).symm
    rw [hroots, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [hl]
    · intro n h1 h2; simp

end main

end OMA.P249290

open OMA.P249290 in
theorem OMA.solution : type_of% @OMA.S_mo_249290.main := by
  intro f N hdeg hstab
  refine ⟨fun j hj => partA f N hdeg hstab j hj, ?_⟩
  intro j hj
  obtain ⟨r, hr⟩ := ordered (f j) (partA f N hdeg hstab j hj.le) j (hdeg j hj.le).2
  obtain ⟨s, hs⟩ := ordered (f (j + 1)) (partA f N hdeg hstab (j + 1) hj) (j + 1) (hdeg (j + 1) hj).2
  refine ⟨r, s, hr, hs, ?_⟩
  have hl1 : (f j).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hdeg j hj.le).1
  have hl2 : (f (j + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hdeg (j + 1) hj).1
  apply core r s hr.1 hs.1 ((f (j + 1)).leadingCoeff / (f j).leadingCoeff) (div_ne_zero hl2 hl1)
  intro z hz
  have h := ratio_im f N hdeg hstab j hj z hz
  have e1 : (Pk f j).eval z = ((f j).leadingCoeff : ℂ) * ∏ i, (z - r i) := by
    unfold Pk; conv_lhs => rw [hr.2]
    simp [Polynomial.map_prod, eval_prod]
  have e2 : (Pk f (j + 1)).eval z = ((f (j + 1)).leadingCoeff : ℂ) * ∏ i, (z - s i) := by
    unfold Pk; conv_lhs => rw [hs.2]
    simp [Polynomial.map_prod, eval_prod]
  rw [e1, e2] at h
  have hne : ∀ t : ℝ, z - t ≠ 0 := by
    intro t h; have := congrArg Complex.im h; simp at this; linarith
  have hpr : ∏ i, (z - r i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hne _)
  have hl1' : ((f j).leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast hl1
  convert h using 2
  push_cast
  field_simp
