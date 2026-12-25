import OMAStatements.S_mo_298716

/-!
# Proof: localization of the zero dimensional cohomological path integral

Source: https://mathoverflow.net/questions/298716
Credit: @Kay0k1
-/

open MeasureTheory Filter Real Set
open scoped Topology

private lemma sign_const (s : ℝ → ℝ) (hs : Continuous s) (p q : ℝ) (hpq : p ≤ q)
    (h : ∀ x ∈ Icc p q, s x ≠ 0) : SignType.sign (s p) = SignType.sign (s q) := by
  have hp := h p (left_mem_Icc.2 hpq)
  have hq := h q (right_mem_Icc.2 hpq)
  rcases lt_or_gt_of_ne hp with hp' | hp' <;> rcases lt_or_gt_of_ne hq with hq' | hq'
  · rw [sign_neg hp', sign_neg hq']
  · obtain ⟨x, hx, h0⟩ := intermediate_value_Icc hpq hs.continuousOn ⟨hp'.le, hq'.le⟩
    exact absurd h0 (h x hx)
  · obtain ⟨x, hx, h0⟩ := intermediate_value_Icc' hpq hs.continuousOn ⟨hq'.le, hp'.le⟩
    exact absurd h0 (h x hx)
  · rw [sign_pos hp', sign_pos hq']

private lemma cross (s : ℝ → ℝ) (z d : ℝ) (h : HasDerivAt s d z) (h0 : s z = 0) (hd : d ≠ 0) :
    ∀ᶠ x in 𝓝[≠] z, (x < z → SignType.sign (s x) = -SignType.sign d) ∧
      (z < x → SignType.sign (s x) = SignType.sign d) := by
  have ht := hasDerivAt_iff_tendsto_slope.1 h
  have hslope : ∀ᶠ x in 𝓝[≠] z, SignType.sign (slope s z x) = SignType.sign d := by
    rcases lt_or_gt_of_ne hd with hd' | hd'
    · filter_upwards [ht.eventually_lt_const hd'] with x hx
      rw [sign_neg hx, sign_neg hd']
    · filter_upwards [ht.eventually_const_lt hd'] with x hx
      rw [sign_pos hx, sign_pos hd']
  filter_upwards [hslope] with x hx
  have hsx : s x = (x - z) * slope s z x := by
    have := sub_smul_slope s z x
    simp only [smul_eq_mul, vsub_eq_sub, h0, sub_zero] at this
    exact this.symm
  constructor
  · intro hlt
    rw [hsx, sign_mul, hx, sign_neg (sub_neg.2 hlt), neg_one_mul]
  · intro hlt
    rw [hsx, sign_mul, hx, sign_pos (sub_pos.2 hlt), one_mul]

private lemma count (s s' : ℝ → ℝ) (hder : ∀ x, HasDerivAt s (s' x) x)
    (F : Finset ℝ) (hF : ∀ x, s x = 0 ↔ x ∈ F) (hnd : ∀ x ∈ F, s' x ≠ 0)
    (εm : ℝ) (hm : ∀ᶠ x in atBot, ((SignType.sign (s x) : SignType) : ℝ) = εm) :
    ∀ n : ℕ, ∀ b : ℝ, (F.filter (· < b)).card = n → s b ≠ 0 →
      ((SignType.sign (s b) : SignType) : ℝ) - εm
        = 2 * ∑ z ∈ F.filter (· < b), ((SignType.sign (s' z) : SignType) : ℝ) := by
  have hs : Continuous s := continuous_iff_continuousAt.2 fun x => (hder x).continuousAt
  intro n
  induction n with
  | zero =>
    intro b hcard hb
    rw [Finset.card_eq_zero] at hcard
    rw [hcard, Finset.sum_empty, mul_zero, sub_eq_zero]
    obtain ⟨p, hp1, hp2⟩ := (hm.and (eventually_le_atBot b)).exists
    rw [← hp1, sign_const s hs p b hp2]
    intro x hx h0
    have hxF := (hF x).1 h0
    have hlt : x < b := lt_of_le_of_ne hx.2 (fun e => hb (e ▸ h0))
    have : x ∈ F.filter (· < b) := Finset.mem_filter.2 ⟨hxF, hlt⟩
    rw [hcard] at this
    simp at this
  | succ n ih =>
    intro b hcard hb
    set G := F.filter (· < b) with hG
    have hne : G.Nonempty := Finset.card_pos.1 (by omega)
    set z := G.max' hne with hz
    have hzG : z ∈ G := G.max'_mem hne
    obtain ⟨hzF, hzb⟩ := Finset.mem_filter.1 hzG
    have hz0 : s z = 0 := (hF z).2 hzF
    have hc := cross s z (s' z) (hder z) hz0 (hnd z hzF)
    have havoid : ∀ᶠ x in 𝓝[≠] z, x ∉ F.erase z := by
      apply nhdsWithin_le_nhds
      exact (F.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have hboth := hc.and havoid
    -- a point just below z with no other zero in between
    obtain ⟨l, hl, hlsub⟩ : ∃ l < z, Ioo l z ⊆ {x | x ∉ F.erase z ∧
        SignType.sign (s x) = -SignType.sign (s' z)} := by
      have : ∀ᶠ x in 𝓝[<] z, x ∉ F.erase z ∧ SignType.sign (s x) = -SignType.sign (s' z) := by
        have h' := hboth.filter_mono (nhdsWithin_mono z fun x (hx : x < z) => ne_of_lt hx)
        filter_upwards [h', self_mem_nhdsWithin] with x hx hxz
        exact ⟨hx.2, hx.1.1 hxz⟩
      exact mem_nhdsLT_iff_exists_Ioo_subset.1 this
    obtain ⟨a, ha1, ha2⟩ := exists_between hl
    obtain ⟨c, hc1, hc2⟩ : ∃ c, (z < c ∧ c < b) ∧ SignType.sign (s c) = SignType.sign (s' z) := by
      have : ∀ᶠ x in 𝓝[>] z, x < b ∧ SignType.sign (s x) = SignType.sign (s' z) := by
        have h' := hboth.filter_mono (nhdsWithin_mono z fun x (hx : z < x) => ne_of_gt hx)
        filter_upwards [h', self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hzb)] with x hx hxz hxb
        exact ⟨hxb, hx.1.2 hxz⟩
      obtain ⟨c, hc, hcz⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨c, ⟨hcz, hc.1⟩, hc.2⟩
    have hsb : SignType.sign (s b) = SignType.sign (s' z) := by
      rw [← hc2]
      refine (sign_const s hs c b hc1.2.le ?_).symm
      intro x hx h0
      have hxF := (hF x).1 h0
      have hlt : x < b := lt_of_le_of_ne hx.2 (fun e => hb (e ▸ h0))
      have : x ≤ z := G.le_max' x (Finset.mem_filter.2 ⟨hxF, hlt⟩)
      exact absurd (lt_of_lt_of_le hc1.1 hx.1) (not_lt.2 this)
    have hsa := (hlsub ⟨ha1, ha2⟩).2
    have hsa0 : s a ≠ 0 := by
      intro h0
      rw [h0] at hsa
      rcases lt_or_gt_of_ne (hnd z hzF) with h | h
      · rw [sign_neg h, _root_.sign_zero] at hsa
        exact absurd hsa (by decide)
      · rw [sign_pos h, _root_.sign_zero] at hsa
        exact absurd hsa (by decide)
    have hGa : F.filter (· < a) = G.erase z := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, hG]
      constructor
      · rintro ⟨hxF, hxa⟩
        have hxz : x < z := hxa.trans ha2
        exact ⟨hxz.ne, hxF, hxz.trans hzb⟩
      · rintro ⟨hxz, hxF, hxb⟩
        refine ⟨hxF, ?_⟩
        have hle : x ≤ z := G.le_max' x (Finset.mem_filter.2 ⟨hxF, hxb⟩)
        have hlt : x < z := lt_of_le_of_ne hle hxz
        by_contra hax
        push Not at hax
        exact (hlsub ⟨lt_of_lt_of_le ha1 hax, hlt⟩).1 (Finset.mem_erase.2 ⟨hxz, hxF⟩)
    have hIH := ih a (by rw [hGa, Finset.card_erase_of_mem hzG]; omega) hsa0
    rw [hGa, hsa, SignType.coe_neg] at hIH
    rw [hsb, ← Finset.add_sum_erase G _ hzG]
    linear_combination hIH

theorem OMA.solution : type_of% @OMA.S_mo_298716.main := by
  intro s s' hder hcont t ht hint
  have hs : Continuous s := continuous_iff_continuousAt.2 fun x => (hder x).continuousAt
  set g : ℝ → ℝ := fun u => exp (-u ^ 2 / (2 * t)) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hgb : g = fun u => exp (-(1 / (2 * t)) * u ^ 2) := by
    funext u; rw [hg]; congr 1; ring
  have hb : (0 : ℝ) < 1 / (2 * t) := by positivity
  have hgi : Integrable g := by rw [hgb]; exact integrable_exp_neg_mul_sq hb
  set G : ℝ → ℝ := fun y => ∫ u in (0 : ℝ)..y, g u with hG
  have hGd : ∀ y, HasDerivAt G (g y) y := fun y => (hgc.integral_hasStrictDerivAt 0 y).hasDerivAt
  set N : ℝ := sqrt (2 * π * t) with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  have hGtop : Tendsto G atTop (𝓝 (N / 2)) := by
    have h := intervalIntegral_tendsto_integral_Ioi 0 hgi.integrableOn tendsto_id
    have e : ∫ u in Ioi (0 : ℝ), g u = N / 2 := by
      rw [hgb, integral_gaussian_Ioi, hN]
      congr 2
      field_simp
    rw [e] at h
    exact h
  have hGodd : ∀ y, G (-y) = -G y := by
    intro y
    have h1 : ∫ u in (0 : ℝ)..y, g (-u) = ∫ u in (-y)..(-0), g u :=
      intervalIntegral.integral_comp_neg g
    have h2 : (fun u => g (-u)) = g := by funext u; simp [hg]
    rw [h2, neg_zero] at h1
    simp only [hG]
    rw [intervalIntegral.integral_symm, ← h1]
  have hGbot : Tendsto G atBot (𝓝 (-(N / 2))) := by
    have h := (hGtop.comp tendsto_neg_atBot_atTop).neg
    refine h.congr fun y => ?_
    simp only [Function.comp, hGodd, neg_neg]
  have hGs : ∀ (ε : ℝ) (l : Filter ℝ), (ε = 1 ∨ ε = -1) →
      Tendsto (fun x => ε * s x) l atTop → Tendsto (fun x => G (s x)) l (𝓝 (ε * (N / 2))) := by
    intro ε l hε h
    rcases hε with rfl | rfl
    · simp only [one_mul] at h ⊢
      exact hGtop.comp h
    · simp only [neg_one_mul] at h ⊢
      exact hGbot.comp (tendsto_neg_atTop_iff.1 h)
  have hZ : ∀ εm εp : ℝ, (εm = 1 ∨ εm = -1) → (εp = 1 ∨ εp = -1) →
      Tendsto (fun x => εm * s x) atBot atTop → Tendsto (fun x => εp * s x) atTop atTop →
      OMA.S_mo_298716.Z s s' t = (εp - εm) / 2 := by
    intro εm εp h1 h2 hbot htop
    have hi : Integrable (fun x => g (s x) * s' x) := by
      refine hint.congr (Eventually.of_forall fun x => ?_)
      simp only [hg, mul_comm]
    have key := integral_of_hasDerivAt_of_tendsto
      (f := fun x => G (s x)) (f' := fun x => g (s x) * s' x)
      (fun x => (hGd (s x)).comp x (hder x)) hi (hGs εm atBot h1 hbot) (hGs εp atTop h2 htop)
    unfold OMA.S_mo_298716.Z
    rw [integral_div, ← hN]
    have : (∫ x, s' x * exp (-(s x) ^ 2 / (2 * t))) = ∫ x, g (s x) * s' x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hg, mul_comm]
    rw [this, key]
    field_simp
  have up : ∀ l : Filter ℝ, Tendsto s l atTop → Tendsto (fun x => (1 : ℝ) * s x) l atTop := by
    intro l h; simpa using h
  have down : ∀ l : Filter ℝ, Tendsto s l atBot → Tendsto (fun x => (-1 : ℝ) * s x) l atTop := by
    intro l h; simp only [neg_one_mul]; exact tendsto_neg_atBot_atTop.comp h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2
    rw [hZ (-1) 1 (Or.inr rfl) (Or.inl rfl) (down _ h1) (up _ h2)]; norm_num
  · intro h1 h2
    rw [hZ 1 (-1) (Or.inl rfl) (Or.inr rfl) (up _ h1) (down _ h2)]; norm_num
  · intro h1 h2
    rw [hZ 1 1 (Or.inl rfl) (Or.inl rfl) (up _ h1) (up _ h2)]; norm_num
  · intro h1 h2
    rw [hZ (-1) (-1) (Or.inr rfl) (Or.inr rfl) (down _ h1) (down _ h2)]; norm_num
  · intro F hF hnd εm εp h1 h2 hbot htop
    rw [hZ εm εp h1 h2 hbot htop]
    have sg : ∀ (ε : ℝ) (l : Filter ℝ), (ε = 1 ∨ ε = -1) → Tendsto (fun x => ε * s x) l atTop →
        ∀ᶠ x in l, ((SignType.sign (s x) : SignType) : ℝ) = ε := by
      intro ε l hε h
      filter_upwards [h.eventually_gt_atTop 0] with x hx
      rcases hε with rfl | rfl
      · rw [one_mul] at hx
        rw [sign_pos hx, SignType.coe_one]
      · rw [neg_one_mul, neg_pos] at hx
        rw [sign_neg hx, SignType.coe_neg_one]
    obtain ⟨b, ⟨hb1, hb2⟩⟩ := ((sg εp atTop h2 htop).and
      ((eventually_all_finset F).2 fun z _ => eventually_gt_atTop z)).exists
    have hbF : F.filter (· < b) = F := Finset.filter_true_of_mem hb2
    have hb0 : s b ≠ 0 := fun h => lt_irrefl b (hb2 b ((hF b).1 h))
    have := count s s' hder F hF hnd εm (sg εm atBot h1 hbot) _ b rfl hb0
    rw [hbF, hb1] at this
    linear_combination this / 2
