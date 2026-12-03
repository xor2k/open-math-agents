import OMAStatements.S_arxiv_2502_17616
import Mathlib

open OMA.S_arxiv_2502_17616

lemma mem_preimage_of_between {γ : ℝ → ℂ}
    (hCont : ContinuousOn γ (Set.Icc 0 1))
    (hInj : Set.InjOn γ (Set.Icc 0 1))
    {A : Set ℂ} (hA_conn : IsPreconnected A)
    (hA_sub : A ⊆ γ '' Set.Icc 0 1)
    {t₁ t₂ t : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 ∧ γ t₁ ∈ A)
    (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1 ∧ γ t₂ ∈ A)
    (h1 : t₁ < t) (h2 : t < t₂) :
    γ t ∈ A := by
  by_contra htA
  have ht0 : 0 ≤ t := le_trans ht₁.1.1 (le_of_lt h1)
  have ht1 : t ≤ 1 := le_trans (le_of_lt h2) ht₂.1.2
  let I₁ : Set ℝ := Set.Icc 0 t
  let I₂ : Set ℝ := Set.Icc t 1
  have hI₁_sub : I₁ ⊆ Set.Icc 0 1 := fun s hs => ⟨hs.1, le_trans hs.2 ht1⟩
  have hI₂_sub : I₂ ⊆ Set.Icc 0 1 := fun s hs => ⟨le_trans ht0 hs.1, hs.2⟩
  have hI₁_comp : IsCompact I₁ := isCompact_Icc
  have hI₂_comp : IsCompact I₂ := isCompact_Icc
  let C₁ : Set ℂ := γ '' I₁
  let C₂ : Set ℂ := γ '' I₂
  have hC₁_closed : IsClosed C₁ :=
    (hI₁_comp.image_of_continuousOn (hCont.mono hI₁_sub)).isClosed
  have hC₂_closed : IsClosed C₂ :=
    (hI₂_comp.image_of_continuousOn (hCont.mono hI₂_sub)).isClosed
  have hDisj : ∀ w, w ∈ A → w ∈ C₁ → w ∈ C₂ → False := by
    intro w hwA hw1 hw2
    rcases hw1 with ⟨s₁, hs₁, rfl⟩
    rcases hw2 with ⟨s₂, hs₂, hs_eq⟩
    have hs12 : s₁ = s₂ := hInj (hI₁_sub hs₁) (hI₂_sub hs₂) hs_eq.symm
    have hle1 : s₁ ≤ t := hs₁.2
    have hle2 : t ≤ s₂ := hs₂.1
    have hst : s₁ = t := by linarith
    rw [hst] at hwA
    exact htA hwA
  have hSubU : A ⊆ C₁ ∪ C₂ := by
    intro w hwA
    obtain ⟨s, hs, rfl⟩ := hA_sub hwA
    rcases le_total s t with hst | hts
    · exact Or.inl ⟨s, ⟨hs.1, hst⟩, rfl⟩
    · exact Or.inr ⟨s, ⟨hts, hs.2⟩, rfl⟩
  have hCover : A ⊆ C₂ᶜ ∪ C₁ᶜ := by
    intro w hwA
    by_cases hw2 : w ∈ C₂
    · exact Or.inr (fun hw1 => hDisj w hwA hw1 hw2)
    · exact Or.inl hw2
  have hNE1 : (A ∩ C₂ᶜ).Nonempty := by
    have hmem1 : γ t₁ ∈ C₁ := ⟨t₁, ⟨ht₁.1.1, le_of_lt h1⟩, rfl⟩
    exact ⟨γ t₁, ht₁.2, fun hw2 => hDisj (γ t₁) ht₁.2 hmem1 hw2⟩
  have hNE2 : (A ∩ C₁ᶜ).Nonempty := by
    have hmem2 : γ t₂ ∈ C₂ := ⟨t₂, ⟨le_of_lt h2, ht₂.1.2⟩, rfl⟩
    exact ⟨γ t₂, ht₂.2, fun hw1 => hDisj (γ t₂) ht₂.2 hw1 hmem2⟩
  have hInter : (A ∩ (C₂ᶜ ∩ C₁ᶜ)).Nonempty := by
    apply hA_conn
    · exact hC₂_closed.isOpen_compl
    · exact hC₁_closed.isOpen_compl
    · exact hCover
    · exact hNE1
    · exact hNE2
  obtain ⟨w, hwA, hw2c, hw1c⟩ := hInter
  rcases hSubU hwA with hw1 | hw2
  · exact hw1c hw1
  · exact hw2c hw2

lemma ball_subset_of_uniformization (K : Set ℂ) (a : ℂ) (ha : a ∈ K)
    (f : ℂ → ℂ) (hf : IsUniformization K a f) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ K := by
  obtain ⟨hBij, _, hCont, _, _⟩ := hf
  have hComp : IsCompact ((fun z => ‖f z‖) '' Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (continuous_norm.comp_continuousOn hCont)
  obtain ⟨R, hR⟩ := hComp.bddAbove
  rw [mem_upperBounds] at hR
  let M : ℝ := max R 1 + 1
  have h1_le : (1 : ℝ) ≤ max R 1 := le_max_right R 1
  have hR_le : R ≤ max R 1 := le_max_left R 1
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hRM : R < M := by dsimp [M]; linarith
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  refine ⟨1 / M, by positivity, ?_⟩
  intro z hz_ball
  by_contra hzK
  rw [Metric.mem_ball, dist_eq_norm] at hz_ball
  have hza : z ≠ a := by
    rintro rfl
    exact hzK ha
  have hsub_ne : z - a ≠ 0 := sub_ne_zero.mpr hza
  have hmem_img : (z - a)⁻¹ ∈ insert (0 : ℂ) ((fun w : ℂ => (w - a)⁻¹) '' Kᶜ) :=
    Set.mem_insert_of_mem 0 ⟨z, hzK, rfl⟩
  obtain ⟨ζ, hζ_disk, hζ_eq⟩ := hBij.surjOn hmem_img
  have hζ_closed : ζ ∈ Metric.closedBall (0 : ℂ) 1 :=
    Metric.ball_subset_closedBall hζ_disk
  have hnorm_f : ‖f ζ‖ ≤ R := hR ‖f ζ‖ ⟨ζ, hζ_closed, rfl⟩
  have hnorm_inv : ‖(z - a)⁻¹‖ ≤ R := by
    rw [← hζ_eq]
    exact hnorm_f
  have hw1 : (z - a) * (z - a)⁻¹ = 1 := by field_simp
  have hnorm1 : ‖z - a‖ * ‖(z - a)⁻¹‖ = 1 := by
    rw [← norm_mul, hw1, norm_one]
  have hrM : (1 / M) * M = 1 := by field_simp
  have hlt1 : ‖z - a‖ * M < 1 := by
    have h := mul_lt_mul_of_pos_right hz_ball hM_pos
    rw [hrM] at h
    exact h
  have hle1 : 1 ≤ ‖z - a‖ * M := by
    have h := mul_le_mul_of_nonneg_left
      (le_of_lt (lt_of_le_of_lt hnorm_inv hRM)) (norm_nonneg (z - a))
    rw [hnorm1] at h
    exact h
  linarith

lemma not_ball_subset_smoothJordanArc (K : Set ℂ) (hK : IsSmoothJordanArc K)
    (a : ℂ) (r : ℝ) (hr : 0 < r) (hSub : Metric.ball a r ⊆ K) : False := by
  obtain ⟨γ, α, C, _, _, _, hInj, hImg, hDiff, _, _⟩ := hK
  have hCont : ContinuousOn γ (Set.Icc 0 1) := hDiff.continuousOn
  let c : ℝ := r / 3
  have hc : 0 < c := by dsimp [c]; linarith
  let φ₁ : ℝ → ℂ := fun s => a + ((s * c : ℝ) : ℂ) + ((c * (1 - s ^ 2) : ℝ) : ℂ) * Complex.I
  let φ₂ : ℝ → ℂ := fun s => a + ((s * c : ℝ) : ℂ) - ((c * (1 - s ^ 2) : ℝ) : ℂ) * Complex.I
  have hcont_re : Continuous (fun s : ℝ => ((s * c : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)
  have hcont_im : Continuous (fun s : ℝ => ((c * (1 - s ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub (continuous_pow 2)))
  have hφ₁_cont : Continuous φ₁ :=
    (continuous_const.add hcont_re).add (hcont_im.mul continuous_const)
  have hφ₂_cont : Continuous φ₂ :=
    (continuous_const.add hcont_re).sub (hcont_im.mul continuous_const)
  let S : Set ℝ := Set.Icc (-1 : ℝ) 1
  let A₁ : Set ℂ := φ₁ '' S
  let A₂ : Set ℂ := φ₂ '' S
  have hA₁_conn : IsPreconnected A₁ := isPreconnected_Icc.image φ₁ hφ₁_cont.continuousOn
  have hA₂_conn : IsPreconnected A₂ := isPreconnected_Icc.image φ₂ hφ₂_cont.continuousOn
  have hBound : ∀ s ∈ S, |s * c| + |c * (1 - s ^ 2)| < r := by
    intro s hs
    have hs1 : 0 ≤ 1 + s := by have := hs.1; linarith
    have hs2 : 0 ≤ 1 - s := by have := hs.2; linarith
    have hs_sq_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
    have hs_sq_le : 0 ≤ 1 - s ^ 2 := by
      have h3 : 0 ≤ (1 + s) * (1 - s) := mul_nonneg hs1 hs2
      linarith [show (1 + s) * (1 - s) = 1 - s ^ 2 by ring]
    have habs1 : |s * c| ≤ c := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h := mul_nonneg hs1 (le_of_lt hc)
        linarith [show (1 + s) * c = c + s * c by ring]
      · have h := mul_nonneg hs2 (le_of_lt hc)
        linarith [show (1 - s) * c = c - s * c by ring]
    have habs2 : |c * (1 - s ^ 2)| ≤ c := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h := mul_nonneg (le_of_lt hc) hs_sq_le
        linarith
      · have h := mul_nonneg (le_of_lt hc) hs_sq_nonneg
        linarith [show c * s ^ 2 = c - c * (1 - s ^ 2) by ring]
    have hcr : c + c < r := by dsimp [c]; linarith
    linarith
  have hA₁_sub : A₁ ⊆ γ '' Set.Icc 0 1 := by
    rintro w ⟨s, hs, rfl⟩
    rw [hImg]
    apply hSub
    rw [Metric.mem_ball, dist_eq_norm]
    have hn1 : ‖((s * c : ℝ) : ℂ)‖ = |s * c| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hn2 : ‖((c * (1 - s ^ 2) : ℝ) : ℂ) * Complex.I‖ = |c * (1 - s ^ 2)| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    calc ‖φ₁ s - a‖
        = ‖((s * c : ℝ) : ℂ) + ((c * (1 - s ^ 2) : ℝ) : ℂ) * Complex.I‖ := by
          congr 1; dsimp [φ₁]; ring
      _ ≤ ‖((s * c : ℝ) : ℂ)‖ + ‖((c * (1 - s ^ 2) : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = |s * c| + |c * (1 - s ^ 2)| := by rw [hn1, hn2]
      _ < r := hBound s hs
  have hA₂_sub : A₂ ⊆ γ '' Set.Icc 0 1 := by
    rintro w ⟨s, hs, rfl⟩
    rw [hImg]
    apply hSub
    rw [Metric.mem_ball, dist_eq_norm]
    have hn1 : ‖((s * c : ℝ) : ℂ)‖ = |s * c| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hn2 : ‖((c * (1 - s ^ 2) : ℝ) : ℂ) * Complex.I‖ = |c * (1 - s ^ 2)| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    calc ‖φ₂ s - a‖
        = ‖((s * c : ℝ) : ℂ) - ((c * (1 - s ^ 2) : ℝ) : ℂ) * Complex.I‖ := by
          congr 1; dsimp [φ₂]; ring
      _ ≤ ‖((s * c : ℝ) : ℂ)‖ + ‖((c * (1 - s ^ 2) : ℝ) : ℂ) * Complex.I‖ :=
          norm_sub_le _ _
      _ = |s * c| + |c * (1 - s ^ 2)| := by rw [hn1, hn2]
      _ < r := hBound s hs
  let p : ℂ := a + ((-c : ℝ) : ℂ)
  let q : ℂ := a + ((c : ℝ) : ℂ)
  have hm1_mem : (-1 : ℝ) ∈ S := ⟨le_rfl, by norm_num⟩
  have h1_mem : (1 : ℝ) ∈ S := ⟨by norm_num, le_rfl⟩
  have hφ₁_m1 : φ₁ (-1) = p := by dsimp [φ₁, p]; push_cast; ring
  have hφ₂_m1 : φ₂ (-1) = p := by dsimp [φ₂, p]; push_cast; ring
  have hφ₁_1 : φ₁ 1 = q := by dsimp [φ₁, q]; push_cast; ring
  have hφ₂_1 : φ₂ 1 = q := by dsimp [φ₂, q]; push_cast; ring
  have hp_A₁ : p ∈ A₁ := ⟨-1, hm1_mem, hφ₁_m1⟩
  have hp_A₂ : p ∈ A₂ := ⟨-1, hm1_mem, hφ₂_m1⟩
  have hq_A₁ : q ∈ A₁ := ⟨1, h1_mem, hφ₁_1⟩
  have hq_A₂ : q ∈ A₂ := ⟨1, h1_mem, hφ₂_1⟩
  have hpq : p ≠ q := by
    intro h
    have hre := congr_arg Complex.re h
    dsimp only [p, q] at hre
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith
  obtain ⟨tp, htp_mem, htp_eq⟩ := hA₁_sub hp_A₁
  obtain ⟨tq, htq_mem, htq_eq⟩ := hA₁_sub hq_A₁
  have htp_ne_tq : tp ≠ tq := by
    intro h
    apply hpq
    rw [← htp_eq, ← htq_eq, h]
  let tm : ℝ := (tp + tq) / 2
  have htm_mem : tm ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have := htp_mem.1; have := htq_mem.1; dsimp [tm]; linarith
    · have := htp_mem.2; have := htq_mem.2; dsimp [tm]; linarith
  have htp_A₁ : γ tp ∈ A₁ := by rw [htp_eq]; exact hp_A₁
  have htp_A₂ : γ tp ∈ A₂ := by rw [htp_eq]; exact hp_A₂
  have htq_A₁ : γ tq ∈ A₁ := by rw [htq_eq]; exact hq_A₁
  have htq_A₂ : γ tq ∈ A₂ := by rw [htq_eq]; exact hq_A₂
  have htm_A₁ : γ tm ∈ A₁ := by
    rcases lt_or_gt_of_ne htp_ne_tq with hlt | hgt
    · exact mem_preimage_of_between hCont hInj hA₁_conn hA₁_sub
        ⟨htp_mem, htp_A₁⟩ ⟨htq_mem, htq_A₁⟩ (by dsimp [tm]; linarith) (by dsimp [tm]; linarith)
    · exact mem_preimage_of_between hCont hInj hA₁_conn hA₁_sub
        ⟨htq_mem, htq_A₁⟩ ⟨htp_mem, htp_A₁⟩ (by dsimp [tm]; linarith) (by dsimp [tm]; linarith)
  have htm_A₂ : γ tm ∈ A₂ := by
    rcases lt_or_gt_of_ne htp_ne_tq with hlt | hgt
    · exact mem_preimage_of_between hCont hInj hA₂_conn hA₂_sub
        ⟨htp_mem, htp_A₂⟩ ⟨htq_mem, htq_A₂⟩ (by dsimp [tm]; linarith) (by dsimp [tm]; linarith)
    · exact mem_preimage_of_between hCont hInj hA₂_conn hA₂_sub
        ⟨htq_mem, htq_A₂⟩ ⟨htp_mem, htp_A₂⟩ (by dsimp [tm]; linarith) (by dsimp [tm]; linarith)
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := htm_A₁
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := htm_A₂
  have hφ_eq : φ₁ s₁ = φ₂ s₂ := hs₁_eq.trans hs₂_eq.symm
  have him := congr_arg Complex.im hφ_eq
  dsimp only [φ₁, φ₂] at him
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  have hs₁_sq : s₁ ^ 2 ≤ 1 := by
    have h1 : 0 ≤ 1 + s₁ := by have := hs₁.1; linarith
    have h2 : 0 ≤ 1 - s₁ := by have := hs₁.2; linarith
    have h3 : 0 ≤ (1 + s₁) * (1 - s₁) := mul_nonneg h1 h2
    linarith [show (1 + s₁) * (1 - s₁) = 1 - s₁ ^ 2 by ring]
  have hs₂_sq : s₂ ^ 2 ≤ 1 := by
    have h1 : 0 ≤ 1 + s₂ := by have := hs₂.1; linarith
    have h2 : 0 ≤ 1 - s₂ := by have := hs₂.2; linarith
    have h3 : 0 ≤ (1 + s₂) * (1 - s₂) := mul_nonneg h1 h2
    linarith [show (1 + s₂) * (1 - s₂) = 1 - s₂ ^ 2 by ring]
  have h_nn1 : 0 ≤ c * (1 - s₁ ^ 2) := mul_nonneg (le_of_lt hc) (by linarith)
  have h_nn2 : 0 ≤ c * (1 - s₂ ^ 2) := mul_nonneg (le_of_lt hc) (by linarith)
  have h_prod_zero : c * (1 - s₁ ^ 2) = 0 := by linarith
  have hs₁_sq_eq : s₁ ^ 2 = 1 := by
    rcases mul_eq_zero.mp h_prod_zero with hc0 | h0
    · linarith
    · linarith
  have hfac : (s₁ + 1) * (s₁ - 1) = 0 := by
    calc (s₁ + 1) * (s₁ - 1) = s₁ ^ 2 - 1 := by ring
      _ = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hs_m1 | hs_1
  · have hs_eq : s₁ = -1 := by linarith
    have hγ_eq : γ tm = γ tp := by
      rw [← hs₁_eq, hs_eq, hφ₁_m1, ← htp_eq]
    have htm_eq : tm = tp := hInj htm_mem htp_mem hγ_eq
    apply htp_ne_tq
    dsimp [tm] at htm_eq
    linarith
  · have hs_eq : s₁ = 1 := by linarith
    have hγ_eq : γ tm = γ tq := by
      rw [← hs₁_eq, hs_eq, hφ₁_1, ← htq_eq]
    have htm_eq : tm = tq := hInj htm_mem htq_mem hγ_eq
    apply htp_ne_tq
    dsimp [tm] at htm_eq
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_17616.main := by
  intro K hK a ha f hf
  obtain ⟨r, hr, hSub⟩ := ball_subset_of_uniformization K a ha f hf
  exact False.elim (not_ball_subset_smoothJordanArc K hK a r hr hSub)
