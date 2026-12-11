import OMAStatements.S_mo_508600

namespace OMA.Mo508600Proof

open Set

private theorem runningBound {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (h₀ : 0 ≤ f 0) :
    ∃ b : ℝ → ℝ, Continuous b ∧ Monotone b ∧ (∀ t, 0 ≤ b t) ∧
      S_mo_508600.TailConstant T b ∧ (∀ t ∈ Icc 0 T, f t ≤ b t) ∧ b 0 = f 0 := by
  let c (t : ℝ) := min T (max 0 t)
  have hc₀ (t : ℝ) : 0 ≤ c t := le_min hT (le_max_left _ _)
  have hcT (t : ℝ) : c t ≤ T := min_le_left _ _
  have hc : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  have hcm : Monotone c := monotone_const.min (monotone_const.max monotone_id)
  have hfix {t : ℝ} (ht : t ∈ Icc 0 T) : c t = t := by
    dsimp [c]
    rw [max_eq_right ht.1, min_eq_right ht.2]
  let b (t : ℝ) := sSup (f '' Icc 0 (c t))
  have hset (t : ℝ) :
      (fun u => f (min (c t) (c u))) '' Icc 0 T = f '' Icc 0 (c t) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨min (c t) (c u), ⟨le_min (hc₀ t) (hc₀ u), min_le_left _ _⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans (hcT t)⟩
      exact ⟨u, huT, by simp only [hfix huT, min_eq_right hu.2]⟩
  have hcont : Continuous b := by
    have hg : Continuous (fun p : ℝ × ℝ => f (min (c p.1) (c p.2))) :=
      hf.comp_continuous ((hc.comp continuous_fst).min (hc.comp continuous_snd))
        (fun p => ⟨le_min (hc₀ p.1) (hc₀ p.2), (min_le_left _ _).trans (hcT p.1)⟩)
    have h := (isCompact_Icc (a := (0 : ℝ)) (b := T)).continuous_sSup
      (f := fun t u => f (min (c t) (c u))) hg
    simpa only [hset] using h
  have hbd (t : ℝ) : BddAbove (f '' Icc 0 (c t)) :=
    (isCompact_Icc.image_of_continuousOn
      (hf.mono (fun _ hx => ⟨hx.1, hx.2.trans (hcT t)⟩))).bddAbove
  have hmem {t u : ℝ} (hu : u ∈ Icc 0 (c t)) : f u ≤ b t :=
    le_csSup (hbd t) ⟨u, hu, rfl⟩
  refine ⟨b, hcont, ?_, fun t => h₀.trans (hmem (t := t) ⟨le_rfl, hc₀ t⟩),
    ?_, fun t ht => hmem (t := t) ⟨ht.1, (hfix ht).ge⟩, ?_⟩
  · intro x y hxy
    exact csSup_le_csSup (hbd y) ⟨f 0, ⟨0, ⟨le_rfl, hc₀ x⟩, rfl⟩⟩
      (image_mono (fun _ hx => ⟨hx.1, hx.2.trans (hcm hxy)⟩))
  · intro t ht
    have ht₀ : 0 ≤ t := hT.trans ht
    have hct : c t = T := by
      dsimp [c]
      rw [max_eq_right ht₀, min_eq_left ht]
    change sSup (f '' Icc 0 (c t)) = sSup (f '' Icc 0 (c T))
    rw [hct, hfix ⟨hT, le_rfl⟩]
  · change sSup (f '' Icc 0 (c 0)) = f 0
    rw [hfix ⟨le_rfl, hT⟩, Icc_self, image_singleton, csSup_singleton]

end OMA.Mo508600Proof

open MeasureTheory Set OMA.S_mo_508600

theorem OMA.solution : type_of% @OMA.S_mo_508600.main := by
  intro Ω _ μ z T δ hT hδ hz hp hb hc
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hle : z 0 ≤ᵐ[μ] peak z δ 0 := by
    filter_upwards [hb 0 ht₀] with w hw
    exact le_csSup hw ⟨0, ⟨le_rfl, le_add_of_nonneg_right hδ⟩, rfl⟩
  have h₀ : 0 ≤ excess μ z δ 0 :=
    sub_nonneg.mpr (integral_mono_ae (hz 0 ht₀) (hp 0 ht₀) hle)
  have heq : excess μ z δ 0 = 0 ↔ z 0 =ᵐ[μ] peak z δ 0 := by
    rw [excess, sub_eq_zero, eq_comm]
    exact integral_eq_iff_of_ae_le (hz 0 ht₀) (hp 0 ht₀) hle
  obtain ⟨b, hbc, hbm, hbn, hbt, hbb, hb₀⟩ :=
    OMA.Mo508600Proof.runningBound hT hc h₀
  refine ⟨⟨b, hbc, hbm, hbn, hbt, hbb, ?_⟩, ?_⟩
  · rw [hb₀]
    exact heq
  · intro a b ha hb hab
    have hi := hab 0 ht₀
    rw [ha, hb, one_mul, add_zero] at hi
    exact heq.mp (le_antisymm (sub_nonpos.mpr hi) h₀)
