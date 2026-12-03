import OMAStatements.S_mo_19025
import Mathlib

private def f_map : C(ℝ, Set.Ici (0 : ℝ)) :=
  ⟨fun x => ⟨|x|, abs_nonneg x⟩, continuous_abs.subtype_mk _⟩

private noncomputable def g_map : C(Set.Ici (0 : ℝ), ℝ) :=
  ⟨fun y => y.1 * Real.cos y.1,
    continuous_subtype_val.mul (Real.continuous_cos.comp continuous_subtype_val)⟩

private lemma f_map_surjective : Function.Surjective f_map := by
  intro y
  refine ⟨y.1, Subtype.ext ?_⟩
  exact abs_of_nonneg y.2

private lemma g_map_surjective : Function.Surjective g_map := by
  intro r
  obtain ⟨k, hk⟩ := exists_nat_gt (|r| / (2 * Real.pi))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_mul : |r| < (2 * (k : ℝ)) * Real.pi := by
    rw [div_lt_iff₀ hpi] at hk
    linarith
  let a : ℝ := (2 * (k : ℝ)) * Real.pi
  let b : ℝ := (2 * (k : ℝ) + 1) * Real.pi
  have ha_nonneg : 0 ≤ a := by positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    nlinarith [Real.pi_pos]
  have hga : a * Real.cos a = a := by
    have hcos : Real.cos a = 1 := by
      have : a = (k : ℝ) * (2 * Real.pi) := by dsimp [a]; ring
      rw [this, Real.cos_nat_mul_two_pi]
    rw [hcos, mul_one]
  have hgb : b * Real.cos b = -b := by
    have hcos : Real.cos b = -1 := by
      have : b = (k : ℝ) * (2 * Real.pi) + Real.pi := by dsimp [b]; ring
      rw [this, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
    rw [hcos, mul_neg_one]
  have hr_mem : r ∈ Set.Icc (b * Real.cos b) (a * Real.cos a) := by
    rw [hgb, hga]
    have h1 : -a ≤ r := neg_le_of_abs_le (le_of_lt hk_mul)
    have h2 : r ≤ a := le_of_abs_le (le_of_lt hk_mul)
    exact ⟨by linarith, h2⟩
  have hcont : ContinuousOn (fun x : ℝ => x * Real.cos x) (Set.Icc a b) :=
    (continuous_id.mul Real.continuous_cos).continuousOn
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hab hcont hr_mem
  exact ⟨⟨x, le_trans ha_nonneg hx_mem.1⟩, hx_eq⟩

private lemma not_homeomorph_real_Ici : ¬ Nonempty (ℝ ≃ₜ Set.Ici (0 : ℝ)) := by
  rintro ⟨h⟩
  let y0 : Set.Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
  let x0 : ℝ := h.symm y0
  let V : Set (Set.Ici (0 : ℝ)) := {y0}ᶜ
  let U : Set ℝ := {x0}ᶜ
  have hV_eq : V = (fun x : ℝ => (⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : Set.Ici (0 : ℝ))) '' Set.Ioi 0 := by
    ext y
    simp only [V, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_Ioi]
    constructor
    · intro hy
      have hy_pos : 0 < y.1 := lt_of_le_of_ne y.2 (fun h0 => hy (Subtype.ext h0.symm))
      exact ⟨y.1, hy_pos, Subtype.ext (max_eq_left y.2)⟩
    · rintro ⟨x, hx, rfl⟩ h0
      have : max x 0 = 0 := congrArg Subtype.val h0
      linarith [le_max_left x 0]
  have hV_pre : IsPreconnected V := by
    rw [hV_eq]
    exact isPreconnected_Ioi.image _
      ((continuous_id.max continuous_const).subtype_mk _).continuousOn
  have h_img : h.symm '' V = U := by
    ext x
    simp only [V, U, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ hx
      exact hy (h.symm.injective hx)
    · intro hx
      refine ⟨h x, ?_, h.symm_apply_apply x⟩
      intro hy
      apply hx
      rw [← h.symm_apply_apply x, hy]
  have hU_pre : IsPreconnected U := by
    rw [← h_img]
    exact hV_pre.image _ h.symm.continuous.continuousOn
  obtain ⟨x, _, hx1, hx2⟩ := hU_pre (Set.Iio x0) (Set.Ioi x0) isOpen_Iio isOpen_Ioi
    (fun x hx => by simpa only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi] using
      lt_or_gt_of_ne (by simpa [U] using hx))
    ⟨x0 - 1, by simp [U], by simp⟩
    ⟨x0 + 1, by simp [U], by simp⟩
  exact absurd (lt_trans hx1 hx2) (lt_irrefl x)

theorem OMA.solution : type_of% @OMA.S_mo_19025.main := by
  refine ⟨ℝ, Set.Ici (0 : ℝ), inferInstance, inferInstance, inferInstance,
    isClosed_Ici.locallyCompactSpace, inferInstance, inferInstance, f_map, g_map, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨fun p => (1 - (p.1 : ℝ)) * g_map (f_map p.2) + (p.1 : ℝ) * p.2, ?_⟩, ?_, ?_⟩⟩
    · exact ((continuous_const.sub continuous_subtype_val).comp continuous_fst |>.mul
          (g_map.continuous.comp (f_map.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
    · intro x; simp
    · intro x; simp
  · refine ⟨⟨⟨fun p => ⟨(1 - (p.1 : ℝ)) * (f_map (g_map p.2)).1 + (p.1 : ℝ) * p.2.1, ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr p.1.2.2) (f_map (g_map p.2)).2)
        (mul_nonneg p.1.2.1 p.2.2)
    · refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub continuous_subtype_val).comp continuous_fst |>.mul
          (continuous_subtype_val.comp (f_map.continuous.comp (g_map.continuous.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
    · intro y; apply Subtype.ext; simp
    · intro y; apply Subtype.ext; simp
  · rintro ⟨N, N', hN, _⟩
    have hgf_surj : Function.Surjective (⇑g_map ∘ ⇑f_map) :=
      g_map_surjective.comp f_map_surjective
    have hrange : Set.range ((⇑g_map ∘ ⇑f_map)^[N]) = Set.univ :=
      (hgf_surj.iterate N).range_eq
    have h1 : g_map (f_map 1) = 1 := hN 1 (hrange ▸ Set.mem_univ 1)
    have h2 : g_map (f_map (-1)) = -1 := hN (-1) (hrange ▸ Set.mem_univ (-1))
    have hfeq : f_map 1 = f_map (-1) := Subtype.ext (by simp [f_map])
    rw [hfeq, h2] at h1
    norm_num at h1
  · rintro ⟨e⟩
    have hgf_surj : Function.Surjective (⇑g_map ∘ ⇑f_map) :=
      g_map_surjective.comp f_map_surjective
    have hfg_surj : Function.Surjective (⇑f_map ∘ ⇑g_map) :=
      f_map_surjective.comp g_map_surjective
    have hcore1 : (⋂ n : ℕ, Set.range ((⇑g_map ∘ ⇑f_map)^[n + 1])) = Set.univ := by
      simp_rw [(hgf_surj.iterate _).range_eq]
      simp
    have hcore2 : (⋂ n : ℕ, Set.range ((⇑f_map ∘ ⇑g_map)^[n + 1])) = Set.univ := by
      simp_rw [(hfg_surj.iterate _).range_eq]
      simp
    have h1 : ℝ ≃ₜ ↥(⋂ n : ℕ, Set.range ((⇑g_map ∘ ⇑f_map)^[n + 1])) :=
      (Homeomorph.Set.univ ℝ).symm.trans (Homeomorph.setCongr hcore1.symm)
    have h2 : ↥(⋂ n : ℕ, Set.range ((⇑f_map ∘ ⇑g_map)^[n + 1])) ≃ₜ Set.Ici (0 : ℝ) :=
      (Homeomorph.setCongr hcore2).trans (Homeomorph.Set.univ (Set.Ici (0 : ℝ)))
    exact not_homeomorph_real_Ici ⟨(h1.trans e).trans h2⟩
