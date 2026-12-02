import OMAStatements.S_mo_343762

/-!
Time reversal, as in Zach Teitler's examples on the Math Stack Exchange version of the
question (https://math.stackexchange.com/q/3386672), gives a value-preserving bijection of
the visits. For a real-valued path whose endpoints are both minima, the intermediate value
theorem gives the required ordered pairs after reversal. Two excursions of different heights
make the order of the visits to zero and to the highest peak distinguish the paths.
-/

namespace OMA.Mo343762

open S_mo_343762
open scoped unitInterval

noncomputable section

private def reversePath (f : C(I, ℝ)) : C(I, ℝ) :=
  ⟨fun t => f (σ t), f.continuous.comp unitInterval.continuous_symm⟩

@[simp] private theorem reversePath_apply (f : C(I, ℝ)) (t : I) :
    reversePath f t = f (σ t) := rfl

@[simp] private theorem reversePath_reversePath (f : C(I, ℝ)) :
    reversePath (reversePath f) = f := by
  ext t
  simp

private theorem regular_reversePath {f : C(I, ℝ)} (hf : RegularPath f) :
    RegularPath (reversePath f) := by
  intro a b hab
  by_cases hv : f (σ b) = f (σ a)
  · obtain ⟨c, hc, hne⟩ := hf (σ b) (σ a) (unitInterval.strictAnti_symm hab)
    refine ⟨σ c, ⟨?_, ?_⟩, ?_⟩
    · simpa using unitInterval.strictAnti_symm.antitone hc.2
    · simpa using unitInterval.strictAnti_symm.antitone hc.1
    · simpa [hv] using hne
  · exact ⟨b, ⟨hab.le, le_rfl⟩, hv⟩

private theorem orderedVisits_reversePath (f : C(I, ℝ))
    (h₀ : ∀ t, f 0 ≤ f t) (h₁ : ∀ t, f 1 ≤ f t) :
    OrderedVisits f (reversePath f) := by
  intro a b hab
  rcases lt_trichotomy (f a) (f b) with h | h | h
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc'
      (show b ≤ (1 : I) from unitInterval.le_one b) f.continuous.continuousOn ⟨h₁ a, h.le⟩
    have hbc : b < c := lt_of_le_of_ne hc.1 (ne_of_apply_ne f (hfc.symm ▸ h.ne.symm))
    exact ⟨σ c, σ b, unitInterval.strictAnti_symm hbc, by simp [hfc], by simp⟩
  · exact ⟨σ b, σ a, unitInterval.strictAnti_symm hab, by simp [h], by simp [h]⟩
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc
      (show (0 : I) ≤ a from unitInterval.nonneg a) f.continuous.continuousOn ⟨h₀ b, h.le⟩
    have hca : c < a := lt_of_le_of_ne hc.2 (ne_of_apply_ne f (hfc.symm ▸ h.ne))
    exact ⟨σ a, σ c, unitInterval.strictAnti_symm hca, by simp, by simp [hfc]⟩

private def excursion (t : ℝ) : ℝ := min (3 * t) (min |t - 1 / 2| (1 - t))

private def outward : C(I, ℝ) :=
  ⟨fun t => excursion t, by unfold excursion; fun_prop⟩

@[simp] private theorem outward_zero : outward 0 = 0 := by
  norm_num [outward, excursion, min_def]

@[simp] private theorem outward_one : outward 1 = 0 := by
  norm_num [outward, excursion, min_def]

private theorem outward_nonneg (t : I) : 0 ≤ outward t :=
  le_min (mul_nonneg (by norm_num) (unitInterval.nonneg t))
    (le_min (abs_nonneg _) (sub_nonneg.mpr (unitInterval.le_one t)))

private theorem excursion_finite (y : ℝ) : {t : ℝ | excursion t = y}.Finite := by
  have hfinite : ({y / 3, y + 1 / 2, 1 / 2 - y, 1 - y} : Set ℝ).Finite := by simp
  refine hfinite.subset ?_
  intro t ht
  change excursion t = y at ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases min_choice (3 * t) (min |t - 1 / 2| (1 - t)) with h | h
  · exact Or.inl (by linarith [show excursion t = 3 * t from h])
  · have hy : min |t - 1 / 2| (1 - t) = y := h.symm.trans ht
    rcases min_choice |t - 1 / 2| (1 - t) with h' | h'
    · have h_abs : |t - 1 / 2| = y := h'.symm.trans hy
      rcases abs_choice (t - 1 / 2) with hsign | hsign
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

private theorem outward_regular : RegularPath outward := by
  intro a b hab
  by_contra! h
  apply Set.Ioo_infinite (show (a : ℝ) < (b : ℝ) from hab)
  refine (excursion_finite (outward a)).subset ?_
  intro x hx
  let t : I := ⟨x, ⟨(unitInterval.nonneg a).trans hx.1.le, hx.2.le.trans (unitInterval.le_one b)⟩⟩
  exact h t ⟨hx.1.le, hx.2.le⟩

private theorem outward_interior_zero {t : I} (h₀ : 0 < t) (h₁ : t < 1)
    (hz : outward t = 0) : (t : ℝ) = 1 / 2 := by
  by_contra ht
  have hpos : 0 < outward t :=
    lt_min (mul_pos (by norm_num) (show (0 : ℝ) < t from h₀))
      (lt_min (abs_pos.mpr (sub_ne_zero.mpr ht)) (sub_pos.mpr h₁))
  exact hpos.ne' hz

private theorem outward_late_le (t : I) (ht : 1 / 2 ≤ (t : ℝ)) : outward t ≤ 1 / 4 := by
  change excursion (t : ℝ) ≤ 1 / 4
  unfold excursion
  apply min_le_of_right_le
  rw [abs_of_nonneg (sub_nonneg.mpr ht), min_le_iff]
  rcases le_total (t : ℝ) (3 / 4) with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private theorem no_increasing_reparametrization :
    ¬ ∃ e : I ≃ₜ I, StrictMono e ∧ ∀ t, outward t = reversePath outward (e t) := by
  rintro ⟨e, he, heq⟩
  let middle : I := ⟨1 / 2, by norm_num [Set.mem_Icc]⟩
  let peak : I := ⟨1 / 8, by norm_num [Set.mem_Icc]⟩
  have hm₀ : 0 < middle := show (0 : ℝ) < 1 / 2 by norm_num
  have hm₁ : middle < 1 := show (1 / 2 : ℝ) < 1 by norm_num
  have hm_zero : outward middle = 0 := by
    change excursion (1 / 2) = 0
    norm_num [excursion, min_def]
  have he₀ : 0 < e middle := (show (0 : I) ≤ e 0 from unitInterval.nonneg _).trans_lt (he hm₀)
  have he₁ : e middle < 1 := (he hm₁).trans_le (show e 1 ≤ (1 : I) from unitInterval.le_one _)
  have hmiddle : (e middle : ℝ) = 1 / 2 := by
    have hr₀ : 0 < σ (e middle) := by simpa using unitInterval.strictAnti_symm he₁
    have hr₁ : σ (e middle) < 1 := by simpa using unitInterval.strictAnti_symm he₀
    have h := outward_interior_zero hr₀ hr₁ ((heq middle).symm.trans hm_zero)
    rw [unitInterval.coe_symm_eq] at h
    linarith
  have hpeak_lt : (e peak : ℝ) < 1 / 2 := by
    rw [← hmiddle]
    exact he (show peak < middle from (show (1 / 8 : ℝ) < 1 / 2 by norm_num))
  have hlow := outward_late_le (σ (e peak)) ((unitInterval.half_le_symm_iff _).2 hpeak_lt.le)
  change reversePath outward (e peak) ≤ 1 / 4 at hlow
  rw [← heq peak] at hlow
  change excursion (1 / 8) ≤ 1 / 4 at hlow
  norm_num [excursion, min_def] at hlow

end

end OMA.Mo343762

open OMA.Mo343762 in
theorem OMA.solution : type_of% @OMA.S_mo_343762.main := by
  refine ⟨outward, reversePath outward, outward_regular, regular_reversePath outward_regular,
    by simp, by simp, ?_, ?_, ?_, ?_, no_increasing_reparametrization⟩
  · exact (unitInterval.symm_bijective.surjective.range_comp (outward : _ → ℝ)).symm
  · intro y
    refine ⟨unitInterval.symmHomeomorph.toEquiv.subtypeEquiv ?_⟩
    intro t
    change outward t = y ↔ outward (unitInterval.symm (unitInterval.symm t)) = y
    rw [unitInterval.symm_symm]
  · exact orderedVisits_reversePath outward (by simp [outward_nonneg]) (by simp [outward_nonneg])
  · simpa only [reversePath_reversePath] using
      orderedVisits_reversePath (reversePath outward) (by simp [outward_nonneg]) (by simp [outward_nonneg])
