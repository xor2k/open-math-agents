import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R4
import Mathlib

/-! Four-point packing by the left-greedy argument of
Erdos5.erdos_5.variants.hildebrand_maier_measure.R1.
An open cover of the forbidden differences lets us take minima of compact sets. -/

open MeasureTheory Set

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R4.H2 := by
  intro S T hT hsmall
  let F : Set ℝ := S ∩ Icc 0 T
  have hF : volume F ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Icc])
  have hcover : volume (F ∪ {0}) < ENNReal.ofReal (T / 3) := by
    calc
      volume (F ∪ {0}) ≤ volume F + volume ({0} : Set ℝ) := measure_union_le _ _
      _ = volume F := by simp
      _ = ENNReal.ofReal (volume.real F) := (ENNReal.ofReal_toReal hF).symm
      _ < ENNReal.ofReal (T / 3) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        change 3 * volume.real F < T at hsmall
        linarith
  obtain ⟨U, hFU, hUo, hU⟩ := (F ∪ {0}).exists_isOpen_lt_of_lt _ hcover
  have hUreal : volume.real U < T / 3 := ENNReal.toReal_lt_of_lt_ofReal hU
  have hUzero : (0 : ℝ) ∈ U := hFU (Or.inr (mem_singleton 0))
  let forbidden (x : ℝ) := (fun y : ℝ => y - x) ⁻¹' U
  have selectMin (A : Set ℝ) (hA : IsCompact A) (hpos : 0 < volume.real A) :
      ∃ x, IsLeast A x ∧ IsCompact (A \ forbidden x) ∧
        volume.real A - volume.real U ≤ volume.real (A \ forbidden x) := by
    obtain ⟨x, hx⟩ := hA.exists_isLeast (nonempty_of_measureReal_ne_zero hpos.ne')
    have hopen : IsOpen (forbidden x) := hUo.preimage (continuous_id.sub continuous_const)
    have hvol : volume (forbidden x) = volume U := by
      simpa only [forbidden, sub_eq_add_neg] using measure_preimage_add_right volume (-x) U
    have hfinite : volume (forbidden x) ≠ ⊤ := hvol.trans_ne (ne_top_of_lt hU)
    refine ⟨x, hx, hA.diff hopen, ?_⟩
    simpa only [measureReal_def, hvol] using le_measureReal_sdiff (s₁ := A) hfinite
  have pair {A : Set ℝ} {x y : ℝ} (hA : A ⊆ Icc 0 T)
      (hx : IsLeast A x) (hy : y ∈ A \ forbidden x) : x < y ∧ y - x ∉ S := by
    have hdiff : y - x ∉ U := hy.2
    have hxy : x < y := lt_of_le_of_ne (hx.2 hy.1) (fun h => hdiff (by simpa [h] using hUzero))
    have hbound : y - x ∈ Icc 0 T :=
      ⟨sub_nonneg.mpr hxy.le, (sub_le_self y (hA hx.1).1).trans (hA hy.1).2⟩
    exact ⟨hxy, fun hs => hdiff (hFU (Or.inl ⟨hs, hbound⟩))⟩
  have hvol : volume.real (Icc 0 T) = T := by
    rw [Real.volume_real_Icc_of_le hT.le, sub_zero]
  obtain ⟨x₀, hx₀, hA₁, hm₁⟩ :=
    selectMin (Icc 0 T) isCompact_Icc (hvol.symm ▸ hT)
  set A₁ := Icc 0 T \ forbidden x₀
  rw [hvol] at hm₁
  obtain ⟨x₁, hx₁, hA₂, hm₂⟩ := selectMin A₁ hA₁ (by linarith)
  set A₂ := A₁ \ forbidden x₁
  obtain ⟨x₂, hx₂, -, hm₃⟩ := selectMin A₂ hA₂ (by linarith)
  set A₃ := A₂ \ forbidden x₂
  obtain ⟨x₃, hx₃⟩ := nonempty_of_measureReal_ne_zero
    (show volume.real A₃ ≠ 0 by linarith)
  have hsub₁ : A₁ ⊆ Icc 0 T := sdiff_subset
  have hsub₂ : A₂ ⊆ Icc 0 T := sdiff_subset.trans hsub₁
  let β : Fin 4 → ℝ := ![x₀, x₁, x₂, x₃]
  have hpairs (i j : Fin 4) (hij : i < j) : β i < β j ∧ β j - β i ∉ S := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
    · exact pair Subset.rfl hx₀ hx₁.1
    · exact pair Subset.rfl hx₀ hx₂.1.1
    · exact pair Subset.rfl hx₀ hx₃.1.1
    · exact pair hsub₁ hx₁ hx₂.1
    · exact pair hsub₁ hx₁ hx₃.1
    · exact pair hsub₂ hx₂ hx₃
  refine ⟨β, ?_, fun _ _ hij => (hpairs _ _ hij).1, fun i j hij => (hpairs i j hij).2⟩
  intro i
  fin_cases i
  · exact hx₀.1
  · exact hsub₁ hx₁.1
  · exact hsub₂ hx₂.1
  · exact hsub₂ hx₃.1
