import OMAStatements.S_mo_381048

open OMA.S_mo_381048
open NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_381048.main := by
  intro X Y _ _ _ _ _ T S hY hTS
  have hι : Function.Injective (inclusionInDoubleDual ℝ Y) := by
    exact (inclusionInDoubleDualLi ℝ (E := Y)).injective
  have hSinj : Function.Injective S := by
    intro y z hyz
    apply hι
    ext g
    obtain ⟨x, rfl⟩ := T.surjective g
    change T x y = T x z
    rw [hTS x y, hTS x z, hyz]
  have hSsurj : Function.Surjective S := by
    intro f
    obtain ⟨y, hy⟩ := hY (f.comp T.symm.toContinuousLinearMap)
    refine ⟨y, ?_⟩
    ext x
    rw [← hTS x y]
    have h := DFunLike.congr_fun hy (T x)
    change T x y = f (T.symm (T x)) at h
    simpa only [T.symm_apply_apply] using h
  exact ⟨ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hSinj)
    (LinearMap.range_eq_top.mpr hSsurj), rfl⟩
