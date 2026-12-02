import OMAStatements.S_mo_323390
import Mathlib

open OMA.S_mo_323390

theorem OMA.solution : type_of% @OMA.S_mo_323390.main := by
  intro M hM ⟨u, v, huv⟩
  obtain ⟨xmin, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hM.continuousOn
  obtain ⟨xmax, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hM.continuousOn
  have hmin' : ∀ x, M xmin ≤ M x := fun x => hmin (Set.mem_univ x)
  have hmax' : ∀ x, M x ≤ M xmax := fun x => hmax (Set.mem_univ x)
  have hab : M xmin < M xmax := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact lt_of_le_of_lt (hmin' u) (lt_of_lt_of_le h (hmax' v))
    · exact lt_of_le_of_lt (hmin' v) (lt_of_lt_of_le h (hmax' u))
  have hp : (0:ℝ) < 2 * Real.pi := by positivity
  obtain ⟨t0, ht0⟩ := Circle.exp_surjective xmin
  obtain ⟨t1', ht1'⟩ := Circle.exp_surjective xmax
  set t1 := toIocMod hp t0 t1' with ht1def
  have ht1mem : t1 ∈ Set.Ioc t0 (t0 + 2 * Real.pi) := toIocMod_mem_Ioc hp t0 t1'
  have ht1exp : Circle.exp t1 = xmax := by
    rw [← ht1', Circle.exp_inj]
    rw [AddCommGroup.modEq_iff_eq_add_zsmul]
    exact ⟨toIocDiv hp t0 t1', by have := self_sub_toIocMod hp t0 t1'; linarith⟩
  set g : ℝ → ℝ := fun t => M (Circle.exp t) with hg
  have hgc : Continuous g := hM.comp Circle.exp.continuous
  have g0 : g t0 = M xmin := by simp [hg, ht0]
  have g1 : g t1 = M xmax := by simp [hg, ht1exp]
  have g2 : g (t0 + 2 * Real.pi) = M xmin := by simp [hg, Circle.exp_add_two_pi, ht0]
  have hlt1 : t0 < t1 := by
    exact ht1mem.1
  have hlt2 : t1 < t0 + 2 * Real.pi := by
    rcases ht1mem.2.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h] at g1; linarith
  apply Set.Infinite.mono (s := Set.Ioo (M xmin) (M xmax))
  · intro p hpp
    obtain ⟨s1, hs1, hgs1⟩ : ∃ s ∈ Set.Icc t0 t1, g s = p :=
      intermediate_value_Icc hlt1.le hgc.continuousOn ⟨by rw [g0]; exact hpp.1.le, by rw [g1]; exact hpp.2.le⟩
    obtain ⟨s2, hs2, hgs2⟩ : ∃ s ∈ Set.Icc t1 (t0 + 2 * Real.pi), g s = p :=
      intermediate_value_Icc' hlt2.le hgc.continuousOn ⟨by rw [g2]; exact hpp.1.le, by rw [g1]; exact hpp.2.le⟩
    have hs1' : s1 ≠ t0 := by rintro rfl; rw [g0] at hgs1; linarith [hpp.1]
    have hs1'' : s1 ≠ t1 := by rintro rfl; rw [g1] at hgs1; linarith [hpp.2]
    have hs2' : s2 ≠ t1 := by rintro rfl; rw [g1] at hgs2; linarith [hpp.2]
    have hne : s1 ≠ s2 := by
      intro h; apply hs1''; have := le_antisymm hs1.2 (h ▸ hs2.1); exact this
    refine ⟨Circle.exp s1, Circle.exp s2, ?_, hgs1, hgs2⟩
    intro h
    have hi : Set.InjOn Circle.exp (Set.Ioc t0 (t0 + 2 * Real.pi)) := Circle.exp_injOn_Ioc (by linarith)
    refine hne (hi ⟨lt_of_le_of_ne hs1.1 (Ne.symm hs1'), by linarith [hs1.2]⟩ ⟨by linarith [hs2.1], hs2.2⟩ h)
  · exact Set.Ioo_infinite hab
