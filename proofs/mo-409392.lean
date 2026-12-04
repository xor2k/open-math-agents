import OMAStatements.S_mo_409392

open OMA.S_mo_409392
open MeasureTheory Set

lemma mo409392_dirac_one (r : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    Measure.dirac r A = 1 ↔ r ∈ A := by
  classical
  by_cases hr : r ∈ A <;> simp [Measure.dirac_apply' _ hA, hr]

theorem OMA.solution : type_of% @OMA.S_mo_409392.main := by
  classical
  intro X Y V F μ ν hν probe u hμ hsharp hevent
  dsimp only
  let f : ℝ → ℝ := fun r => ∫ s, s ∂(ν (F (probe r)) (u r))
  have hdirac (r : ℝ) : ν (F (probe r)) (u r) = Measure.dirac (f r) := by
    obtain ⟨s, hs⟩ := hsharp r
    have hfs : f r = s := by simp [f, hs]
    rwa [hfs]
  choose A hA heq using hevent
  have hpre (t : ℝ) : f ⁻¹' Iic t = A t := by
    ext r
    have h := heq t (probe r) (u r)
    rw [hdirac r, hμ r] at h
    change f r ∈ Iic t ↔ r ∈ A t
    rw [← mo409392_dirac_one (f r) (Iic t) measurableSet_Iic,
      ← mo409392_dirac_one r (A t) (hA t), h]
  have hf : Measurable f := by
    apply measurable_of_Iic
    intro t
    rw [hpre]
    exact hA t
  refine ⟨hf, ?_, ?_⟩
  · intro x v
    let hprob := hν (F x) v
    have hIic (t : ℝ) : ν (F x) v (Iic t) = ((μ x v).map f) (Iic t) := by
      rw [Measure.map_apply hf measurableSet_Iic, hpre]
      exact heq t x v
    exact Measure.ext_of_Iic (ν (F x) v) ((μ x v).map f) hIic
  · intro g hg hg_eq r
    have hgle (t : ℝ) : g r ≤ (t : WithTop ℝ) ↔ f r ≤ t := by
      have h := hg_eq (probe r) (u r) t
      rw [hdirac r, hμ r] at h
      have hm : MeasurableSet {z : ℝ | g z ≤ (t : WithTop ℝ)} :=
        hg measurableSet_Iic
      change r ∈ {z : ℝ | g z ≤ (t : WithTop ℝ)} ↔ f r ∈ Iic t
      rw [← mo409392_dirac_one r _ hm,
        ← mo409392_dirac_one (f r) (Iic t) measurableSet_Iic, h]
    have hle : g r ≤ (f r : WithTop ℝ) := (hgle (f r)).2 le_rfl
    have hne : g r ≠ ⊤ := by
      intro ht
      simp [ht] at hle
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
    have hfs : f r ≤ s := (hgle s).1 (by simp [← hs])
    exact le_antisymm hle (by simpa [← hs] using hfs)
