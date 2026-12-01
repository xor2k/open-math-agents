import OMAStatements.S_mo_59245

open scoped BigOperators
open UpperHalfPlane OMA.S_mo_59245

theorem OMA.solution : type_of% @OMA.S_mo_59245.main := by
  intro H K hHK hpos R hRK hcover k n f hfixed c
  have slashSum (g : GL (Fin 2) ℝ) (hg : g ∈ K) :
      sl k g (∑ i, c i • f i) = ∑ i, c i • sl k g (f i) := by
    simp only [sl, SlashAction.sum_slash, ModularForm.smul_slash, σ, if_pos (hpos g hg),
      ContinuousAlgEquiv.refl_apply]
  have defect (g : GL (Fin 2) ℝ) (hg : g ∈ K) :
      (∑ i, c i • (sl k g (f i) - f i)) = 0 ↔
        sl k g (∑ i, c i • f i) = ∑ i, c i • f i := by
    rw [slashSum g hg]
    simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  constructor
  · intro hK r hr
    exact (defect r (hRK r hr)).2 (hK r (hRK r hr))
  · intro hR g hg
    obtain ⟨h, hh, r, hr, rfl⟩ := hcover g hg
    have fixedH : sl k h (∑ i, c i • f i) = ∑ i, c i • f i := by
      rw [slashSum h (hHK.le hh)]
      simp only [hfixed _ h hh]
    calc
      sl k (h * r) (∑ i, c i • f i) = sl k r (sl k h (∑ i, c i • f i)) :=
        SlashAction.slash_mul k h r _
      _ = ∑ i, c i • f i := by
        rw [fixedH]
        exact (defect r (hRK r hr)).1 (hR r hr)
