import OMAStatements.S_mo_484326
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484326.main := by
  intro V _ _ T g hg
  constructor
  · intro h
    refine ⟨fun x => g (0, x), ?_, ?_⟩
    · refine hg.comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro x hx
      exact ⟨le_rfl, hx.1, hx.2⟩
    · intro s t hs hst ht
      have h0 := h 0 s t le_rfl hs hst ht
      exact (sub_eq_zero.mp h0).symm
  · rintro ⟨f, _, hf⟩ s u t hs hsu hut ht
    rw [hf s t hs (hsu.trans hut) ht, hf s u hs hsu (hut.trans ht), hf u t (hs.trans hsu) hut ht]
    abel
