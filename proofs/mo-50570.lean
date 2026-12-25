import OMAStatements.S_mo_50570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50570.main := by
  intro G X _ _ _ _ _ D Q hD hQ hO
  constructor
  · intro h x
    obtain ⟨y, ⟨g, hg⟩, hy⟩ := h.inter_open_nonempty _ (hO x) ⟨_, ⟨1, rfl⟩⟩
    refine ⟨g, ?_⟩
    have hg' : g • x = y := hg
    rw [hg']
    exact hy
  · intro h
    rw [dense_iff_inter_open]
    rintro U hU ⟨x, hx⟩
    obtain ⟨g, hg⟩ := h x
    have hc : Continuous fun k : G => k • (g • x) := continuous_id.smul continuous_const
    obtain ⟨d, hdU, hdD⟩ := hD.inter_open_nonempty _ (hU.preimage hc)
      ⟨g⁻¹, by simpa using hx⟩
    exact ⟨d • (g • x), hdU, hQ d hdD _ hg⟩
