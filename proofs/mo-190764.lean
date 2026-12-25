import OMAStatements.S_mo_190764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_190764.main := by
  intro V K _ _ _ _ e he U W hU hW hne
  have key : ∀ a b c : K × K, a ≠ 0 → OMA.S_mo_190764.det2 c a = 0 →
      OMA.S_mo_190764.det2 a b = 0 → OMA.S_mo_190764.det2 c b = 0 := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ ha h1 h2
    simp only [OMA.S_mo_190764.det2] at *
    by_cases h : a1 = 0
    · have : a2 ≠ 0 := fun h' => ha (by simp [h, h'])
      apply mul_left_cancel₀ this
      linear_combination b2 * h1 + c2 * h2
    · apply mul_left_cancel₀ h
      linear_combination c1 * h2 + b1 * h1
  have hinf : U ⊓ W = ⊥ := by
    by_contra hc
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    rw [Submodule.mem_inf] at hx
    have hex : e x ≠ 0 := fun h => hx0 (he x h)
    apply hne
    ext z
    constructor
    · intro hz
      rw [hW z]
      intro y hy
      exact key _ _ _ hex (((hU z).1 hz) x hx.1) (((hW x).1 hx.2) y hy)
    · intro hz
      rw [hU z]
      intro y hy
      exact key _ _ _ hex (((hW z).1 hz) x hx.2) (((hU x).1 hx.1) y hy)
  refine ⟨hinf, ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hinf, finrank_bot] at h1
  have h2 := Submodule.finrank_le (U ⊔ W)
  omega
