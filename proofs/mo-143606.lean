import OMAStatements.S_mo_143606
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143606.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R A B C A' B' _ _ _ _ _ _ _ _ _ _ _ α β δ α' h1 h2 h3 hinj
    have hker : LinearMap.ker α' = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hδ : δ = 0 := by
      ext c
      have hc : δ c ∈ LinearMap.range δ := ⟨c, rfl⟩
      rw [h3, hker] at hc
      exact hc
    have hsurj : Function.Surjective β := fun c ↦ by
      have hc : c ∈ LinearMap.ker δ := by rw [hδ]; exact LinearMap.zero_apply c
      rw [← h2] at hc
      exact hc
    exact ⟨hδ, hsurj, h1⟩
  · intro R _ e
    dsimp only
    constructor
    · intro hinj x hx; exact hinj (by simpa using hx)
    · intro hnz a b hab
      have h0 : e * (a - b) = 0 := by rw [mul_sub, sub_eq_zero]; exact hab
      exact sub_eq_zero.mp (hnz (a - b) h0)
  · intro R _ e
    dsimp only
    have hrng : LinearMap.range (LinearMap.mulLeft R e) = Ideal.span {e} := by
      ext x; constructor
      · rintro ⟨r, rfl⟩; exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩
      · intro hx; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx; exact ⟨r, rfl⟩
    refine ⟨hrng, Submodule.mkQ_surjective _, by rw [hrng, Submodule.ker_mkQ]⟩
