import OMAStatements.S_mse_3268475
import Mathlib

namespace OMA.S_mse_3268475

lemma aux : ∀ (es : List ℕ) (n m : ℕ), follows es n m →
    2^es.sum*m = 3^es.length*n+correction es := by
  intro es
  induction es with
  | nil => intro n m h; simp [follows, correction] at *; simp [h]
  | cons e es ih =>
    intro n m h
    obtain ⟨n', h1, h2⟩ := h
    have := ih n' m h2
    simp only [List.sum_cons, List.length_cons, correction]
    calc 2^(e+es.sum)*m = 2^e*(2^es.sum*m) := by ring
      _ = 2^e*(3^es.length*n'+correction es) := by rw [this]
      _ = 3^es.length*(2^e*n') + 2^e*correction es := by ring
      _ = _ := by rw [h1]; ring

end OMA.S_mse_3268475

theorem OMA.solution : type_of% @OMA.S_mse_3268475.main := by
  intro es n m h
  have := OMA.S_mse_3268475.aux es n m h
  refine ⟨this, ?_⟩
  rw [this]
  exact ((Nat.modEq_iff_dvd' (Nat.le_add_left _ _)).2 (by rw [Nat.add_sub_cancel]; exact Dvd.intro_left _ rfl)).symm
