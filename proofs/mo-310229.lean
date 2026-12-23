import OMAStatements.S_mo_310229
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_310229

lemma one_all {H : Type} [Group H] [Finite H] (F : ℕ → ℝ → H) (h : Functorial F) (r : ℝ) :
    F 1 r = 1 := by
  obtain ⟨h1, -, h3⟩ := h
  have hp : ∀ (x : ℝ) (k : ℕ), F 1 (k * x) = (F 1 x) ^ k := by
    intro x k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have h4 := h3 1 1 one_pos one_pos x (k * x)
      rw [ih, ← pow_succ'] at h4
      rw [← h4]
      congr 1
      push_cast
      ring
  have hc : (Nat.card H : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := H)).ne'
  have h5 := hp (r / Nat.card H) (Nat.card H)
  rwa [pow_card_eq_one', mul_div_cancel₀ _ hc] at h5

lemma const {H : Type} [Group H] [Finite H] (F : ℕ → ℝ → H) (h : Functorial F)
    (n : ℕ) (hn : 0 < n) (r : ℝ) : F n r = F n 0 := by
  have h4 := h.2.2 1 n one_pos hn r 0
  rw [one_all F h r] at h4
  simpa using h4

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_310229.main := by
  intro H _ _ F
  refine ⟨⟨fun h => ⟨fun n => F n 0, h.1, ?_, fun n hn r => OMA_Helpers.const F h n hn r⟩, ?_⟩, ?_⟩
  · intro n m hn hm
    simpa using h.2.2 n m hn hm 0 0
  · rintro ⟨d, d1, dm, hd⟩
    refine ⟨by rw [hd 1 one_pos, d1], fun n hn r => by rw [hd n hn, hd n hn], ?_⟩
    intro n m hn hm r s
    rw [hd _ (Nat.mul_pos hn hm), hd n hn, hd m hm, dm n m hn hm]
  · intro h
    exact ⟨1 / 2, by norm_num, by norm_num, by norm_num, OMA_Helpers.const F h 1 one_pos _⟩
