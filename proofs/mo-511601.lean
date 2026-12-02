import OMAStatements.S_mo_511601
import Mathlib

namespace OMA.S_mo_511601

def E' : Option ℕ → Option ℕ → Prop
  | some n, some m => m = n + 1
  | some n, none => n = 1
  | none, some m => m = 4
  | none, none => False

def ρ' : Option ℕ → ℕ
  | some n => n
  | none => 2

lemma lt' : ∀ u v, E' u v → ρ' u < ρ' v := by
  intro u v h
  rcases u with _ | n <;> rcases v with _ | m <;> simp [E', ρ'] at h ⊢ <;> omega

lemma lub' (v : Option ℕ) (h : ρ' v = 0 ∨ ∃ u, E' u v ∧ ρ' u + 1 = ρ' v) :
    IsLUB {n | ∃ u, E' u v ∧ n = ρ' u + 1} (ρ' v) := by
  constructor
  · rintro k ⟨u, hu, rfl⟩
    exact lt' u v hu
  · intro b hb
    rcases h with h | ⟨u, hu, he⟩
    · omega
    · exact he ▸ hb ⟨u, hu, rfl⟩

end OMA.S_mo_511601

theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  refine ⟨Option ℕ, OMA.S_mo_511601.E', OMA.S_mo_511601.ρ', ⟨none⟩, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases v with _ | n
    · exact ⟨some 4, by simp [OMA.S_mo_511601.E']⟩
    · exact ⟨some (n+1), by simp [OMA.S_mo_511601.E']⟩
  · exact Subrelation.wf (fun {a b} h => OMA.S_mo_511601.lt' a b h)
      (InvImage.wf OMA.S_mo_511601.ρ' wellFounded_lt)
  · intro v
    apply OMA.S_mo_511601.lub'
    rcases v with _ | n
    · exact Or.inr ⟨some 1, by simp [OMA.S_mo_511601.E'], by simp [OMA.S_mo_511601.ρ']⟩
    · rcases n with _ | n
      · exact Or.inl rfl
      · exact Or.inr ⟨some n, by simp [OMA.S_mo_511601.E'], by simp [OMA.S_mo_511601.ρ']⟩
  · rintro ⟨-, h⟩
    obtain ⟨w, hw, hnr, x, hx, hr⟩ := h none (by simp [OMA.S_mo_511601.ρ'])
    rcases w with _ | m
    · simp [OMA.S_mo_511601.E'] at hw
    · simp [OMA.S_mo_511601.E'] at hw
      subst hw
      apply hnr
      show Even 4
      decide
