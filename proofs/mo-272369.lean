import OMAStatements.S_mo_272369
import Mathlib

namespace OMA.S_mo_272369

def e (n k : ℕ) : Equiv.Perm (Fin (n + k)) ≃ Equiv.Perm (Fin (k + n)) :=
  (Equiv.inv _).trans ((finCongr (add_comm n k)).permCongr)

lemma e_val (n k : ℕ) (π : Equiv.Perm (Fin (n + k))) (j : Fin (k + n)) :
    ((e n k π j : Fin (k + n)) : ℕ) = (π.symm (Fin.cast (add_comm k n) j) : ℕ) := by
  simp [e, Equiv.permCongr_apply]

lemma mem_iff (n k : ℕ) (π : Equiv.Perm (Fin (n + k))) : π ∈ B n k ↔ e n k π ∈ B k n := by
  unfold B
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j
    obtain ⟨h1, h2⟩ := h (π.symm (Fin.cast (add_comm k n) j))
    simp only [Equiv.apply_symm_apply, Fin.val_cast] at h1 h2
    rw [e_val]
    constructor <;> omega
  · intro h i
    obtain ⟨h1, h2⟩ := h (Fin.cast (add_comm n k) (π i))
    rw [e_val] at h1 h2
    have hc : Fin.cast (add_comm k n) (Fin.cast (add_comm n k) (π i)) = π i := rfl
    rw [hc, Equiv.symm_apply_apply] at h1 h2
    simp only [Fin.val_cast] at h1 h2
    constructor <;> omega

end OMA.S_mo_272369

theorem OMA.solution : type_of% @OMA.S_mo_272369.main := by
  intro n k
  exact Finset.card_equiv (OMA.S_mo_272369.e n k) (fun π => OMA.S_mo_272369.mem_iff n k π)
