import OMAStatements.S_mo_153059
import Mathlib

namespace OMA.S_mo_153059

lemma aux (n : ℕ) (c : Fin n → ℤ) :
    ∑ i, c i * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ) = ∑ i, (c i + 1) * 3 ^ (i : ℕ) := by
  rw [← Finset.sum_add_distrib]; congr 1; ext i; ring

lemma step (n : ℕ) (c : Fin (n+1) → ℤ) :
    ∑ i, (c i + 1) * 3 ^ (i : ℕ) = (c 0 + 1) + 3 * ∑ i : Fin n, (c i.succ + 1) * 3 ^ (i : ℕ) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; ring

lemma bij (n : ℕ) :
    Set.BijOn (fun c : Fin n → ℤ => ∑ i, (c i + 1) * 3 ^ (i : ℕ))
      {c | ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ)} (Set.Ico 0 (3 ^ n)) := by
  induction n with
  | zero => 
    refine ⟨?_, ?_, ?_⟩
    · intro c _; simp
    · intro c _ d _ _; funext i; exact i.elim0
    · intro m hm; refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
      simp at hm ⊢; omega
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      have := h1 (x := fun i => c i.succ) (fun i => hc i.succ)
      have h0 := hc 0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
      simp only [Set.mem_Ico] at this ⊢
      simp only [step, pow_succ]
      rcases h0 with h | h | h <;> rw [h] <;> constructor <;> nlinarith [this.1, this.2]
    · intro c hc d hd h
      simp only [step] at h
      have hc0 := hc 0
      have hd0 := hd 0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc0 hd0
      have e0 : c 0 = d 0 := by omega
      have e1 : (∑ i : Fin n, (c i.succ + 1) * 3 ^ (i : ℕ)) = ∑ i : Fin n, (d i.succ + 1) * 3 ^ (i : ℕ) := by omega
      have := h2 (x₁ := fun i => c i.succ) (x₂ := fun i => d i.succ) (fun i => hc i.succ) (fun i => hd i.succ) e1
      funext i
      refine Fin.cases e0 (fun j => congrFun this j) i
    · intro m hm
      simp only [Set.mem_Ico] at hm
      have hm' : m / 3 ∈ Set.Ico (0:ℤ) (3 ^ n) := by
        simp only [Set.mem_Ico, pow_succ] at *; omega
      obtain ⟨c, hc, hcm⟩ := h3 hm'
      refine ⟨Fin.cons (m % 3 - 1) c, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
        · simpa using hc j
      · simp only [step, Fin.cons_zero, Fin.cons_succ]
        simp only at hcm
        rw [hcm]; omega

end OMA.S_mo_153059

theorem OMA.solution : type_of% @OMA.S_mo_153059.main := by
  intro n
  have : (fun c : Fin n → ℤ => ∑ i, c i * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ)) = fun c => ∑ i : Fin n, (c i + 1) * 3 ^ (i : ℕ) := by
    funext c; exact OMA.S_mo_153059.aux n c
  rw [this]; exact OMA.S_mo_153059.bij n
