import OMAStatements.S_mo_428037
import Mathlib

namespace OMA.S_mo_428037

lemma f_pos (σ : ℕ → Bool) (k : ℕ) : 1 ≤ f σ k := by
  unfold f
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨fun i => σ i, 0, by simp⟩

lemma f_mul (σ : ℕ → Bool) (m n : ℕ) : f σ (m + n) ≤ f σ m * f σ n := by
  unfold f
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn
    (fun w => ((fun i : Fin m => w (Fin.castAdd n i)), (fun j : Fin n => w (Fin.natAdd m j))))
  · rintro w ⟨t, ht⟩
    refine ⟨⟨t, fun i => ?_⟩, ⟨t + m, fun j => ?_⟩⟩
    · simpa using ht (Fin.castAdd n i)
    · have := ht (Fin.natAdd m j)
      simp only [Fin.natAdd, Fin.val_mk] at this ⊢
      rw [this]; congr 1; ring
  · intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact congrFun h1 a
    · exact congrFun h2 b

end OMA.S_mo_428037

theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  have hsub : Subadditive (fun k : ℕ => Real.log (OMA.S_mo_428037.f σ k)) := by
    intro m n
    have h1 := OMA.S_mo_428037.f_pos σ m
    have h2 := OMA.S_mo_428037.f_pos σ n
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by have := OMA.S_mo_428037.f_pos σ (m+n); positivity)
    exact_mod_cast OMA.S_mo_428037.f_mul σ m n
  have hb : BddBelow (Set.range fun n : ℕ => Real.log (OMA.S_mo_428037.f σ n) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := OMA.S_mo_428037.f_pos σ n
    apply div_nonneg (Real.log_nonneg (by exact_mod_cast this)) (Nat.cast_nonneg _)
  refine ⟨hsub.lim / Real.log 2, ?_⟩
  have := (hsub.tendsto_lim hb).div_const (Real.log 2)
  refine this.congr (fun k => ?_)
  rw [Real.logb]; ring
