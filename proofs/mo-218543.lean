import OMAStatements.S_mo_218543
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_218543

lemma edge_level {n : ℕ} (m b : Fin n → ℝ) (u v : Fin n → Bool)
    (h : AboveEdge m b u v) : level u = level v + 1 := by
  obtain ⟨_, _, k, hu, hv, hj⟩ := h
  unfold level
  have : Finset.univ.filter (fun i : Fin n => u i = true)
      = insert k (Finset.univ.filter (fun i : Fin n => v i = true)) := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [hu]
    · simp [hjk, hj j hjk]
  rw [this, Finset.card_insert_of_notMem]
  simp [hv]

lemma path_level {n : ℕ} (m b : Fin n → ℝ) (u v : Fin n → Bool) (L : ℕ)
    (h : DirPath m b u v L) : level u = level v + L := by
  induction h with
  | refl u => simp
  | step he _ ih => rw [edge_level m b _ _ he, ih]; ring

lemma top_real {n : ℕ} (m b : Fin n → ℝ) : IsRealized m b (topCell n) := by
  refine ⟨0, ∑ i, |b i| + 1, fun i => ⟨fun _ => ?_, fun h => by simp [topCell] at h⟩⟩
  have : |b i| ≤ ∑ i, |b i| :=
    Finset.single_le_sum (f := fun i => |b i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have := le_abs_self (b i)
  simp
  linarith

lemma bot_real {n : ℕ} (m b : Fin n → ℝ) : IsRealized m b (botCell n) := by
  refine ⟨0, -(∑ i, |b i|) - 1, fun i => ⟨fun h => by simp [botCell] at h, fun _ => ?_⟩⟩
  have : |b i| ≤ ∑ i, |b i| :=
    Finset.single_le_sum (f := fun i => |b i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have := neg_abs_le (b i)
  simp
  linarith

end OMA_Helpers

open OMA.S_mo_218543 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_218543.main := by
  refine ⟨fun m b u v h => edge_level m b u v h, fun m b u v L h => path_level m b u v L h,
    fun m b u L hL h => ?_, fun m b => ⟨top_real m b, bot_real m b, ?_, ?_, ?_⟩⟩
  · have := path_level m b u u L h
    omega
  · rintro u ⟨_, _, k, _, hv, _⟩
    simp [topCell] at hv
  · rintro v ⟨_, _, k, hu, _, _⟩
    simp [botCell] at hu
  · intro L h
    have := path_level m b _ _ L h
    simp [level, topCell, botCell] at this
    omega
