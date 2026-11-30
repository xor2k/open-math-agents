import OMAStatements.S_mo_70610
import Mathlib

namespace OMA.P70610
open OMA.S_mo_70610

lemma ip_coord {n : ℕ} (χ : Fin n → ℝ) (j : Fin n) (C : ℝ) : ip χ (coord j C) = χ j * C := by
  unfold ip coord
  simp [mul_ite]

lemma bucketVec_ge {k n : ℕ} (h : Fin k → Fin n) (j : Fin n) : -1 ≤ bucketVec h j := by
  unfold bucketVec
  split_ifs <;> norm_num

lemma above_hit {n k : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (H : ι → Fin k → Fin n)
    (j : Fin n) (C : ℝ) (hC : 0 < C) (i : ι) (h : aboveMean H (coord j C) i) :
    j ∈ Finset.image (H i) Finset.univ := by
  by_contra hj
  unfold aboveMean meanIp at h
  simp only [ip_coord] at h
  have h1 : bucketVec (H i) j = -1 := by simp [bucketVec, hj]
  rw [h1] at h
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [gt_iff_lt, div_lt_iff₀ hN] at h
  have h2 : ∑ i', (-1 : ℝ) * C ≤ ∑ i', bucketVec (H i') j * C :=
    Finset.sum_le_sum fun i' _ => mul_le_mul_of_nonneg_right (bucketVec_ge _ _) hC.le
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  nlinarith

end OMA.P70610

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_70610.main := by
  intro n k hkn ι _ _ H
  have hn : 0 < n := by omega
  have hNpos : 0 < Fintype.card ι := Fintype.card_pos
  let hits : Fin n → ℕ := fun j =>
    (Finset.univ.filter fun i => j ∈ Finset.image (H i) Finset.univ).card
  have hsum : ∑ j, hits j ≤ k * Fintype.card ι := by
    calc ∑ j, hits j = ∑ j, ∑ i, (if j ∈ Finset.image (H i) Finset.univ then 1 else 0) := by
          exact Finset.sum_congr rfl (fun j _ => Finset.card_filter _ _)
      _ = ∑ i, ∑ j, (if j ∈ Finset.image (H i) Finset.univ then 1 else 0) := Finset.sum_comm
      _ = ∑ i, (Finset.image (H i) Finset.univ).card := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.card_filter]
          congr 1
          ext x; simp
      _ ≤ ∑ _i : ι, k := by
          apply Finset.sum_le_sum
          intro i _
          calc (Finset.image (H i) Finset.univ).card ≤ (Finset.univ : Finset (Fin k)).card :=
                Finset.card_image_le
            _ = k := by simp
      _ = k * Fintype.card ι := by simp [mul_comm]
  have hex : ∃ j, hits j * n ≤ k * Fintype.card ι := by
    by_contra hcon
    push Not at hcon
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have := Finset.sum_lt_sum_of_nonempty hne (fun j _ => hcon j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [← Finset.sum_mul] at this
    nlinarith
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, fun C hC => ?_⟩
  have hNr : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hNpos
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsub : (Finset.univ.filter (fun i => OMA.S_mo_70610.aboveMean H (OMA.S_mo_70610.coord j C) i)).card ≤ hits j := by
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, OMA.P70610.above_hit H j C hC i hi.2⟩
  have hsubr : ((Finset.univ.filter (fun i => OMA.S_mo_70610.aboveMean H (OMA.S_mo_70610.coord j C) i)).card : ℝ) ≤ hits j := by
    exact_mod_cast hsub
  have hjr : (hits j : ℝ) * n ≤ k * Fintype.card ι := by exact_mod_cast hj
  unfold OMA.S_mo_70610.fracAbove
  rw [div_le_div_iff₀ hNr hnr]
  nlinarith
