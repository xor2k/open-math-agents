import OMAStatements.S_mo_481641
import Mathlib

namespace OMA.S_mo_481641_pf

open OMA.S_mo_481641

lemma sq_eq {k : ℕ} (F G : Finset (Fin (k + 1))) (hF : F.Nonempty) (hFG : F ⊆ G) :
    ∑ i, (bary F i - bary G i) ^ 2 = 1 / (F.card : ℝ) - 1 / (G.card : ℝ) := by
  have ha : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hb : (0 : ℝ) < G.card := by exact_mod_cast (hF.mono hFG).card_pos
  have h1 : ∑ i, (bary F i - bary G i) ^ 2 = ∑ i ∈ G, (bary F i - bary G i) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have : i ∉ F := fun h => hi (hFG h)
    simp [bary, hi, this]
  rw [h1, ← Finset.sum_sdiff hFG]
  have h2 : ∑ i ∈ F, (bary F i - bary G i) ^ 2 = F.card * (1 / (F.card : ℝ) - 1 / G.card) ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 / (F.card : ℝ) - 1 / G.card) ^ 2)]
    · simp
    · intro i hi
      simp [bary, hi, hFG hi]
  have h3 : ∑ i ∈ G \ F, (bary F i - bary G i) ^ 2 = ((G \ F).card : ℝ) * (1 / (G.card : ℝ)) ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 / (G.card : ℝ)) ^ 2)]
    · simp
    · intro i hi
      rw [Finset.mem_sdiff] at hi
      simp [bary, hi.1, hi.2]
  rw [h2, h3, Finset.card_sdiff_of_subset hFG]
  have hle : F.card ≤ G.card := Finset.card_le_card hFG
  rw [Nat.cast_sub hle]
  field_simp
  ring

lemma edge_eq {k : ℕ} (F G : Finset (Fin (k + 1))) (hF : F.Nonempty) (hFG : F ⊆ G) :
    edgeLen F G = Real.sqrt (1 / (F.card : ℝ) - 1 / (G.card : ℝ)) := by
  unfold edgeLen; rw [sq_eq F G hF hFG]

end OMA.S_mo_481641_pf

theorem OMA.solution : type_of% @OMA.S_mo_481641.main := by
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro F G hF hFG
    have hsub := hFG.1
    rw [OMA.S_mo_481641_pf.edge_eq F G hF hsub]
    have hlt : F.card < G.card := Finset.card_lt_card hFG
    have hGle : G.card ≤ k + 1 := by
      simpa using Finset.card_le_univ G
    have hFpos : 1 ≤ F.card := hF.card_pos
    set a : ℝ := (F.card : ℝ) with ha
    set b : ℝ := (G.card : ℝ) with hb
    have ha1 : 1 ≤ a := by rw [ha]; exact_mod_cast hFpos
    have hab : a + 1 ≤ b := by rw [ha, hb]; exact_mod_cast hlt
    have hbk : b ≤ k + 1 := by rw [hb]; exact_mod_cast hGle
    have hapos : 0 < a := by linarith
    have hbpos : 0 < b := by linarith
    constructor
    · rw [show (1 : ℝ) / Real.sqrt (k * (k + 1)) = Real.sqrt (1 / (k * (k + 1))) by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one]]
      apply Real.sqrt_le_sqrt
      rw [div_sub_div _ _ hapos.ne' hbpos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have hA : a ≤ k := by linarith
      have hP : a * b ≤ k * (k + 1) := mul_le_mul hA hbk hbpos.le hkp.le
      have hK : 0 < (k : ℝ) * (k + 1) := by positivity
      nlinarith
    · apply Real.sqrt_le_sqrt
      have : 1 / a - 1 / b ≤ 1 - 1 / (k + 1) := by
        have h1 : 1 / a ≤ 1 := by rw [div_le_one hapos]; exact ha1
        have h2 : 1 / (k + 1) ≤ 1 / b := one_div_le_one_div_of_le hbpos hbk
        linarith
      calc 1 / a - 1 / b ≤ 1 - 1 / (k + 1) := this
        _ = (k : ℝ) / (k + 1) := by field_simp; ring
  · have h0 : (0 : Fin (k + 1)) ≠ Fin.last k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    refine ⟨{0}, Finset.univ, Finset.singleton_nonempty _, ?_, ?_⟩
    · rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨Fin.last k, by simp, by simpa using h0.symm⟩
    · rw [OMA.S_mo_481641_pf.edge_eq _ _ (Finset.singleton_nonempty _) (Finset.subset_univ _)]
      congr 1
      simp
      field_simp
      ring
  · have hne : (Finset.univ.erase (Fin.last k)).Nonempty := by
      refine ⟨0, ?_⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      intro h; have := congrArg Fin.val h; simp at this; omega
    refine ⟨Finset.univ.erase (Fin.last k), Finset.univ, hne, ?_, ?_⟩
    · exact Finset.erase_ssubset (Finset.mem_univ _)
    · rw [OMA.S_mo_481641_pf.edge_eq _ _ hne (Finset.subset_univ _)]
      rw [show (1 : ℝ) / Real.sqrt (k * (k + 1)) = Real.sqrt (1 / (k * (k + 1))) by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one]]
      congr 1
      simp [Finset.card_erase_of_mem]
      field_simp
      ring
