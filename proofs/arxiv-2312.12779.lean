import OMAStatements.S_arxiv_2312_12779
import Mathlib

open OMA.S_arxiv_2312_12779

private lemma upper_bound (N : ℕ) : (incidences N).card ≤ N ^ 4 := by
  have h_inj : Set.InjOn (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (p.1, p.2.1)) (incidences N) := by
    intro p hp q hq hpq
    simp only [incidences, Finset.mem_coe, Finset.mem_filter] at hp hq
    simp only [Prod.mk.injEq] at hpq
    rcases hpq with ⟨h1, h2⟩
    have h3 : p.2.2 = q.2.2 := by
      have hp' := hp.2
      have hq' := hq.2
      rw [h1, h2] at hp'
      omega
    exact Prod.ext h1 (Prod.ext h2 h3)
  have h_maps : ∀ p ∈ incidences N, (p.1, p.2.1) ∈ (grid N) ×ˢ (Finset.Ico (0 : ℤ) N) := by
    intro p hp
    simp only [incidences, Finset.mem_filter, Finset.mem_product, grid] at hp ⊢
    exact ⟨hp.1.1, hp.1.2.1⟩
  calc (incidences N).card
      ≤ ((grid N) ×ˢ (Finset.Ico (0 : ℤ) N)).card :=
        Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1)) h_maps h_inj
    _ = N ^ 4 := by
        simp only [grid, Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]
        ring

private lemma lower_bound (N : ℕ) : N ^ 4 ≤ 8 * (incidences N).card := by
  by_cases hN : N = 0
  · subst hN; simp
  let M1 : ℕ := (N + 1) / 2
  let M2 : ℕ := (N ^ 2 + 1) / 2
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
  have hM1_le : M1 ≤ N := by omega
  have hM2_le : M2 ≤ N ^ 2 := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    omega
  let S : Finset (ℤ × ℤ × ℤ) :=
    (Finset.Ico (0 : ℤ) M1) ×ˢ (Finset.Ico (0 : ℤ) M2) ×ˢ (Finset.Ico (0 : ℤ) M1)
  let f : ℤ × ℤ × ℤ → (ℤ × ℤ) × (ℤ × ℤ) :=
    fun t => ((t.1, t.2.1), (t.2.2, t.2.1 + (t.2.2 - t.1) ^ 2))
  have h_inj : Set.InjOn f S := by
    intro a _ b _ hab
    simp only [f, Prod.mk.injEq] at hab
    exact Prod.ext hab.1.1 (Prod.ext hab.1.2 hab.2.1)
  have h_maps : ∀ t ∈ S, f t ∈ incidences N := by
    intro ⟨x1, y1, x2⟩ ht
    simp only [S, Finset.mem_product, Finset.mem_Ico] at ht
    rcases ht with ⟨⟨hx1_0, hx1_M⟩, ⟨hy1_0, hy1_M⟩, ⟨hx2_0, hx2_M⟩⟩
    have hx1_N : x1 < (N : ℤ) := lt_of_lt_of_le hx1_M (by exact_mod_cast hM1_le)
    have hx2_N : x2 < (N : ℤ) := lt_of_lt_of_le hx2_M (by exact_mod_cast hM1_le)
    have hy1_N2 : y1 < ((N ^ 2 : ℕ) : ℤ) := lt_of_lt_of_le hy1_M (by exact_mod_cast hM2_le)
    have h2x1 : 2 * x1 ≤ (N : ℤ) - 1 := by omega
    have h2x2 : 2 * x2 ≤ (N : ℤ) - 1 := by omega
    have h2y1 : 2 * y1 ≤ ((N ^ 2 : ℕ) : ℤ) - 1 := by omega
    have h_diff_sq : 4 * (x2 - x1) ^ 2 ≤ ((N : ℤ) - 1) ^ 2 := by
      have h1 : 2 * (x2 - x1) ≤ (N : ℤ) - 1 := by omega
      have h2 : -((N : ℤ) - 1) ≤ 2 * (x2 - x1) := by omega
      nlinarith
    have hy2_upper : y1 + (x2 - x1) ^ 2 < ((N ^ 2 : ℕ) : ℤ) := by
      push_cast at h2y1 ⊢
      nlinarith
    have hy2_lower : 0 ≤ y1 + (x2 - x1) ^ 2 := by nlinarith
    simp only [incidences, f, Finset.mem_filter, Finset.mem_product, grid, Finset.mem_Ico]
    refine ⟨⟨⟨⟨hx1_0, hx1_N⟩, ⟨hy1_0, hy1_N2⟩⟩, ⟨⟨hx2_0, hx2_N⟩, ⟨hy2_lower, hy2_upper⟩⟩⟩, ?_⟩
    ring
  have h_card_S : S.card ≤ (incidences N).card :=
    Finset.card_le_card_of_injOn f h_maps h_inj
  have hS_eq : S.card = M1 * M2 * M1 := by
    simp [S, Finset.card_product, Int.card_Ico]
    ring
  have h2M1 : N ≤ 2 * M1 := by omega
  have h2M2 : N ^ 2 ≤ 2 * M2 := by omega
  calc N ^ 4 = N * N * N ^ 2 := by ring
    _ ≤ (2 * M1) * (2 * M1) * (2 * M2) := by gcongr
    _ = 8 * (M1 * M2 * M1) := by ring
    _ = 8 * S.card := by rw [hS_eq]
    _ ≤ 8 * (incidences N).card := by gcongr

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  exact ⟨lower_bound N, upper_bound N⟩
