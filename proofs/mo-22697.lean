import OMAStatements.S_mo_22697
import Mathlib

namespace P22697
open OMA.S_mo_22697
open scoped NNReal

lemma norm_single {d : ℕ} (i0 : Fin d) (a : ℤ) :
    latticeNorm (Pi.single i0 a : Fin d → ℤ) = a.natAbs := by
  unfold latticeNorm
  rw [Fintype.sum_eq_single i0]
  · simp
  · intro i hi
    simp [hi]

lemma core {d : ℕ} (hd : 0 < d) (g : ℝ≥0 → ℝ) (K : ℝ) (hg : ∀ t, 0 < g t)
    (hs : ∀ x y : Fin d → ℤ, Summable (fun z => g (latticeNorm (x-z)) * g (latticeNorm (z-y))))
    (hK : ∀ x y : Fin d → ℤ, (∑' z, g (latticeNorm (x-z)) * g (latticeNorm (z-y))) ≤
      K * g (latticeNorm (x-y)))
    (a b : ℤ) (T : Finset ℤ) :
    ∑ t ∈ T, g ((a-t).natAbs : ℝ≥0) * g ((t-b).natAbs : ℝ≥0) ≤ K * g ((a-b).natAbs : ℝ≥0) := by
  let i0 : Fin d := ⟨0, hd⟩
  let v : ℤ ↪ (Fin d → ℤ) := ⟨fun a => Pi.single i0 a, fun p q h => by simpa using congrFun h i0⟩
  have h1 := (hs (v a) (v b)).sum_le_tsum (T.map v)
    (fun i _ => mul_nonneg (hg _).le (hg _).le)
  have h2 := hK (v a) (v b)
  rw [Finset.sum_map] at h1
  have e : ∀ p q : ℤ, v p - v q = Pi.single i0 (p - q) := by
    intro p q; rw [Pi.single_sub]; rfl
  simp only [e, norm_single] at h1 h2
  exact h1.trans h2

end P22697

open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_22697.main := by
  intro d hd g K hg hK0 _ hs hK
  have C := P22697.core hd g K hg hs hK
  set G : ℕ → ℝ := fun m => g (m : ℝ≥0) with hGdef
  have hG : ∀ m, 0 < G m := fun m => hg _
  have C' : ∀ (a b : ℤ) (T : Finset ℤ),
      ∑ t ∈ T, G (a-t).natAbs * G (t-b).natAbs ≤ K * G (a-b).natAbs := C
  have part1 : 2 * g 0 < K := by
    have h := C' 0 1 {0, 1, 2}
    simp at h
    have h0 : G 0 = g 0 := by simp [G]
    have := hG 2
    have := hG 1
    nlinarith
  refine ⟨part1, ?_, ?_⟩
  · intro n
    have h := C' 0 (n+1) {1}
    have e1 : ((0:ℤ) - 1).natAbs = 1 := rfl
    have e2 : ((1:ℤ) - ((n:ℤ)+1)).natAbs = n := by omega
    have e3 : ((0:ℤ) - ((n:ℤ)+1)).natAbs = n + 1 := by omega
    simp only [Finset.sum_singleton, e1, e2, e3] at h
    have g1 : g 1 = G 1 := by simp [G]
    rw [g1]
    change G 1 / K ≤ G (n+1) / G n
    rw [div_le_div_iff₀ hK0 (hG n)]
    linarith
  · have g0 : g 0 = G 0 := by simp [G]
    have g1 : g 1 = G 1 := by simp [G]
    have hc : 0 < K - 2 * G 0 := by linarith
    set c := K - 2 * G 0 with hcdef
    have hrec : ∀ n : ℕ, ∑ j ∈ Finset.range (n+1), G (j+1) * G (n - j + 1) ≤ c * G (n+2) := by
      intro n
      have h := C' 0 ((n:ℤ)+2) ((Finset.range (n+3)).map Nat.castEmbedding)
      rw [Finset.sum_map] at h
      have e : ∀ k ∈ Finset.range (n+3), G ((0:ℤ) - (Nat.castEmbedding k : ℤ)).natAbs *
          G ((Nat.castEmbedding k : ℤ) - ((n:ℤ)+2)).natAbs = G k * G (n + 2 - k) := by
        intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Nat.castEmbedding_apply]
        congr 2 <;> omega
      rw [Finset.sum_congr rfl e] at h
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
      have e3 : ((0:ℤ) - ((n:ℤ)+2)).natAbs = n + 2 := by omega
      rw [e3] at h
      have e4 : ∀ j ∈ Finset.range (n+1), G (j+1) * G (n + 2 - (j+1)) = G (j+1) * G (n - j + 1) := by
        intro j hj; simp only [Finset.mem_range] at hj; congr 2; omega
      rw [Finset.sum_congr rfl e4] at h
      have e5 : n + 2 - (n + 2) = 0 := by omega
      have e6 : n + 2 - 0 = n + 2 := by omega
      simp only [e5, e6] at h
      rw [hcdef]
      linarith
    have P : ∀ n : ℕ, (catalan n : ℝ) * G 1 ^ (n+1) ≤ c ^ n * G (n+1) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        cases n with
        | zero => simp
        | succ n =>
          rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n - i))]
          push_cast
          rw [Finset.sum_mul]
          calc ∑ j ∈ Finset.range (n+1), (catalan j : ℝ) * catalan (n - j) * G 1 ^ (n+1+1)
              ≤ ∑ j ∈ Finset.range (n+1), c ^ n * (G (j+1) * G (n - j + 1)) := by
                apply Finset.sum_le_sum
                intro j hj
                simp only [Finset.mem_range] at hj
                have h1 := ih j (by omega)
                have h2 := ih (n - j) (by omega)
                have ep : c ^ n = c ^ j * c ^ (n - j) := by rw [← pow_add]; congr 1; omega
                have eg : G 1 ^ (n+1+1) = G 1 ^ (j+1) * G 1 ^ (n - j + 1) := by
                  rw [← pow_add]; congr 1; omega
                rw [ep, eg]
                calc (catalan j : ℝ) * catalan (n - j) * (G 1 ^ (j+1) * G 1 ^ (n - j + 1))
                    = ((catalan j : ℝ) * G 1 ^ (j+1)) * ((catalan (n - j) : ℝ) * G 1 ^ (n - j + 1)) := by
                      ring
                  _ ≤ (c ^ j * G (j+1)) * (c ^ (n-j) * G (n - j + 1)) := by
                    apply mul_le_mul h1 h2
                      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hG 1).le _))
                      (mul_nonneg (pow_nonneg hc.le _) (hG _).le)
                  _ = _ := by ring
            _ = c ^ n * ∑ j ∈ Finset.range (n+1), G (j+1) * G (n - j + 1) := by rw [Finset.mul_sum]
            _ ≤ c ^ n * (c * G (n+2)) := by
                apply mul_le_mul_of_nonneg_left (hrec n) (pow_nonneg hc.le _)
            _ = c ^ (n+1) * G (n+1+1) := by ring
    intro n
    have := P n
    rw [g0, g1]
    change (catalan n : ℝ) * G 1 ^ (n+1) / c ^ n ≤ G (n+1)
    rw [div_le_iff₀ (pow_pos hc n)]
    linarith
