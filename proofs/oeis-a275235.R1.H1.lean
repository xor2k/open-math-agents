import OMAReductions.R_oeis_a275235_R1
import Mathlib

namespace W275

def pchk (q : ℕ) : Bool := 2 ≤ q && (List.range 170).all (fun m => m < 2 || q < m*m || q % m != 0)

lemma pchk_sound (q : ℕ) (h : pchk q = true) (hq : q < 28900) : q.Prime := by
  unfold pchk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hp
  have h1 : q ≠ 1 := by omega
  have hm := Nat.minFac_sq_le_self (by omega : 0 < q) hp
  have hmp := Nat.minFac_prime h1
  have hm2 := hmp.two_le
  have hlt : q.minFac < 170 := by nlinarith
  have := hall _ hlt
  have hd := Nat.minFac_dvd q
  rcases this with (h | h) | h
  · omega
  · nlinarith
  · exact h (Nat.mod_eq_zero_of_dvd hd)


def c (lo len G : ℕ) : Bool :=
  (List.range len).all fun i => (List.range G).any fun d => pchk (lo + i + 1 + d)

lemma c_sound (lo len G : ℕ) (h : c lo len G = true) (hb : lo + len + G < 28900) :
    ∀ n, lo ≤ n → n < lo + len → ∃ p, p.Prime ∧ n < p ∧ p ≤ n + G := by
  intro n h1 h2
  unfold c at h
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨d, hd, hp⟩ := h (n - lo) (by omega)
  refine ⟨lo + (n - lo) + 1 + d, pchk_sound _ hp (by omega), by omega, by omega⟩

lemma logb (n k : ℕ) (h : 2 ^ k ≤ n) : (k : ℝ) * 0.6931471803 < Real.log n ∨ k = 0 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact Or.inr hk
  left
  have h0 : (0:ℝ) < 2 ^ k := by positivity
  have : Real.log ((2:ℝ) ^ k) ≤ Real.log n := Real.log_le_log h0 (by exact_mod_cast h)
  rw [Real.log_pow] at this
  have := Real.log_two_gt_d9
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  nlinarith

lemma fin (k G lo len : ℕ) (hlo : 2 ^ k ≤ lo) (hk : 0 < k) (hG : (G : ℝ) < ((k : ℝ) * 0.6931471803) ^ 2)
    (h : c lo len G = true) (hb : lo + len + G < 28900) :
    ∀ n, lo ≤ n → n < lo + len → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 := by
  intro n h1 h2
  obtain ⟨p, hp, h3, h4⟩ := c_sound lo len G h hb n h1 h2
  refine ⟨p, hp, h3, ?_⟩
  rcases logb n k (le_trans hlo h1) with hl | hl
  · have h4' : (p : ℝ) ≤ n + G := by exact_mod_cast h4
    have hpos : (0:ℝ) ≤ (k : ℝ) * 0.6931471803 := by positivity
    have : ((k : ℝ) * 0.6931471803) ^ 2 < Real.log n ^ 2 := by
      exact pow_lt_pow_left₀ hl hpos (by norm_num)
    linarith
  · omega

lemma k3 : c 8 8 4 = true := by decide +kernel
lemma k4 : c 16 16 7 = true := by decide +kernel
lemma k5 : c 32 32 12 = true := by decide +kernel
lemma k6 : c 64 64 17 = true := by decide +kernel
lemma k7 : c 128 128 23 = true := by decide +kernel
lemma k8 : c 256 256 30 = true := by decide +kernel
lemma k9 : c 512 512 38 = true := by decide +kernel
lemma k10a : c 1024 512 48 = true := by decide +kernel
lemma k10b : c 1536 512 48 = true := by decide +kernel
lemma k11a : c 2048 500 58 = true := by decide +kernel
lemma k11b : c 2548 453 58 = true := by decide +kernel

end W275

theorem OMA.solution : OMA.R_oeis_a275235_R1.H1 := by
  unfold OMA.R_oeis_a275235_R1.H1
  intro n h1 h2
  rcases (show (8 ≤ n ∧ n < 16) ∨ (16 ≤ n ∧ n < 32) ∨ (32 ≤ n ∧ n < 64) ∨ (64 ≤ n ∧ n < 128) ∨
      (128 ≤ n ∧ n < 256) ∨ (256 ≤ n ∧ n < 512) ∨ (512 ≤ n ∧ n < 1024) ∨ (1024 ≤ n ∧ n < 1536) ∨
      (1536 ≤ n ∧ n < 2048) ∨ (2048 ≤ n ∧ n < 2548) ∨ (2548 ≤ n ∧ n < 3001) by omega) with
    h | h | h | h | h | h | h | h | h | h | h
  · exact W275.fin 3 4 8 8 (by norm_num) (by norm_num) (by norm_num) W275.k3 (by norm_num) n h.1 h.2
  · exact W275.fin 4 7 16 16 (by norm_num) (by norm_num) (by norm_num) W275.k4 (by norm_num) n h.1 h.2
  · exact W275.fin 5 12 32 32 (by norm_num) (by norm_num) (by norm_num) W275.k5 (by norm_num) n h.1 h.2
  · exact W275.fin 6 17 64 64 (by norm_num) (by norm_num) (by norm_num) W275.k6 (by norm_num) n h.1 h.2
  · exact W275.fin 7 23 128 128 (by norm_num) (by norm_num) (by norm_num) W275.k7 (by norm_num) n h.1 h.2
  · exact W275.fin 8 30 256 256 (by norm_num) (by norm_num) (by norm_num) W275.k8 (by norm_num) n h.1 h.2
  · exact W275.fin 9 38 512 512 (by norm_num) (by norm_num) (by norm_num) W275.k9 (by norm_num) n h.1 h.2
  · exact W275.fin 10 48 1024 512 (by norm_num) (by norm_num) (by norm_num) W275.k10a (by norm_num) n h.1 h.2
  · exact W275.fin 10 48 1536 512 (by norm_num) (by norm_num) (by norm_num) W275.k10b (by norm_num) n h.1 h.2
  · exact W275.fin 11 58 2048 500 (by norm_num) (by norm_num) (by norm_num) W275.k11a (by norm_num) n h.1 h.2
  · exact W275.fin 11 58 2548 453 (by norm_num) (by norm_num) (by norm_num) W275.k11b (by norm_num) n h.1 h.2
