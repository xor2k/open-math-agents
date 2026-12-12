import OMAStatements.S_mo_194480
import Mathlib

namespace OMA.Helper
open Finset OMA.S_mo_194480

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def G (r : K) (k : ℤ) : K :=
  if 0 < k then r ^ (k.natAbs - 1) / 2 else -(r ^ k.natAbs) / 2

lemma G_succ (r : K) (k : ℤ) :
    G r (k+1) - G r k = plancherelMellin r k := by
  unfold G plancherelMellin
  rcases lt_trichotomy k 0 with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have e : k.natAbs - 1 = (k+1).natAbs := by omega
    have e2 : k.natAbs = (k+1).natAbs + 1 := by omega
    rw [e, e2, pow_succ]; ring
  · subst h; norm_num
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
    have e : (k+1).natAbs - 1 = (k.natAbs - 1) + 1 := by omega
    rw [e, pow_succ]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_Icc_succ (f : ℤ → K) (N : ℕ) :
    ∑ i ∈ Icc (-((N+1 : ℕ) : ℤ)) ((N+1 : ℕ) : ℤ), f i =
      ∑ i ∈ Icc (-(N : ℤ)) N, f i + f (N+1) + f (-(N+1)) := by
  have : Icc (-((N+1 : ℕ) : ℤ)) ((N+1 : ℕ) : ℤ) =
      insert (-((N:ℤ)+1)) (insert ((N:ℤ)+1) (Icc (-(N : ℤ)) N)) := by
    ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
  rw [this, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
    sum_insert (by simp only [mem_Icc]; omega)]
  ring

lemma window (r : K) (j : ℤ) (N : ℕ) :
    ∑ i ∈ Icc (-(N : ℤ)) N, plancherelMellin r (i + j) = G r (j + N + 1) - G r (j - N) := by
  induction N with
  | zero => simp; exact (G_succ r j).symm
  | succ N ih =>
    rw [sum_Icc_succ, ih]
    have h1 := G_succ r (j + N + 1)
    have h2 := G_succ r (j - (N+1))
    have e1 : (N:ℤ) + 1 + j = j + N + 1 := by ring
    have e2 : -((N:ℤ) + 1) + j = j - (N + 1) := by ring
    have e3 : j - ((N:ℤ) + 1) + 1 = j - N := by ring
    rw [e3] at h2
    rw [e1, e2]; push_cast
    have e4 : j + ((N:ℤ) + 1) + 1 = j + N + 1 + 1 := by ring
    rw [e4]
    linear_combination -h1 - h2

lemma part1 (r : K) (n : ℤ) :
    (1 + r ^ 2) * plancherelMellin r n -
        r * (plancherelMellin r (n - 1) + plancherelMellin r (n + 1)) =
      if n = 0 then 1 + r else if n.natAbs = 1 then -(1 + r) / 2 else 0 := by
  unfold plancherelMellin
  rcases lt_trichotomy n 0 with h | h | h
  · rcases eq_or_lt_of_le (show n ≤ -1 by omega) with h1 | h1
    · subst h1; norm_num; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      have e1 : (n-1).natAbs - 1 = (n.natAbs - 1) + 1 := by omega
      have e2 : n.natAbs - 1 = ((n+1).natAbs - 1) + 1 := by omega
      rw [e1, e2]; ring
  · subst h; norm_num; ring
  · rcases eq_or_lt_of_le (show 1 ≤ n by omega) with h1 | h1
    · subst h1; norm_num; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      have e1 : (n+1).natAbs - 1 = (n.natAbs - 1) + 1 := by omega
      have e2 : n.natAbs - 1 = ((n-1).natAbs - 1) + 1 := by omega
      rw [e1, e2]; ring

lemma small_eq_zero (x : K) (h : ∀ ε : K, 0 < ε → |x| < ε) : x = 0 := by
  by_contra hx
  exact lt_irrefl _ (h |x| (abs_pos.mpr hx))

lemma homog [Archimedean K] (r : K) (hr : |r| < 1) (D : ℤ → K)
    (hD : ∀ k, (1 + r^2) * D k - r * (D (k-1) + D (k+1)) = 0)
    (hv : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |D n| < ε) (n : ℤ) : D n = 0 := by
  have hr1 : |r| ≤ 1 := hr.le
  have hE : ∀ k, D (k+1) - r * D k = r * (D (k + 1 + 1) - r * D (k+1)) := by
    intro k; have := hD (k+1); simp only [add_sub_cancel_right] at this
    linear_combination this
  have hEt : ∀ (t : ℕ) k, D (k+1) - r * D k = r ^ t * (D (k + t + 1) - r * D (k + t)) := by
    intro t; induction t with
    | zero => intro k; simp
    | succ t ih =>
      intro k; rw [ih k, hE (k + t)]
      have e1 : k + ((t+1 : ℕ) : ℤ) = k + t + 1 := by push_cast; ring
      rw [e1]; ring
  have hE0 : ∀ k, D (k+1) - r * D k = 0 := by
    intro k
    apply small_eq_zero
    intro ε hε
    obtain ⟨N, hN⟩ := hv (ε/2) (by positivity)
    rw [hEt (N + k.natAbs) k, abs_mul, abs_pow]
    have h1 := hN (k + ((N + k.natAbs : ℕ) : ℤ) + 1) (by omega)
    have h2 := hN (k + ((N + k.natAbs : ℕ) : ℤ)) (by omega)
    have h3 : |r| ^ (N + k.natAbs) ≤ 1 := pow_le_one₀ (abs_nonneg r) hr1
    have h4 : |D (k + ((N + k.natAbs : ℕ) : ℤ) + 1) - r * D (k + ((N + k.natAbs : ℕ) : ℤ))| < ε := by
      calc _ ≤ |D (k + ((N + k.natAbs : ℕ) : ℤ) + 1)| + |r * D (k + ((N + k.natAbs : ℕ) : ℤ))| :=
            abs_sub _ _
        _ < ε := by
          rw [abs_mul]
          nlinarith [abs_nonneg r, abs_nonneg (D (k + ((N + k.natAbs : ℕ) : ℤ)))]
    calc _ ≤ 1 * |D (k + ((N + k.natAbs : ℕ) : ℤ) + 1) - r * D (k + ((N + k.natAbs : ℕ) : ℤ))| :=
          mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      _ < ε := by rw [one_mul]; exact h4
  have hDt : ∀ (t : ℕ) k, D k = r ^ t * D (k - t) := by
    intro t; induction t with
    | zero => intro k; simp
    | succ t ih =>
      intro k; rw [ih k]
      have := hE0 (k - ((t+1 : ℕ) : ℤ))
      rw [show k - ((t+1 : ℕ) : ℤ) + 1 = k - t by push_cast; ring] at this
      rw [pow_succ]; linear_combination r ^ t * this
  apply small_eq_zero
  intro ε hε
  obtain ⟨N, hN⟩ := hv ε hε
  rw [hDt (N + n.natAbs) n, abs_mul, abs_pow]
  have h1 := hN (n - ((N + n.natAbs : ℕ) : ℤ)) (by omega)
  have h3 : |r| ^ (N + n.natAbs) ≤ 1 := pow_le_one₀ (abs_nonneg r) hr1
  calc _ ≤ 1 * |D (n - ((N + n.natAbs : ℕ) : ℤ))| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    _ < ε := by rw [one_mul]; exact h1

lemma part2 [Archimedean K] (r : K) (hr : |r| < 1) (M : ℤ → K)
    (hM : ∀ n : ℤ, (1 + r ^ 2) * M n - r * (M (n - 1) + M (n + 1)) =
      if n = 0 then 1 + r else if n.natAbs = 1 then -(1 + r) / 2 else 0)
    (hv : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |M n| < ε) (n : ℤ) :
    M n = plancherelMellin r n := by
  have hμ : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |plancherelMellin r n| < ε := by
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hε hr
    refine ⟨N0 + 1, fun n hn => ?_⟩
    unfold plancherelMellin
    rw [if_neg (by omega), abs_mul, abs_pow]
    have h1 : |(-(1 - r) / 2)| ≤ 1 := by
      rw [abs_le]; have := abs_lt.mp hr; constructor <;> linarith
    have h2 : |r| ^ (n.natAbs - 1) ≤ |r| ^ N0 :=
      pow_le_pow_of_le_one (abs_nonneg r) hr.le (by omega)
    calc |(-(1 - r) / 2)| * |r| ^ (n.natAbs - 1) ≤ 1 * |r| ^ N0 :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ < ε := by rw [one_mul]; exact hN0
  have := homog r hr (fun k => M k - plancherelMellin r k)
    (fun k => by have h1 := hM k; have h2 := part1 r k; linear_combination h1 - h2)
    (fun ε hε => by
      obtain ⟨N1, h1⟩ := hv (ε/2) (by positivity)
      obtain ⟨N2, h2⟩ := hμ (ε/2) (by positivity)
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have a := h1 n (by omega)
      have b := h2 n (by omega)
      calc _ ≤ |M n| + |plancherelMellin r n| := abs_sub _ _
        _ < ε := by linarith) n
  linear_combination this

lemma part3 (r : K) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), plancherelMellin r n = r ^ N := by
  have := window r 0 N
  simp only [add_zero, zero_add, zero_sub] at this
  rw [this]
  unfold G
  rw [if_pos (by omega), if_neg (by omega)]
  have e1 : ((N:ℤ) + 1).natAbs - 1 = N := by omega
  have e2 : (-(N:ℤ)).natAbs = N := by omega
  rw [e1, e2]; ring

lemma T_eq (r : K) (j : ℤ) (N : ℕ) :
    ∑ i ∈ Icc (-((N+1:ℕ) : ℤ)) ((N+1 : ℕ):ℤ), macdonaldCoeff r (N+1) i * plancherelMellin r (i + j) =
      (1 - r) * (G r (j + N + 1) - G r (j - N)) + plancherelMellin r (N + 1 + j)
        + plancherelMellin r (-(N+1) + j) := by
  rw [sum_Icc_succ, ← window, mul_sum]
  have hA : macdonaldCoeff r (N+1) ((N:ℤ)+1) = 1 := by
    unfold macdonaldCoeff; rw [if_neg (by omega), if_pos (by omega)]
  have hB : macdonaldCoeff r (N+1) (-((N:ℤ)+1)) = 1 := by
    unfold macdonaldCoeff; rw [if_neg (by omega), if_pos (by omega)]
  rw [hA, hB, one_mul, one_mul]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [mem_Icc] at hi
  have : macdonaldCoeff r (N+1) i = 1 - r := by
    unfold macdonaldCoeff; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [this]

noncomputable def T (r : K) (n : ℕ) (j : ℤ) : K :=
  ∑ i ∈ Icc (-(n : ℤ)) n, macdonaldCoeff r n i * plancherelMellin r (i + j)

lemma T_zero (r : K) (n : ℕ) (j : ℤ) (hn : 0 < n) (hj : j.natAbs < n) : T r n j = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  unfold T
  rw [T_eq]
  unfold G plancherelMellin
  rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have e1 : ((N:ℤ) + 1 + j).natAbs - 1 = (j + N + 1).natAbs - 1 := by omega
  have e2 : (-((N:ℤ) + 1) + j).natAbs - 1 = (j - N).natAbs := by omega
  rw [e1, e2]; ring

lemma T_ends (r : K) (n : ℕ) (hn : 0 < n) : T r n n + T r n (-n) = 1 + r := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  unfold T
  rw [T_eq, T_eq]
  unfold G plancherelMellin
  push_cast
  split_ifs <;> try omega
  have e1 : ((N:ℤ) + 1 + N + 1).natAbs - 1 = 2 * N + 1 := by omega
  have e2 : (-((N:ℤ) + 1) - N).natAbs = 2 * N + 1 := by omega
  have e3 : ((N:ℤ) + 1 - N).natAbs - 1 = 0 := by omega
  have e4 : (-((N:ℤ) + 1) + N + 1).natAbs = 0 := by omega
  have e5 : ((N:ℤ) + 1 + (N + 1)).natAbs - 1 = 2 * N + 1 := by omega
  have e6 : (-((N:ℤ) + 1) + -(N + 1)).natAbs - 1 = 2 * N + 1 := by omega
  simp only [e1, e2, e3, e4, e5, e6]
  ring_nf

omit [IsStrictOrderedRing K] [LinearOrder K] in
lemma mc_out (r : K) (n : ℕ) (k : ℤ) (h : n < k.natAbs) : macdonaldCoeff r n k = 0 := by
  unfold macdonaldCoeff
  split_ifs <;> first | rfl | omega

omit [IsStrictOrderedRing K] [LinearOrder K] in
lemma conv (r : K) (m n : ℕ) :
    plancherelPair r (m + n) (laurentMul (macdonaldCoeff r m) (macdonaldCoeff r n) m) =
      ∑ j ∈ Icc (-(m:ℤ)) m, macdonaldCoeff r m j * T r n j := by
  unfold plancherelPair laurentMul
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mem_Icc] at hj
  unfold T
  rw [mul_sum]
  rw [← sum_subset (s₁ := Icc (j - n) (j + n))]
  · apply sum_nbij' (fun k => k - j) (fun i => i + j)
    · intro a ha; simp only [mem_Icc] at ha ⊢; omega
    · intro a ha; simp only [mem_Icc] at ha ⊢; omega
    · intro a _; simp
    · intro a _; simp
    · intro a _; simp only [sub_add_cancel]; ring
  · intro a ha; simp only [mem_Icc] at ha ⊢; push_cast; omega
  · intro a ha hn
    simp only [mem_Icc] at ha hn
    rw [mc_out r n (a - j) (by omega)]; ring

omit [IsStrictOrderedRing K] [LinearOrder K] in
lemma swapT (r : K) (m n : ℕ) :
    ∑ j ∈ Icc (-(m:ℤ)) m, macdonaldCoeff r m j * T r n j =
      ∑ i ∈ Icc (-(n:ℤ)) n, macdonaldCoeff r n i * T r m i := by
  unfold T
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [add_comm i j]; ring

lemma part4 (r : K) (m n : ℕ) :
    plancherelPair r m (macdonaldCoeff r m) = (if m = 0 then 1 + r else 0) ∧
      plancherelPair r (m + n) (laurentMul (macdonaldCoeff r m) (macdonaldCoeff r n) m) =
        if m = n then (if m = 0 then (1 + r) ^ 2 else 1 + r) else 0 := by
  constructor
  · have : plancherelPair r m (macdonaldCoeff r m) = T r m 0 := by
      simp [plancherelPair, T]
    rw [this]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [T, macdonaldCoeff, plancherelMellin]
    · rw [if_neg (by omega)]; exact T_zero r m 0 h (by simp; omega)
  · rw [conv]
    rcases lt_trichotomy m n with h | h | h
    · rw [if_neg (by omega)]
      apply sum_eq_zero; intro j hj; rw [mem_Icc] at hj
      rw [T_zero r n j (by omega) (by omega), mul_zero]
    · subst h
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp [T, macdonaldCoeff, plancherelMellin]; ring
      · rw [if_pos rfl, if_neg (by omega)]
        obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
        rw [sum_Icc_succ, sum_eq_zero]
        · have hA : macdonaldCoeff r (N+1) ((N:ℤ)+1) = 1 := by
            unfold macdonaldCoeff; rw [if_neg (by omega), if_pos (by omega)]
          have hB : macdonaldCoeff r (N+1) (-((N:ℤ)+1)) = 1 := by
            unfold macdonaldCoeff; rw [if_neg (by omega), if_pos (by omega)]
          rw [hA, hB]
          have := T_ends r (N+1) h
          push_cast at this
          linear_combination this
        · intro j hj; rw [mem_Icc] at hj
          rw [T_zero r (N+1) j h (by omega), mul_zero]
    · rw [if_neg (by omega), swapT]
      apply sum_eq_zero; intro j hj; rw [mem_Icc] at hj
      rw [T_zero r m j (by omega) (by omega), mul_zero]

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_194480.main := by
  refine ⟨fun r n => ?_, fun r hr M hM hv n => ?_, fun r N => ?_, fun r m n => ?_⟩
  · exact OMA.Helper.part1 r n
  · exact OMA.Helper.part2 r hr M hM hv n
  · exact OMA.Helper.part3 r N
  · exact OMA.Helper.part4 r m n
