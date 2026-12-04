import OMAStatements.S_mo_184529

open OMA.S_mo_184529

namespace OMA.Mo184529

lemma errors_le_length (x y : Stream) (n : ℕ) : errors x y n ≤ n := by
  induction n with
  | zero => simp [errors]
  | succ n ih =>
    rw [errors]
    split <;> omega

lemma errors_le_start (x y : Stream) (a n : ℕ)
    (h : ∀ i, a ≤ i → i < n → x i = y i) : errors x y n ≤ a := by
  induction n with
  | zero => simp [errors]
  | succ n ih =>
    by_cases hn : a ≤ n
    · have hp := ih (fun i hi hil => h i hi (by omega))
      rw [errors, if_pos (h n hn (by omega))]
      omega
    · have hp := errors_le_length x y (n + 1)
      omega

lemma length_le_errors_add_start (x y : Stream) (a n : ℕ)
    (h : ∀ i, a ≤ i → i < n → x i ≠ y i) : n ≤ errors x y n + a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : a ≤ n
    · have hp := ih (fun i hi hil => h i hi (by omega))
      rw [errors, if_neg (h n hn (by omega))]
      omega
    · omega

def endpoint : ℕ → ℕ
  | 0 => 0
  | k + 1 => 8 * endpoint k + 8

lemma endpoint_mono : StrictMono endpoint := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [endpoint]
  omega

lemma stage_le_endpoint (k : ℕ) : k ≤ endpoint k := by
  induction k with
  | zero => simp [endpoint]
  | succ k ih =>
    rw [endpoint]
    omega

lemma stage_unique {i k l : ℕ}
    (hk : endpoint k ≤ i ∧ i < endpoint (k + 1))
    (hl : endpoint l ≤ i ∧ i < endpoint (l + 1)) : k = l := by
  by_contra h
  rcases lt_or_gt_of_ne h with hkl | hlk
  · have hm := endpoint_mono.monotone (show k + 1 ≤ l by omega)
    omega
  · have hm := endpoint_mono.monotone (show l + 1 ≤ k by omega)
    omega

lemma common_swings (x y : Stream) : ∃ r, swings x r ∧ swings y r := by
  classical
  let stage : ℕ → ℕ := fun i =>
    if h : ∃ k, endpoint k ≤ i ∧ i < endpoint (k + 1) then
      Nat.find h
    else 0
  have hs (i k : ℕ) (ha : endpoint k ≤ i) (hb : i < endpoint (k + 1)) :
      stage i = k := by
    have hex : ∃ j, endpoint j ≤ i ∧ i < endpoint (j + 1) := ⟨k, ha, hb⟩
    simp only [stage, dif_pos hex]
    exact stage_unique (Nat.find_spec hex) ⟨ha, hb⟩
  let r : Stream := fun i =>
    if stage i % 4 = 0 then x i
    else if stage i % 4 = 1 then !x i
    else if stage i % 4 = 2 then y i
    else !y i
  have hl (z : Stream) (j : ℕ) (hj : j < 4)
      (hz : ∀ k i, k % 4 = j → endpoint k ≤ i → i < endpoint (k + 1) → z i = r i) :
      ∀ N : ℕ, ∃ n ≥ N, (errors z r n : ℝ) < (1/2 - 1/4) * n := by
    intro N
    let k := 4 * N + j
    refine ⟨endpoint (k + 1), ?_, ?_⟩
    · have hNk : N ≤ k + 1 := by dsimp [k]; omega
      exact hNk.trans (stage_le_endpoint (k + 1))
    · have hmod : k % 4 = j := by dsimp [k]; omega
      have hp := errors_le_start z r (endpoint k) (endpoint (k + 1))
        (fun i ha hb => hz k i hmod ha hb)
      have hp' : (errors z r (endpoint (k + 1)) : ℝ) ≤ (endpoint k : ℝ) := by
        exact_mod_cast hp
      have he : (endpoint (k + 1) : ℝ) = 8 * (endpoint k : ℝ) + 8 := by
        rw [endpoint]
        push_cast
        ring
      have hnon : 0 ≤ (endpoint k : ℝ) := by positivity
      linarith
  have hh (z : Stream) (j : ℕ) (hj : j < 4)
      (hz : ∀ k i, k % 4 = j → endpoint k ≤ i → i < endpoint (k + 1) → z i ≠ r i) :
      ∀ N : ℕ, ∃ n ≥ N, (1/2 + 1/4) * n < (errors z r n : ℝ) := by
    intro N
    let k := 4 * N + j
    refine ⟨endpoint (k + 1), ?_, ?_⟩
    · have hNk : N ≤ k + 1 := by dsimp [k]; omega
      exact hNk.trans (stage_le_endpoint (k + 1))
    · have hmod : k % 4 = j := by dsimp [k]; omega
      have hp := length_le_errors_add_start z r (endpoint k) (endpoint (k + 1))
        (fun i ha hb => hz k i hmod ha hb)
      have hp' : (endpoint (k + 1) : ℝ) ≤
          (errors z r (endpoint (k + 1)) : ℝ) + (endpoint k : ℝ) := by exact_mod_cast hp
      have he : (endpoint (k + 1) : ℝ) = 8 * (endpoint k : ℝ) + 8 := by
        rw [endpoint]
        push_cast
        ring
      have hnon : 0 ≤ (endpoint k : ℝ) := by positivity
      linarith
  refine ⟨r, ⟨1/4, by norm_num, hl x 0 (by decide) ?_, hh x 1 (by decide) ?_⟩,
    ⟨1/4, by norm_num, hl y 2 (by decide) ?_, hh y 3 (by decide) ?_⟩⟩
  · intro k i hm ha hb
    simp [r, hs i k ha hb, hm]
  · intro k i hm ha hb
    simp [r, hs i k ha hb, hm]
  · intro k i hm ha hb
    simp [r, hs i k ha hb, hm]
  · intro k i hm ha hb
    simp [r, hs i k ha hb, hm]

lemma constant_errors (z : Stream) (n : ℕ) :
    errors (fun _ => false) z n + errors (fun _ => true) z n = n := by
  induction n with
  | zero => simp [errors]
  | succ n ih =>
    rw [errors, errors]
    cases z n <;> simp <;> omega

end OMA.Mo184529

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184529.main) := by
  rintro ⟨enc, dec, h⟩
  obtain ⟨r, hf, ht⟩ := OMA.Mo184529.common_swings
    (enc (fun _ => false)) (enc (fun _ => true))
  obtain ⟨df, hdf, Nf, hNf⟩ := h (fun _ => false) r hf
  obtain ⟨dt, hdt, Nt, hNt⟩ := h (fun _ => true) r ht
  let n := Nf + Nt + 1
  have hfn := hNf n (by dsimp [n]; omega)
  have htn := hNt n (by dsimp [n]; omega)
  have he : (errors (fun _ => false) (dec r) n : ℝ) +
      (errors (fun _ => true) (dec r) n : ℝ) = (n : ℝ) := by
    exact_mod_cast OMA.Mo184529.constant_errors (dec r) n
  have hn : (0 : ℝ) < n := by
    have hn' : 0 < n := by dsimp [n]; omega
    exact_mod_cast hn'
  have hpf := mul_pos hdf hn
  have hpt := mul_pos hdt hn
  nlinarith
