import OMAStatements.S_mo_218359
import Mathlib

namespace OMA.P218359
open OMA.S_mo_218359

lemma sum_id (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (i:ℝ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma sum_sq (n : ℕ) : 6 * ∑ i ∈ Finset.range n, (i:ℝ)^2 = (n - 1) * n * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma mem_sites (n : ℕ) (x : ℤ) : x ∈ sites n ↔ 0 < x ∧ x < (n:ℤ) := Finset.mem_Ioo

lemma mem_Ico0 (n : ℕ) (x : ℤ) : x ∈ Finset.Ico (0:ℤ) n ↔ 0 ≤ x ∧ x < (n:ℤ) := Finset.mem_Ico

lemma sites_sum (n : ℕ) (f : ℤ → ℝ) (h0 : f 0 = 0) :
    ∑ i ∈ sites n, f i = ∑ i ∈ Finset.range n, f (i:ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sites]
  have h1 : Finset.Ico (0:ℤ) n = insert 0 (sites n) := by
    ext x; simp only [mem_sites, mem_Ico0, Finset.mem_insert]; constructor <;> intro h <;> omega
  have h2 : ∑ i ∈ Finset.Ico (0:ℤ) n, f i = ∑ i ∈ Finset.range n, f (i:ℤ) := by
    rw [Finset.range_eq_Ico]
    have : Finset.Ico (0:ℤ) n = (Finset.Ico 0 n).map Nat.castEmbedding := by
      ext x; simp only [mem_Ico0, Finset.mem_Ico, Finset.mem_map, Nat.castEmbedding_apply]
      constructor
      · intro hx; exact ⟨x.toNat, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [this, Finset.sum_map]; rfl
  rw [← h2, h1, Finset.sum_insert (by simp [sites]), h0, zero_add]

theorem part2 : ∀ n : ℕ, 6*totalWeight n=(n:ℝ)*(n-1)*(n+1) := by
  intro n
  unfold totalWeight
  rw [sites_sum n (fun i => weight n i) (by simp [weight])]
  simp only [weight, Int.cast_natCast]
  have h : ∀ i : ℕ, (i:ℝ) * ((n:ℝ) - i) = (n:ℝ) * i - (i:ℝ)^2 := fun i => by ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have a := sum_id n
  have b := sum_sq n
  linear_combination (3 * (n:ℝ)) * a - b

theorem part3 : ∀ n : ℕ, n ≤ 2 → ∀ u : State,
      ∃ l : List ℤ, follows (greedy n) u l ∧ sorted n (run u l) ∧ l.length ≤ 1 := by
  intro n hn u
  by_cases hs : sorted n u
  · exact ⟨[], trivial, hs, by simp⟩
  · have hmem : ∀ j ∈ sites n, j = 1 := by
      intro j hj; simp only [sites, Finset.mem_Ioo] at hj; omega
    simp only [sorted, not_forall, not_le] at hs
    obtain ⟨i, hi, hg⟩ := hs
    have hi1 := hmem i hi
    subst hi1
    refine ⟨[1], ⟨⟨⟨hi, hg⟩, ?_⟩, trivial⟩, ?_, by simp⟩
    · intro j hj; rw [hmem j hj]; simp
    · intro j hj; rw [hmem j hj]
      simp only [run, gap, step]; norm_num
      linarith

def mk (a b c d : ℝ) : State := fun k =>
  if k = 0 then a else if k = 1 then b else if k = 2 then c else if k = 3 then d else 0

lemma step1 (a b c d : ℝ) : step (mk a b c d) 1 = mk ((a+b-1)/2) ((a+b+1)/2) c d := by
  funext j; simp only [step, mk]; split_ifs <;> first | rfl | omega

lemma step2 (a b c d : ℝ) : step (mk a b c d) 2 = mk a ((b+c-1)/2) ((b+c+1)/2) d := by
  funext j; simp only [step, mk]; split_ifs <;> first | rfl | omega

lemma step3 (a b c d : ℝ) : step (mk a b c d) 3 = mk a b ((c+d-1)/2) ((c+d+1)/2) := by
  funext j; simp only [step, mk]; split_ifs <;> first | rfl | omega

lemma gap1 (a b c d : ℝ) : gap (mk a b c d) 1 = a - b + 1 := by simp [gap, mk]
lemma gap2 (a b c d : ℝ) : gap (mk a b c d) 2 = b - c + 1 := by simp [gap, mk]
lemma gap3 (a b c d : ℝ) : gap (mk a b c d) 3 = c - d + 1 := by simp [gap, mk]

lemma sites4 : sites 4 = {1, 2, 3} := by
  ext x; simp only [sites, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]; omega

theorem part4 : ∃ u : State, ∃ g l : List ℤ, (∀ k, ∃ z : ℤ, u k=z) ∧ follows (greedy 4) u g ∧
      sorted 4 (run u g) ∧ follows (legal 4) u l ∧ sorted 4 (run u l) ∧ l.length < g.length := by
  refine ⟨mk (-2) 0 (-2) (-3), [2, 3, 2, 1], [3, 2, 3], ?_, ?_, ?_, ?_, ?_, by simp⟩
  · intro k; simp only [mk]; split_ifs
    exacts [⟨-2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-2, by norm_num⟩, ⟨-3, by norm_num⟩, ⟨0, by norm_num⟩]
  · simp only [follows, greedy, legal, sites4, step1, step2, step3, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, gap1, gap2, gap3]
    norm_num
  · simp only [sorted, run, sites4, step1, step2, step3, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, gap1, gap2, gap3]
    norm_num
  · simp only [follows, legal, sites4, step1, step2, step3, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, gap1, gap2, gap3]
    norm_num
  · simp only [sorted, run, sites4, step1, step2, step3, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, gap1, gap2, gap3]
    norm_num

end OMA.P218359

namespace OMA.P218359
open OMA.S_mo_218359

noncomputable def gg (n : ℕ) (j : ℕ) : ℝ := (j:ℝ) * ((n:ℝ) - j) / 2

noncomputable def PP (n : ℕ) (u : State) (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, u (k:ℤ) + gg n j

def Cvx (n : ℕ) (q : ℕ → ℝ) : Prop := ∀ k : ℕ, k + 2 ≤ n → 2 * q (k+1) ≤ q k + q (k+2)

lemma gapP (n : ℕ) (u : State) (k : ℕ) :
    gap u ((k:ℤ)+1) = 2 * PP n u (k+1) - PP n u k - PP n u (k+2) := by
  have h : ((k:ℤ)+1-1) = k := by ring
  simp only [PP, gg, gap, Finset.sum_range_succ, h]
  push_cast
  ring

lemma gg_second (n k : ℕ) : 2 * gg n (k+1) - gg n k - gg n (k+2) = 1 := by
  simp only [gg]; push_cast; ring

lemma stepP (n : ℕ) (u : State) (k : ℕ) (j : ℕ) :
    PP n (step u ((k:ℤ)+1)) j = PP n u j - (if j = k+1 then gap u ((k:ℤ)+1) / 2 else 0) := by
  have h : ((k:ℤ)+1-1) = k := by ring
  have key : ∑ x ∈ Finset.range j, step u ((k:ℤ)+1) (x:ℤ) =
      ∑ x ∈ Finset.range j, u (x:ℤ) - (if j = k+1 then gap u ((k:ℤ)+1) / 2 else 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [step, gap, h]
      by_cases hjk : j = k
      · subst hjk
        simp
        ring
      · by_cases hjk1 : j = k + 1
        · subst hjk1
          simp
          push_cast
          ring
        · have h1 : ¬ ((j:ℤ) = k) := by omega
          have h2 : ¬ ((j:ℤ) = k + 1) := by omega
          have h3 : ¬ (j + 1 = k + 1) := by omega
          simp [h1, h2, h3, hjk1, hjk]
  simp only [PP]
  rw [key]
  ring

lemma mem_sites_iff (n : ℕ) (i : ℤ) : i ∈ sites n ↔ ∃ k : ℕ, i = (k:ℤ)+1 ∧ k + 2 ≤ n := by
  rw [mem_sites]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(i-1).toNat, by omega, by omega⟩
  · rintro ⟨k, rfl, hk⟩
    omega

end OMA.P218359

namespace OMA.P218359
open OMA.S_mo_218359

noncomputable def Env (n : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  sSup {y | ∃ q : ℕ → ℝ, Cvx n q ∧ (∀ k ≤ n, q k ≤ f k) ∧ q j = y}

lemma env_set_nonempty (n : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    {y | ∃ q : ℕ → ℝ, Cvx n q ∧ (∀ k ≤ n, q k ≤ f k) ∧ q j = y}.Nonempty := by
  refine ⟨-(∑ k ∈ Finset.range (n+1), |f k|),
    fun _ => -(∑ k ∈ Finset.range (n+1), |f k|), ?_, ?_, rfl⟩
  · intro k hk; linarith
  · intro k hk
    have h1 : |f k| ≤ ∑ k ∈ Finset.range (n+1), |f k| :=
      Finset.single_le_sum (f := fun k => |f k|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have h2 := neg_abs_le (f k)
    linarith

lemma env_set_bdd (n : ℕ) (f : ℕ → ℝ) (j : ℕ) (hj : j ≤ n) :
    BddAbove {y | ∃ q : ℕ → ℝ, Cvx n q ∧ (∀ k ≤ n, q k ≤ f k) ∧ q j = y} := by
  refine ⟨f j, ?_⟩
  rintro y ⟨q, _, hq, rfl⟩
  exact hq j hj

lemma env_le (n : ℕ) (f : ℕ → ℝ) (j : ℕ) (hj : j ≤ n) : Env n f j ≤ f j := by
  apply csSup_le (env_set_nonempty n f j)
  rintro y ⟨q, _, hq, rfl⟩
  exact hq j hj

lemma le_env (n : ℕ) (f : ℕ → ℝ) (q : ℕ → ℝ) (hc : Cvx n q) (hq : ∀ k ≤ n, q k ≤ f k)
    (j : ℕ) (hj : j ≤ n) : q j ≤ Env n f j :=
  le_csSup (env_set_bdd n f j hj) ⟨q, hc, hq, rfl⟩

lemma env_cvx (n : ℕ) (f : ℕ → ℝ) : Cvx n (Env n f) := by
  intro k hk
  have : Env n f (k+1) ≤ (Env n f k + Env n f (k+2)) / 2 := by
    apply csSup_le (env_set_nonempty n f (k+1))
    rintro y ⟨q, hc, hq, rfl⟩
    have h1 := le_env n f q hc hq k (by omega)
    have h2 := le_env n f q hc hq (k+2) hk
    have h3 := hc k hk
    linarith
  linarith

def Inv (n : ℕ) (f0 : ℕ → ℝ) (u : State) : Prop :=
  ∀ k ≤ n, Env n f0 k ≤ PP n u k ∧ PP n u k ≤ f0 k

noncomputable def Phi (n : ℕ) (f0 : ℕ → ℝ) (u : State) : ℝ :=
  2 * ∑ k ∈ Finset.range (n+1), (PP n u k - Env n f0 k)

lemma inv_step (n : ℕ) (f0 : ℕ → ℝ) (u : State) (hI : Inv n f0 u) (i : ℤ) (hl : legal n u i) :
    Inv n f0 (step u i) := by
  obtain ⟨hs, hg⟩ := hl
  obtain ⟨k, rfl, hk⟩ := (mem_sites_iff n i).1 hs
  intro j hj
  rw [stepP]
  obtain ⟨h1, h2⟩ := hI j hj
  split_ifs with hjk
  · subst hjk
    have hp := gapP n u k
    have e1 := (hI k (by omega)).1
    have e2 := (hI (k+2) hk).1
    have hc := env_cvx n f0 k hk
    constructor <;> linarith
  · simp only [sub_zero]; exact ⟨h1, h2⟩

lemma phi_step (n : ℕ) (f0 : ℕ → ℝ) (u : State) (k : ℕ) (hk : k + 2 ≤ n) :
    Phi n f0 (step u ((k:ℤ)+1)) = Phi n f0 u - gap u ((k:ℤ)+1) := by
  simp only [Phi, stepP]
  have : ∑ j ∈ Finset.range (n+1),
      (PP n u j - (if j = k+1 then gap u ((k:ℤ)+1) / 2 else 0) - Env n f0 j)
     = ∑ j ∈ Finset.range (n+1), (PP n u j - Env n f0 j) -
       ∑ j ∈ Finset.range (n+1), (if j = k+1 then gap u ((k:ℤ)+1) / 2 else 0) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
  rw [this, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
  ring

lemma phi_nonneg (n : ℕ) (f0 : ℕ → ℝ) (u : State) (hI : Inv n f0 u) : 0 ≤ Phi n f0 u := by
  unfold Phi
  have : 0 ≤ ∑ k ∈ Finset.range (n+1), (PP n u k - Env n f0 k) := by
    apply Finset.sum_nonneg
    intro k hk
    have := (hI k (by simp at hk; omega)).1
    linarith
  linarith

lemma sum_w (n : ℕ) : ∑ j ∈ Finset.range (n+1), (j:ℝ) * ((n:ℝ) - j) = totalWeight n := by
  unfold totalWeight
  rw [sites_sum n (fun i => weight n i) (by simp [weight]), Finset.sum_range_succ]
  simp [weight]

lemma gg_nonneg (n j : ℕ) (hj : j ≤ n) : 0 ≤ gg n j := by
  unfold gg
  have : (j:ℝ) ≤ n := by exact_mod_cast hj
  have : 0 ≤ (j:ℝ) * ((n:ℝ) - j) := mul_nonneg (by positivity) (by linarith)
  linarith

lemma phi_le (n : ℕ) (f0 : ℕ → ℝ) (u : State) (hI : Inv n f0 u) (M : ℝ) (hM : 0 ≤ M)
    (hmax : ∀ j ∈ sites n, gap u j ≤ M) : Phi n f0 u ≤ M * totalWeight n := by
  set q : ℕ → ℝ := fun j => PP n u j - M * gg n j with hq
  have hc : Cvx n q := by
    intro k hk
    have h1 := hmax ((k:ℤ)+1) ((mem_sites_iff n _).2 ⟨k, rfl, hk⟩)
    rw [gapP n u k] at h1
    have h2 := gg_second n k
    simp only [hq]
    nlinarith
  have hqf : ∀ k ≤ n, q k ≤ f0 k := by
    intro k hk
    have := (hI k hk).2
    have := gg_nonneg n k hk
    simp only [hq]
    nlinarith
  have hb : ∀ k ∈ Finset.range (n+1), PP n u k - Env n f0 k ≤ M * gg n k := by
    intro k hk
    have := le_env n f0 q hc hqf k (by simp at hk; omega)
    simp only [hq] at this
    linarith
  unfold Phi
  have := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at this
  have hs : ∑ k ∈ Finset.range (n+1), gg n k = totalWeight n / 2 := by
    rw [← sum_w]; unfold gg; rw [Finset.sum_div]
  rw [hs] at this
  linarith

noncomputable def Bf (W x : ℝ) : ℝ := 2 * W * Real.log (1 + x / W)

lemma Bf_nonneg (W x : ℝ) (hW : 0 < W) (hx : 0 ≤ x) : 0 ≤ Bf W x := by
  unfold Bf
  have : 0 ≤ Real.log (1 + x / W) := Real.log_nonneg (by have := div_nonneg hx hW.le; linarith)
  positivity

lemma Bf_step (W x M : ℝ) (hW : 0 < W) (hM : 1 < M) (hx : x ≤ M * W) (hx' : 0 ≤ x - M) :
    Bf W (x - M) + 1 ≤ Bf W x := by
  unfold Bf
  have ha : 0 < W + (x - M) := by linarith
  have hb : 0 < W + x := by linarith
  have e1 : 1 + (x - M)/W = (W + (x-M))/W := by field_simp
  have e2 : 1 + x/W = (W + x)/W := by field_simp
  rw [e1, e2, Real.log_div ha.ne' hW.ne', Real.log_div hb.ne' hW.ne']
  have key : M / (W + x) ≤ Real.log (W + x) - Real.log (W + (x - M)) := by
    rw [← Real.log_div hb.ne' ha.ne']
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    have e : 1 - ((W + x) / (W + (x - M)))⁻¹ = M / (W + x) := by
      field_simp; ring
    linarith
  have h2 : 1 ≤ 2 * W * (M / (W + x)) := by
    have : W + x ≤ 2 * W * M := by nlinarith
    rw [← mul_div_assoc, le_div_iff₀ hb]; linarith
  have h3 : 2 * W * (M / (W + x)) ≤ 2 * W * (Real.log (W + x) - Real.log (W + (x - M))) :=
    mul_le_mul_of_nonneg_left key (by linarith)
  nlinarith

lemma greedy_exists (n : ℕ) (u : State) (h : ¬ sorted n u) : ∃ i, greedy n u i := by
  simp only [sorted, not_forall, not_le] at h
  obtain ⟨i0, hi0, hg0⟩ := h
  obtain ⟨i1, hi1, hmax⟩ := Finset.exists_max_image (sites n) (gap u) ⟨i0, hi0⟩
  set F := (sites n).filter (fun j => gap u j = gap u i1) with hFdef
  have hF : F.Nonempty := ⟨i1, Finset.mem_filter.2 ⟨hi1, rfl⟩⟩
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 (F.min'_mem hF)
  refine ⟨F.min' hF, ⟨hm1, ?_⟩, fun j hj => ⟨?_, fun he => ?_⟩⟩
  · rw [hm2]; exact lt_of_lt_of_le hg0 (hmax i0 hi0)
  · rw [hm2]; exact hmax j hj
  · exact F.min'_le j (Finset.mem_filter.2 ⟨hj, he.trans hm2⟩)

lemma run_bound (n : ℕ) (f0 : ℕ → ℝ) (hW : 0 < totalWeight n) :
    ∀ N : ℕ, ∀ u, Inv n f0 u → Phi n f0 u < N →
      ∃ l : List ℤ, follows (greedy n) u l ∧ sorted n (run u l) ∧
        (l.length:ℝ) ≤ Bf (totalWeight n) (Phi n f0 u) := by
  intro N
  induction N with
  | zero =>
    intro u hI hP
    have := phi_nonneg n f0 u hI
    push_cast at hP
    linarith
  | succ N ih =>
    intro u hI hP
    by_cases hs : sorted n u
    · refine ⟨[], trivial, hs, ?_⟩
      simp only [List.length_nil, Nat.cast_zero]
      exact Bf_nonneg _ _ hW (phi_nonneg n f0 u hI)
    · obtain ⟨i, hi⟩ := greedy_exists n u hs
      obtain ⟨⟨hs', hg⟩, hmax⟩ := hi
      obtain ⟨k, rfl, hk⟩ := (mem_sites_iff n _).1 hs'
      have hI' := inv_step n f0 u hI _ ⟨hs', hg⟩
      have hph := phi_step n f0 u k hk
      have hle := phi_le n f0 u hI (gap u ((k:ℤ)+1)) (by linarith)
        (fun j hj => (hmax j hj).1)
      have hnn := phi_nonneg n f0 _ hI'
      obtain ⟨l, h1, h2, h3⟩ := ih (step u _) hI' (by rw [hph]; push_cast at hP; linarith)
      refine ⟨_ :: l, ⟨⟨⟨hs', hg⟩, hmax⟩, h1⟩, h2, ?_⟩
      simp only [List.length_cons]; push_cast
      have := Bf_step (totalWeight n) (Phi n f0 u) (gap u ((k:ℤ)+1)) hW hg hle
        (by rw [← hph]; exact hnn)
      rw [hph] at h3; linarith

end OMA.P218359

namespace OMA.P218359
open OMA.S_mo_218359

lemma absY (n : ℕ) (u : State) (σ : ℝ) (hu : ∀ k : ℕ, k < n → |u k| ≤ σ) (j : ℕ) (hj : j ≤ n) :
    -(2 * σ * ((j:ℝ) * ((n:ℝ) - j))) ≤
      (n:ℝ) * (∑ k ∈ Finset.range j, u (k:ℤ)) - j * (∑ k ∈ Finset.range n, u (k:ℤ)) ∧
    (n:ℝ) * (∑ k ∈ Finset.range j, u (k:ℤ)) - j * (∑ k ∈ Finset.range n, u (k:ℤ)) ≤
      2 * σ * ((j:ℝ) * ((n:ℝ) - j)) := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun k : ℕ => u (k:ℤ)) hj
  rw [← hsplit]
  set Y := ∑ k ∈ Finset.range j, u (k:ℤ)
  set Z := ∑ k ∈ Finset.Ico j n, u (k:ℤ)
  have hY : |Y| ≤ j * σ := by
    calc |Y| ≤ ∑ k ∈ Finset.range j, |u (k:ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range j, σ := Finset.sum_le_sum (fun k hk => hu k (by simp at hk; omega))
      _ = j * σ := by simp
  have hZ : |Z| ≤ ((n:ℝ) - j) * σ := by
    calc |Z| ≤ ∑ k ∈ Finset.Ico j n, |u (k:ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico j n, σ := Finset.sum_le_sum (fun k hk => hu k (by simp at hk; omega))
      _ = ((n:ℝ) - j) * σ := by simp [Nat.cast_sub hj]
  have hnj : (0:ℝ) ≤ (n:ℝ) - j := by
    have : (j:ℝ) ≤ n := by exact_mod_cast hj
    linarith
  have hj0 : (0:ℝ) ≤ j := by positivity
  rw [abs_le] at hY hZ
  obtain ⟨y1, y2⟩ := hY
  obtain ⟨z1, z2⟩ := hZ
  have e : (n:ℝ) * Y - j * (Y + Z) = ((n:ℝ) - j) * Y - j * Z := by ring
  rw [e]
  have a1 := mul_le_mul_of_nonneg_left y1 hnj
  have a2 := mul_le_mul_of_nonneg_left y2 hnj
  have a3 := mul_le_mul_of_nonneg_left z1 hj0
  have a4 := mul_le_mul_of_nonneg_left z2 hj0
  constructor <;> nlinarith

lemma phi0_le (n : ℕ) (hn : 0 < n) (u : State) (σ : ℝ) (hσ : 0 ≤ σ)
    (hu : ∀ k : ℕ, k < n → |u k| ≤ σ) :
    Phi n (PP n u) u ≤ totalWeight n * (1 + 8 * σ / n) := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  set f0 := PP n u with hf0
  set q0 : ℕ → ℝ := fun j => (j:ℝ) / n * f0 n - 2 * σ / n * ((j:ℝ) * ((n:ℝ) - j)) with hq0
  have hc : Cvx n q0 := by
    intro k hk
    simp only [hq0]
    push_cast
    have e : ((k:ℝ) / n * f0 n - 2 * σ / n * (k * (n - k))) +
        (((k:ℝ)+2) / n * f0 n - 2 * σ / n * ((k+2) * (n - (k+2)))) -
        2 * (((k:ℝ)+1) / n * f0 n - 2 * σ / n * ((k+1) * (n - (k+1)))) = 4 * σ / n := by
      field_simp; ring
    have : 0 ≤ 4 * σ / n := by positivity
    linarith
  have hfn : f0 n = ∑ k ∈ Finset.range n, u (k:ℤ) := by simp [hf0, PP, gg]
  have hbd : ∀ j ≤ n, 0 ≤ f0 j - q0 j ∧
      f0 j - q0 j ≤ (1/2 + 4 * σ / n) * ((j:ℝ) * ((n:ℝ) - j)) := by
    intro j hj
    obtain ⟨hA1, hA2⟩ := absY n u σ hu j hj
    have hf : f0 j = ∑ k ∈ Finset.range j, u (k:ℤ) + (j:ℝ) * ((n:ℝ) - j) / 2 := rfl
    have hw : 0 ≤ (j:ℝ) * ((n:ℝ) - j) := by
      have : (j:ℝ) ≤ n := by exact_mod_cast hj
      exact mul_nonneg (by positivity) (by linarith)
    simp only [hq0, hf, hfn]
    set Y := ∑ k ∈ Finset.range j, u (k:ℤ)
    set Yn := ∑ k ∈ Finset.range n, u (k:ℤ)
    set w := (j:ℝ) * ((n:ℝ) - j)
    have hD : Y - (j:ℝ) / n * Yn = ((n:ℝ) * Y - j * Yn) / n := by field_simp
    have k1 : -(2 * σ / n * w) ≤ Y - (j:ℝ) / n * Yn := by
      rw [hD, le_div_iff₀ hnr]
      have : -(2 * σ / n * w) * n = -(2 * σ * w) := by field_simp
      linarith
    have k2 : Y - (j:ℝ) / n * Yn ≤ 2 * σ / n * w := by
      rw [hD, div_le_iff₀ hnr]
      have : 2 * σ / n * w * n = 2 * σ * w := by field_simp
      linarith
    have k3 : 2 * σ / n * w + 2 * σ / n * w = 4 * σ / n * w := by ring
    constructor <;> nlinarith
  have hqf : ∀ k ≤ n, q0 k ≤ f0 k := fun k hk => by linarith [(hbd k hk).1]
  have hb : ∀ k ∈ Finset.range (n+1), f0 k - Env n f0 k ≤
      (1/2 + 4 * σ / n) * ((k:ℝ) * ((n:ℝ) - k)) := by
    intro k hk
    have hk' : k ≤ n := by simp at hk; omega
    have := le_env n f0 q0 hc hqf k hk'
    have := (hbd k hk').2
    linarith
  unfold Phi
  rw [← hf0]
  have := Finset.sum_le_sum hb
  rw [← Finset.mul_sum, sum_w] at this
  have e : 2 * ((1/2 + 4 * σ / n) * totalWeight n) = totalWeight n * (1 + 8 * σ / n) := by ring
  linarith

lemma ub_generic (n : ℕ) (hn : 3 ≤ n) (u : State) (σ : ℝ) (hσ : 0 ≤ σ)
    (hu : ∀ k : ℕ, k < n → |u k| ≤ σ) :
    ∃ l : List ℤ, follows (greedy n) u l ∧ sorted n (run u l) ∧
      (l.length:ℝ) ≤ 2 * (n:ℝ)^3 + 2 * totalWeight n * Real.log (2 + σ / n) := by
  have hW6 := part2 n
  have hnr : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hW : 0 < totalWeight n := by
    have : 0 < (n:ℝ) * ((n:ℝ) - 1) * ((n:ℝ) + 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hI : Inv n (PP n u) u := fun k hk => ⟨env_le n _ k hk, le_rfl⟩
  obtain ⟨l, h1, h2, h3⟩ := run_bound n (PP n u) hW (⌈Phi n (PP n u) u⌉₊ + 1) u hI
    (by push_cast; linarith [Nat.le_ceil (Phi n (PP n u) u)])
  refine ⟨l, h1, h2, h3.trans ?_⟩
  have hP := phi0_le n (by omega) u σ hσ hu
  have hPn := phi_nonneg n _ u hI
  unfold Bf
  have hsn : 0 ≤ σ / n := by positivity
  have hx : 1 + Phi n (PP n u) u / totalWeight n ≤ 8 * (2 + σ / n) := by
    have : Phi n (PP n u) u / totalWeight n ≤ 1 + 8 * σ / n := by
      rw [div_le_iff₀ hW]; linarith
    have e : 8 * σ / n = 8 * (σ / n) := by ring
    linarith
  have hpos : 0 < 1 + Phi n (PP n u) u / totalWeight n := by
    have := div_nonneg hPn hW.le; linarith
  have hl1 := Real.log_le_log hpos hx
  rw [Real.log_mul (by norm_num) (by linarith)] at hl1
  have hl8 : Real.log 8 ≤ 3 := by
    have : (8:ℝ) = 2^3 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    push_cast; linarith
  have h4 : 2 * totalWeight n * Real.log (1 + Phi n (PP n u) u / totalWeight n) ≤
      2 * totalWeight n * (3 + Real.log (2 + σ / n)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : 6 * totalWeight n ≤ 2 * (n:ℝ)^3 := by nlinarith
  nlinarith

end OMA.P218359

namespace OMA.P218359
open OMA.S_mo_218359

lemma ub_uniform (n : ℕ) (hn : 3 ≤ n) (s : ℝ) (hs : 0 ≤ s) (u : State)
    (hu : uniformInput n s u) :
    ∃ l : List ℤ, follows (greedy n) u l ∧ sorted n (run u l) ∧
      (l.length:ℝ) ≤ 2*(n:ℝ)^3+2*totalWeight n*Real.log (2+s/n) :=
  ub_generic n hn u s hs (fun k hk => hu k ((mem_Ico0 n k).2 ⟨by omega, by omega⟩))

lemma ub_growing (n : ℕ) (hn : 3 ≤ n) (s : ℝ) (hs : 0 ≤ s) (u : State)
    (hu : growingInput n s u) :
    ∃ l : List ℤ, follows (greedy n) u l ∧ sorted n (run u l) ∧
      (l.length:ℝ) ≤ 2*(n:ℝ)^3+2*totalWeight n*Real.log (2+s) := by
  have hnr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := ub_generic n hn u (n * s) (by positivity) (fun k hk => by
    have h := hu k ((mem_Ico0 n k).2 ⟨by omega, by omega⟩)
    have h1 : ((k:ℤ):ℝ) + 1 ≤ n := by
      have : k + 1 ≤ n := hk
      push_cast; exact_mod_cast this
    calc |u k| ≤ (((k:ℤ):ℝ)+1)*s := h
      _ ≤ n * s := mul_le_mul_of_nonneg_right h1 hs)
  have e : (n:ℝ) * s / n = s := by field_simp
  rw [e] at h
  exact h

theorem lb_uniform (n : ℕ) (hn : 3 ≤ n) (s : ℝ) (hs : 0 ≤ s) :
    ∃ u, uniformInput n s u ∧ (∀ k, ∃ z : ℤ, u k=z) ∧ ∀ l : List ℤ, follows (legal n) u l →
      sorted n (run u l) → totalWeight n*Real.log (1+(⌊s/n⌋₊:ℝ))/4 ≤ l.length := by
  sorry

theorem lb_growing (n : ℕ) (hn : 3 ≤ n) (s : ℝ) (hs : 0 ≤ s) :
    ∃ u, growingInput n s u ∧ (∀ k, ∃ z : ℤ, u k=z) ∧ ∀ l : List ℤ, follows (legal n) u l →
      sorted n (run u l) → totalWeight n*Real.log (1+(⌊s⌋₊:ℝ))/4 ≤ l.length := by
  sorry

theorem part1 : ∀ n : ℕ, 3 ≤ n → ∀ s : ℝ, 0 ≤ s →
      complexityBounds n (uniformInput n s)
        (totalWeight n*Real.log (1+(⌊s/n⌋₊:ℝ))/4)
        (2*(n:ℝ)^3+2*totalWeight n*Real.log (2+s/n)) ∧
      complexityBounds n (growingInput n s)
        (totalWeight n*Real.log (1+(⌊s⌋₊:ℝ))/4)
        (2*(n:ℝ)^3+2*totalWeight n*Real.log (2+s)) := by
  intro n hn s hs
  exact ⟨⟨fun u hu => ub_uniform n hn s hs u hu, lb_uniform n hn s hs⟩,
    ⟨fun u hu => ub_growing n hn s hs u hu, lb_growing n hn s hs⟩⟩

end OMA.P218359

theorem OMA.solution : type_of% @OMA.S_mo_218359.main :=
  ⟨OMA.P218359.part1, OMA.P218359.part2, OMA.P218359.part3, OMA.P218359.part4⟩
