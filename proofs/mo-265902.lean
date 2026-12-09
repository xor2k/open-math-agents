import OMAStatements.S_mo_265902
import Mathlib

open Filter Topology Finset

namespace OMA_Helpers

open OMA.S_mo_265902

lemma normsq (f : L2) : Summable (fun n => ‖f n‖^2) ∧ ‖f‖^2 = ∑' n, ‖f n‖^2 := by
  have h := Memℓp.summable (by norm_num) (lp.memℓp f)
  have h2 := lp.norm_rpow_eq_tsum (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h h2
  exact ⟨h, h2⟩

lemma vec (x : L2) (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 < η) : ∃ N : ℕ, ∀ (b : ℕ → ℂ) (z : L2),
    (∀ n, ‖b n‖ ≤ 1) → (∀ n, n < N → ‖b n‖ ≤ δ) → (∀ n, z n = b n * x n) →
    ‖z‖ ≤ δ * ‖x‖ + η := by
  obtain ⟨hx, hxn⟩ := normsq x
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add (fun n => ‖x n‖^2)).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < η^2))).exists
  refine ⟨N, fun b z hb hbδ hz => ?_⟩
  obtain ⟨hzs, hzn⟩ := normsq z
  set t : ℕ → ℝ := fun n => if N ≤ n then ‖x n‖^2 else 0 with htdef
  have ht : Summable t := Summable.of_nonneg_of_le
    (fun n => by simp only [htdef]; split_ifs <;> positivity)
    (fun n => by simp only [htdef]; split_ifs <;> first | exact le_refl _ | positivity) hx
  have htsum : ∑' n, t n = ∑' k, ‖x (k+N)‖^2 := by
    rw [← ht.sum_add_tsum_nat_add N]
    have : ∑ i ∈ range N, t i = 0 := Finset.sum_eq_zero (fun i hi => by
      simp [htdef, Finset.mem_range.1 hi])
    rw [this, zero_add]
    exact tsum_congr (fun i => by simp [htdef])
  have key : ∀ n, ‖z n‖^2 ≤ δ^2 * ‖x n‖^2 + t n := by
    intro n
    by_cases hn : n < N
    · have h1 : ‖z n‖ ≤ δ * ‖x n‖ := by
        rw [hz n, norm_mul]; exact mul_le_mul_of_nonneg_right (hbδ n hn) (norm_nonneg _)
      have h2 : t n = 0 := by simp [htdef, hn]
      rw [h2]
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith
    · have h1 : ‖z n‖ ≤ ‖x n‖ := by
        rw [hz n, norm_mul]
        calc ‖b n‖ * ‖x n‖ ≤ 1 * ‖x n‖ := mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)
          _ = ‖x n‖ := one_mul _
      have h2 : t n = ‖x n‖^2 := by simp [htdef, hn]
      rw [h2]
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg δ, sq_nonneg ‖x n‖, mul_nonneg (sq_nonneg δ) (sq_nonneg ‖x n‖)]
  have hle : ∑' n, ‖z n‖^2 ≤ ∑' n, (δ^2 * ‖x n‖^2 + t n) :=
    hzs.tsum_le_tsum key ((hx.mul_left _).add ht)
  rw [(hx.mul_left _).tsum_add ht, tsum_mul_left, htsum, ← hxn] at hle
  rw [← hzn] at hle
  have h3 : ‖z‖^2 ≤ (δ * ‖x‖ + η)^2 := by nlinarith [mul_nonneg hδ (norm_nonneg x), hη]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

lemma bnd (x z : L2) (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) (hz : ∀ n, z n = b n * x n) :
    ‖z‖ ≤ ‖x‖ := by
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  obtain ⟨N, hN⟩ := vec x 1 η zero_le_one hη
  have := hN b z hb (fun n _ => hb n) hz
  linarith

lemma H (c w s : ℕ → ℝ) (hc : Summable c) (hc0 : ∀ k, 0 ≤ c k) (hs0 : ∀ k, 0 ≤ s k)
    (K : ℕ) (δ η : ℝ) (hδ : 0 ≤ δ)
    (h1 : ∀ k, k < K → s k ≤ δ * c k + η * w k) (h2 : ∀ k, K ≤ k → s k ≤ c k) :
    Summable s ∧ ∑' k, s k ≤ δ * ∑' k, c k + η * ∑ k ∈ range K, w k + ∑' k, c (k+K) := by
  have hcK : Summable (fun k => c (k+K)) := (summable_nat_add_iff K).2 hc
  have hsum : Summable (fun k => s (k+K)) := Summable.of_nonneg_of_le (fun k => hs0 _)
    (fun k => h2 _ (Nat.le_add_left _ _)) hcK
  have hS : Summable s := (summable_nat_add_iff K).1 hsum
  refine ⟨hS, ?_⟩
  rw [← hS.sum_add_tsum_nat_add K]
  have a1 : ∑ i ∈ range K, s i ≤ ∑ i ∈ range K, (δ * c i + η * w i) :=
    Finset.sum_le_sum (fun i hi => h1 i (Finset.mem_range.1 hi))
  have a2 : ∑ i ∈ range K, c i ≤ ∑' i, c i := hc.sum_le_tsum _ (fun i _ => hc0 i)
  have a3 : ∑' i, s (i+K) ≤ ∑' i, c (i+K) :=
    hsum.tsum_le_tsum (fun i => h2 _ (Nat.le_add_left _ _)) hcK
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at a1
  nlinarith [mul_le_mul_of_nonneg_left a2 hδ]

lemma adjcoord (A : L2 →L[ℂ] L2) (a : ℕ → ℂ) (hA : ∀ (u : L2) (n : ℕ), A u n = a n * u n)
    (y : L2) (n : ℕ) : (ContinuousLinearMap.adjoint A y) n = (starRingEnd ℂ) (a n) * y n := by
  classical
  have h1 : A (lp.single 2 n (1:ℂ)) = lp.single 2 n (a n) := by
    ext m
    rw [hA]
    by_cases h : m = n
    · subst h; simp
    · simp [lp.single_apply, h]
  have h2 := ContinuousLinearMap.adjoint_inner_right A (lp.single 2 n (1:ℂ)) y
  rw [h1, lp.inner_single_left, lp.inner_single_left] at h2
  simp only [RCLike.inner_apply] at h2
  simp at h2
  rw [h2]; ring

lemma tn_le (T : L2 →L[ℂ] L2) (x y : ℕ → L2) (h : IsNuclearRep T x y) :
    traceNorm T ≤ ENNReal.ofReal (∑' k, ‖x k‖ * ‖y k‖) :=
  iInf_le_of_le x (iInf_le_of_le y (iInf_le_of_le h le_rfl))

lemma repL (T A : L2 →L[ℂ] L2) (x y : ℕ → L2) (hsx : Summable fun k => ‖x k‖ * ‖y k‖)
    (ht : ∀ u, T u = ∑' k, (inner ℂ (y k) u) • x k)
    (hs : Summable fun k => ‖A (x k)‖ * ‖y k‖) : IsNuclearRep (A.comp T) (fun k => A (x k)) y := by
  refine ⟨hs, fun u => ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [ht u]
  have hsum : Summable (fun k => (inner ℂ (y k) u) • x k) :=
    Summable.of_norm_bounded (hsx.mul_left ‖u‖) (fun k => by
      rw [norm_smul]
      have := norm_inner_le_norm (𝕜 := ℂ) (y k) u
      calc ‖inner ℂ (y k) u‖ * ‖x k‖ ≤ (‖y k‖ * ‖u‖) * ‖x k‖ :=
            mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = ‖u‖ * (‖x k‖ * ‖y k‖) := by ring)
  rw [A.map_tsum hsum]
  simp [map_smul]

lemma repR (T A : L2 →L[ℂ] L2) (x y : ℕ → L2)
    (ht : ∀ u, T u = ∑' k, (inner ℂ (y k) u) • x k)
    (hs : Summable fun k => ‖x k‖ * ‖ContinuousLinearMap.adjoint A (y k)‖) :
    IsNuclearRep (T.comp A) x (fun k => ContinuousLinearMap.adjoint A (y k)) := by
  refine ⟨hs, fun u => ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [ht (A u)]
  exact tsum_congr (fun k => by rw [ContinuousLinearMap.adjoint_inner_left])

theorem sol : ∀ (T : L2 →L[ℂ] L2), traceNorm T < ⊤ →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (a : ℕ → ℂ) (A : L2 →L[ℂ] L2),
      (∀ (u : L2) (n : ℕ), A u n = a n * u n) → (∀ n, ‖a n‖ ≤ 1) →
      (∀ n, n < N → ‖a n‖ ≤ δ) →
      traceNorm (A.comp T) ≤ ENNReal.ofReal ε ∧ traceNorm (T.comp A) ≤ ENNReal.ofReal ε := by
  intro T hT ε hε
  obtain ⟨x, y, hs, ht⟩ : ∃ x y, IsNuclearRep T x y := by
    by_contra h
    have h' : ∀ x y, ¬ IsNuclearRep T x y := fun x y hr => h ⟨x, y, hr⟩
    apply lt_irrefl (⊤ : ENNReal)
    have : traceNorm T = ⊤ := by
      unfold traceNorm
      rw [iInf_eq_top]; intro x
      rw [iInf_eq_top]; intro y
      rw [iInf_eq_top]; intro hr
      exact absurd hr (h' x y)
    rw [this] at hT
    exact hT
  set c : ℕ → ℝ := fun k => ‖x k‖ * ‖y k‖ with hcdef
  have hc0 : ∀ k, 0 ≤ c k := fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hS0 : 0 ≤ ∑' k, c k := tsum_nonneg hc0
  obtain ⟨K, hK⟩ := ((tendsto_sum_nat_add c).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε/4))).exists
  have hW1 : 0 ≤ ∑ k ∈ range K, ‖y k‖ := Finset.sum_nonneg (fun k _ => norm_nonneg _)
  have hW2 : 0 ≤ ∑ k ∈ range K, ‖x k‖ := Finset.sum_nonneg (fun k _ => norm_nonneg _)
  set S := ∑' k, c k with hSdef
  set W1 := ∑ k ∈ range K, ‖y k‖ with hW1def
  set W2 := ∑ k ∈ range K, ‖x k‖ with hW2def
  have hδ0 : 0 < ε / (4 * (S + 1)) := by positivity
  have hη0 : 0 < ε / (4 * (W1 + W2 + 1)) := by positivity
  set δ := ε / (4 * (S + 1)) with hδdef
  set η := ε / (4 * (W1 + W2 + 1)) with hηdef
  have hδS : δ * S ≤ ε / 4 := by
    have : δ * (S + 1) = ε / 4 := by rw [hδdef]; field_simp
    nlinarith
  have hηW : η * (W1 + W2 + 1) = ε / 4 := by rw [hηdef]; field_simp
  have hηW1 : η * W1 ≤ ε / 4 := by nlinarith
  have hηW2 : η * W2 ≤ ε / 4 := by nlinarith
  choose N1 hN1 using fun k => vec (x k) δ η hδ0.le hη0
  choose N2 hN2 using fun k => vec (y k) δ η hδ0.le hη0
  set N := ∑ k ∈ range K, (N1 k + N2 k) with hNdef
  have hN1' : ∀ k, k < K → N1 k ≤ N := fun k hk =>
    le_trans (Nat.le_add_right _ _) (Finset.single_le_sum (f := fun k => N1 k + N2 k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk))
  have hN2' : ∀ k, k < K → N2 k ≤ N := fun k hk =>
    le_trans (Nat.le_add_left _ _) (Finset.single_le_sum (f := fun k => N1 k + N2 k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk))
  refine ⟨δ, hδ0, N, fun a A hA ha1 haδ => ⟨?_, ?_⟩⟩
  · obtain ⟨hs1, hle1⟩ := H c (fun k => ‖y k‖) (fun k => ‖A (x k)‖ * ‖y k‖) hs hc0
      (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) K δ η hδ0.le
      (fun k hk => by
        have := hN1 k a (A (x k)) ha1
          (fun n hn => haδ n (lt_of_lt_of_le hn (hN1' k hk))) (fun n => hA _ n)
        calc ‖A (x k)‖ * ‖y k‖ ≤ (δ * ‖x k‖ + η) * ‖y k‖ :=
              mul_le_mul_of_nonneg_right this (norm_nonneg _)
          _ = δ * c k + η * ‖y k‖ := by simp only [hcdef]; ring)
      (fun k _ => mul_le_mul_of_nonneg_right (bnd (x k) (A (x k)) a ha1 (fun n => hA _ n))
        (norm_nonneg _))
    calc traceNorm (A.comp T) ≤ ENNReal.ofReal (∑' k, ‖A (x k)‖ * ‖y k‖) :=
          tn_le _ _ _ (repL T A x y hs ht hs1)
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
  · have hadj : ∀ (z : L2), ∀ n, (ContinuousLinearMap.adjoint A z) n
        = (fun n => (starRingEnd ℂ) (a n)) n * z n := fun z n => adjcoord A a hA z n
    have hb1 : ∀ n, ‖(fun n => (starRingEnd ℂ) (a n)) n‖ ≤ 1 := fun n => by simpa using ha1 n
    obtain ⟨hs1, hle1⟩ := H c (fun k => ‖x k‖)
      (fun k => ‖x k‖ * ‖ContinuousLinearMap.adjoint A (y k)‖) hs hc0
      (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) K δ η hδ0.le
      (fun k hk => by
        have := hN2 k (fun n => (starRingEnd ℂ) (a n)) (ContinuousLinearMap.adjoint A (y k)) hb1
          (fun n hn => by simpa using haδ n (lt_of_lt_of_le hn (hN2' k hk))) (hadj _)
        calc ‖x k‖ * ‖ContinuousLinearMap.adjoint A (y k)‖ ≤ ‖x k‖ * (δ * ‖y k‖ + η) :=
              mul_le_mul_of_nonneg_left this (norm_nonneg _)
          _ = δ * c k + η * ‖x k‖ := by simp only [hcdef]; ring)
      (fun k _ => mul_le_mul_of_nonneg_left (bnd (y k) _ _ hb1 (hadj _)) (norm_nonneg _))
    calc traceNorm (T.comp A) ≤ ENNReal.ofReal (∑' k, ‖x k‖ * ‖ContinuousLinearMap.adjoint A (y k)‖) :=
          tn_le _ _ _ (repR T A x y ht hs1)
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_265902.main := by
  exact OMA_Helpers.sol
