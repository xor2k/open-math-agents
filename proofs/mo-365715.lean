import OMAStatements.S_mo_365715

namespace OMA.S_mo_365715_aux

private lemma iterate_contraction {X : Type} {d : X → X → ℝ} {T : X → X} {lam : ℝ}
    (hlam : 0 ≤ lam) (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y) :
    ∀ (k : ℕ) (x y : X), d (T^[k] x) (T^[k] y) ≤ lam ^ k * d x y
  | 0, x, y => by simp
  | k + 1, x, y => by
    simp only [Function.iterate_succ_apply', pow_succ']
    calc
      d (T (T^[k] x)) (T (T^[k] y))
          ≤ lam * d (T^[k] x) (T^[k] y) := hT _ _
      _ ≤ lam * (lam ^ k * d x y) :=
          mul_le_mul_of_nonneg_left (iterate_contraction hlam hT k x y) hlam
      _ = lam * lam ^ k * d x y := by ring

private lemma dist_iterate_fixed {X : Type} {d : X → X → ℝ} {T : X → X} {lam : ℝ}
    (hlam : 0 ≤ lam) (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y)
    {xstar : X} (hxstar : T xstar = xstar) (x₀ : X) (m : ℕ) :
    d (T^[m] x₀) xstar ≤ lam ^ m * d x₀ xstar := by
  simpa [Function.iterate_fixed hxstar m] using iterate_contraction hlam hT m x₀ xstar

private lemma dist_zero_iterate_le {X : Type} {d : X → X → ℝ} {s : ℝ}
    (hs : 1 ≤ s) (hd_diag : ∀ x, d x x = 0)
    (hd_tri : ∀ x y z, d x z ≤ s * (d x y + d y z))
    {T : X → X} {lam : ℝ} (hlam : 0 ≤ lam) (hslam : s * lam < 1)
    (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y) :
    ∀ (r : ℕ) (x₀ : X),
      d x₀ (T^[r] x₀) ≤ (s * (1 - (s * lam) ^ r) / (1 - s * lam)) * d x₀ (T x₀)
  | 0, x₀ => by simp [hd_diag x₀]
  | r + 1, x₀ => by
    have h1 : 0 < 1 - s * lam := sub_pos.mpr hslam
    have hs_pos : 0 < s := by linarith
    have ih := dist_zero_iterate_le hs hd_diag hd_tri hlam hslam hT r x₀
    calc
      d x₀ (T^[r + 1] x₀)
          = d x₀ (T (T^[r] x₀)) := by rw [Function.iterate_succ_apply']
      _ ≤ s * (d x₀ (T x₀) + d (T x₀) (T (T^[r] x₀))) := hd_tri x₀ (T x₀) (T (T^[r] x₀))
      _ ≤ s * (d x₀ (T x₀) + lam * d x₀ (T^[r] x₀)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (hT x₀ (T^[r] x₀))) hs_pos.le
      _ ≤ s * (d x₀ (T x₀) + lam * ((s * (1 - (s * lam) ^ r) / (1 - s * lam)) * d x₀ (T x₀))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hlam)) hs_pos.le
      _ = (s * (1 - (s * lam) ^ (r + 1)) / (1 - s * lam)) * d x₀ (T x₀) := by
          have hne : 1 - s * lam ≠ 0 := h1.ne'
          field_simp [hne]
          ring

private lemma part2_cauchy_bound {X : Type} {d : X → X → ℝ} {s : ℝ}
    (hs : 1 ≤ s) (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_diag : ∀ x, d x x = 0)
    (hd_tri : ∀ x y z, d x z ≤ s * (d x y + d y z))
    {T : X → X} {lam : ℝ} (hlam : 0 ≤ lam) (hslam : s * lam < 1)
    (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y)
    (x₀ : X) {m n : ℕ} (hmn : m ≤ n) :
    d (T^[m] x₀) (T^[n] x₀) ≤ (s * lam ^ m / (1 - s * lam)) * d x₀ (T x₀) := by
  have h1 : 0 < 1 - s * lam := sub_pos.mpr hslam
  have hs_pos : 0 < s := by linarith
  have hpow_nonneg : 0 ≤ (s * lam) ^ (n - m) := pow_nonneg (mul_nonneg hs_pos.le hlam) _
  have hsub : T^[n] x₀ = T^[m] (T^[n - m] x₀) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hmn]
  have h_frac : s * (1 - (s * lam) ^ (n - m)) / (1 - s * lam) ≤ s * 1 / (1 - s * lam) := by
    apply div_le_div_of_nonneg_right _ h1.le
    exact mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
  calc
    d (T^[m] x₀) (T^[n] x₀)
        = d (T^[m] x₀) (T^[m] (T^[n - m] x₀)) := by rw [hsub]
    _ ≤ lam ^ m * d x₀ (T^[n - m] x₀) := iterate_contraction hlam hT m x₀ (T^[n - m] x₀)
    _ ≤ lam ^ m * ((s * (1 - (s * lam) ^ (n - m)) / (1 - s * lam)) * d x₀ (T x₀)) :=
        mul_le_mul_of_nonneg_left
          (dist_zero_iterate_le hs hd_diag hd_tri hlam hslam hT (n - m) x₀)
          (pow_nonneg hlam m)
    _ ≤ lam ^ m * ((s * 1 / (1 - s * lam)) * d x₀ (T x₀)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h_frac (hd_nonneg x₀ (T x₀)))
          (pow_nonneg hlam m)
    _ = (s * lam ^ m / (1 - s * lam)) * d x₀ (T x₀) := by ring

private lemma tendsto_pow_mul_zero {lam M : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, lam ^ n * M < ε := by
  have hdiv : 0 < ε / (M + 1) := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hdiv hlam1
  refine ⟨N, fun n hn => ?_⟩
  have hpow : lam ^ n ≤ lam ^ N := pow_le_pow_of_le_one hlam0 hlam1.le hn
  have hmul : lam ^ n * M ≤ lam ^ N * M := mul_le_mul_of_nonneg_right hpow hM
  have hlt : lam ^ N * M < ε / (M + 1) * (M + 1) := by
    by_cases hM0 : M = 0
    · subst hM0; simpa using hε
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      calc
        lam ^ N * M < (ε / (M + 1)) * M := mul_lt_mul_of_pos_right hN hMpos
        _ ≤ (ε / (M + 1)) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hdiv.le
  have heq : ε / (M + 1) * (M + 1) = ε := div_mul_cancel₀ ε (by linarith)
  linarith

private lemma part1_bakhtin :
    ∀ (X : Type) (d : X → X → ℝ) (s : ℝ),
      1 ≤ s →
      (∀ x y, 0 ≤ d x y) →
      (∀ x y, d x y = 0 ↔ x = y) →
      (∀ x y, d x y = d y x) →
      (∀ x y z, d x z ≤ s * (d x y + d y z)) →
      (∀ u : ℕ → X,
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε) →
        ∃ x : X, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) x < ε) →
      ∀ (T : X → X) (lam : ℝ),
        0 ≤ lam → lam < 1 →
        (∀ x y, d (T x) (T y) ≤ lam * d x y) →
        ∀ x₀ : X,
          ∃ xstar : X,
            T xstar = xstar ∧
            (∀ y : X, T y = y → y = xstar) ∧
            (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (T^[n] x₀) xstar < ε) := by
  intro X d s hs hd_nonneg hd_eq hd_symm hd_tri hd_comp T lam hlam0 hlam1 hT x₀
  have hs_pos : 0 < s := by linarith
  have hd_diag : ∀ x, d x x = 0 := fun x => (hd_eq x x).mpr rfl
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hs_pos) hlam1
  let k : ℕ := k₀ + 1
  let S : X → X := T^[k]
  let lam' : ℝ := lam ^ k
  have hlam'0 : 0 ≤ lam' := pow_nonneg hlam0 k
  have hlam'_lt : lam' < 1 / s := by
    calc
      lam ^ (k₀ + 1) ≤ lam ^ k₀ := pow_le_pow_of_le_one hlam0 hlam1.le (Nat.le_succ k₀)
      _ < 1 / s := hk₀
  have hslam' : s * lam' < 1 := (lt_div_iff₀' hs_pos).mp hlam'_lt
  have hlam'1 : lam' < 1 := by nlinarith
  have hS : ∀ x y, d (S x) (S y) ≤ lam' * d x y := iterate_contraction hlam0 hT k
  let u : ℕ → X := fun n => S^[n] x₀
  have hu_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε := by
    intro ε hε
    let M : ℝ := (s / (1 - s * lam')) * d x₀ (S x₀)
    have hM : 0 ≤ M := mul_nonneg (div_nonneg hs_pos.le (sub_pos.mpr hslam').le) (hd_nonneg _ _)
    obtain ⟨N, hN⟩ := tendsto_pow_mul_zero hlam'0 hlam'1 hM hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · have hb := part2_cauchy_bound hs hd_nonneg hd_diag hd_tri hlam'0 hslam' hS x₀ hmn
      have hb' : d (u m) (u n) ≤ lam' ^ m * M := by
        simpa [M, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using hb
      exact lt_of_le_of_lt hb' (hN m hm)
    · have hb := part2_cauchy_bound hs hd_nonneg hd_diag hd_tri hlam'0 hslam' hS x₀ hnm
      have hb' : d (u n) (u m) ≤ lam' ^ n * M := by
        simpa [M, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using hb
      rw [hd_symm (u m) (u n)]
      exact lt_of_le_of_lt hb' (hN n hn)
  obtain ⟨xstar, hxstar_lim⟩ := hd_comp u hu_cauchy
  have hS_fix : S xstar = xstar := by
    have h_lt : ∀ ε > 0, d xstar (S xstar) < ε := by
      intro ε hε
      have hδ : 0 < ε / (2 * s) := div_pos hε (by linarith)
      obtain ⟨N, hN⟩ := hxstar_lim (ε / (2 * s)) hδ
      have h1 : d (u (N + 1)) xstar < ε / (2 * s) := hN (N + 1) (Nat.le_succ N)
      have h2 : d (u N) xstar < ε / (2 * s) := hN N le_rfl
      have hu : u (N + 1) = S (u N) := by
        dsimp only [u]
        rw [Function.iterate_succ_apply']
      calc
        d xstar (S xstar)
            ≤ s * (d xstar (u (N + 1)) + d (u (N + 1)) (S xstar)) := hd_tri _ _ _
        _ = s * (d (u (N + 1)) xstar + d (S (u N)) (S xstar)) := by
            rw [hd_symm xstar (u (N + 1)), hu]
        _ ≤ s * (d (u (N + 1)) xstar + lam' * d (u N) xstar) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (hS (u N) xstar)) hs_pos.le
        _ ≤ s * (d (u (N + 1)) xstar + 1 * d (u N) xstar) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlam'1.le (hd_nonneg _ _)))
              hs_pos.le
        _ < s * (ε / (2 * s) + 1 * (ε / (2 * s))) := by gcongr
        _ = ε := by field_simp [hs_pos.ne']; ring
    by_contra hne
    have hpos : 0 < d xstar (S xstar) :=
      lt_of_le_of_ne (hd_nonneg _ _) (fun h => hne ((hd_eq _ _).mp h.symm).symm)
    exact lt_irrefl _ (h_lt _ hpos)
  have hS_uniq : ∀ y, S y = y → y = xstar := by
    intro y hy
    have hle : d y xstar ≤ lam' * d y xstar := by
      calc
        d y xstar = d (S y) (S xstar) := by rw [hy, hS_fix]
        _ ≤ lam' * d y xstar := hS y xstar
    have hd0 : d y xstar = 0 := by nlinarith [hd_nonneg y xstar]
    exact (hd_eq y xstar).mp hd0
  have hT_fix : T xstar = xstar := by
    apply hS_uniq (T xstar)
    calc
      S (T xstar) = T (S xstar) := by
          dsimp [S]
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      _ = T xstar := by rw [hS_fix]
  refine ⟨xstar, hT_fix, ?_, ?_⟩
  · intro y hy
    exact hS_uniq y (Function.iterate_fixed hy k)
  · intro ε hε
    obtain ⟨N, hN⟩ := tendsto_pow_mul_zero hlam0 hlam1 (hd_nonneg x₀ xstar) hε
    refine ⟨N, fun n hn => ?_⟩
    exact lt_of_le_of_lt (dist_iterate_fixed hlam0 hT hT_fix x₀ n) (hN n hn)

end OMA.S_mo_365715_aux

theorem OMA.solution : type_of% @OMA.S_mo_365715.main := by
  refine ⟨OMA.S_mo_365715_aux.part1_bakhtin, ?_, ?_, ?_⟩
  · intro X d s hs hd_nonneg hd_diag hd_tri T lam hlam hslam hT
    refine ⟨fun x₀ m n hmn =>
        OMA.S_mo_365715_aux.part2_cauchy_bound hs hd_nonneg hd_diag hd_tri hlam hslam hT x₀ hmn,
      fun x₀ xstar hxstar m =>
        OMA.S_mo_365715_aux.dist_iterate_fixed hlam hT hxstar x₀ m⟩
  · dsimp only
    refine ⟨fun x y => sq_nonneg (x - y), fun x y => ?_, fun x y => by ring,
      fun x y z => by nlinarith [sq_nonneg (x - 2 * y + z)],
      fun s hs => by norm_num; linarith⟩
    rw [sq_eq_zero_iff, sub_eq_zero]
  · refine ⟨?_, fun x y => by ring, fun x => by linarith⟩
    intro X d s hs hd_nonneg hd_eq hd_symm hd_tri u x y hx hy
    have hd0 : d x y = 0 := by
      by_contra hne
      have hpos : 0 < d x y := lt_of_le_of_ne (hd_nonneg x y) (Ne.symm hne)
      have hδ : 0 < d x y / (2 * s) := div_pos hpos (by linarith)
      obtain ⟨N₁, hN₁⟩ := hx (d x y / (2 * s)) hδ
      obtain ⟨N₂, hN₂⟩ := hy (d x y / (2 * s)) hδ
      let N := max N₁ N₂
      have h1 : d x (u N) < d x y / (2 * s) := by
        rw [hd_symm]
        exact hN₁ N (le_max_left _ _)
      have h2 : d (u N) y < d x y / (2 * s) := hN₂ N (le_max_right _ _)
      have htri : d x y ≤ s * (d x (u N) + d (u N) y) := hd_tri x (u N) y
      have hlt : s * (d x (u N) + d (u N) y) < s * (d x y / (2 * s) + d x y / (2 * s)) :=
        mul_lt_mul_of_pos_left (add_lt_add h1 h2) hs
      have heq : s * (d x y / (2 * s) + d x y / (2 * s)) = d x y := by
        field_simp [hs.ne']; ring
      linarith
    exact (hd_eq x y).mp hd0
