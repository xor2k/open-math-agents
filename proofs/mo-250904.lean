import OMAStatements.S_mo_250904

noncomputable section

open scoped BigOperators
open Filter

namespace OMA.S_mo_250904

private lemma grid_pos {N : ℕ} (i : Fin N) : (0 : ℝ) < N := by
  exact_mod_cast i.pos

private def angle {N : ℕ} (i : Fin N) : ℝ :=
  Real.pi * ((i.val : ℝ) + 1) / (2 * N)

private lemma angle_pos {N : ℕ} (i : Fin N) : 0 < angle i := by
  have := grid_pos i
  unfold angle
  positivity

private lemma angle_le {N : ℕ} (i : Fin N) : angle i ≤ Real.pi / 2 := by
  have hn := grid_pos i
  have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast (show i.val + 1 ≤ N by omega)
  unfold angle
  apply (div_le_iff₀ (by positivity)).2
  calc
    Real.pi * ((i.val : ℝ) + 1) ≤ Real.pi * N :=
      mul_le_mul_of_nonneg_left hi Real.pi_pos.le
    _ = Real.pi / 2 * (2 * N) := by ring

private lemma gamma_bounds {N : ℕ} (i : Fin N) :
    2 * ((i.val : ℝ) + 1) ≤ (N : ℝ) * gamma N i ∧
    (N : ℝ) * gamma N i ≤ Real.pi * ((i.val : ℝ) + 1) := by
  have hn := grid_pos i
  have hlow := Real.mul_le_sin (angle_pos i).le (angle_le i)
  have hup := Real.sin_le (angle_pos i).le
  change _ ≤ (N : ℝ) * (2 * Real.sin (angle i)) ∧
    (N : ℝ) * (2 * Real.sin (angle i)) ≤ _
  have h₁ : (N : ℝ) * (2 * (2 / Real.pi * angle i)) = 2 * ((i.val : ℝ) + 1) := by
    unfold angle
    field_simp [hn.ne', Real.pi_ne_zero]
  have h₂ : (N : ℝ) * (2 * angle i) = Real.pi * ((i.val : ℝ) + 1) := by
    unfold angle
    field_simp [hn.ne']
  constructor
  · rw [← h₁]
    gcongr
  · rw [← h₂]
    gcongr

private lemma weight_mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) :
    b ^ 2 * (a + b) ^ 3 ≤ d ^ 2 * (c + d) ^ 3 := by
  have hs : a + b ≤ c + d := add_le_add hac hbd
  gcongr

private lemma weight_scale (r a b : ℝ) :
    (r * b) ^ 2 * (r * a + r * b) ^ 3 = r ^ 5 * (b ^ 2 * (a + b) ^ 3) := by
  ring

private lemma midpoint_refine {M : ℕ} (k : Fin M) (m : ℕ) :
    ∃ j : Fin ((2 * m + 1) * M), midpoint _ j = midpoint M k := by
  have hk : (2 * m + 1) * (k.val + 1) ≤ (2 * m + 1) * M :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨⟨(2 * m + 1) * k.val + m, ?_⟩, ?_⟩
  · rw [Nat.mul_add, Nat.mul_one] at hk
    omega
  · have hm : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hn := grid_pos k
    unfold midpoint
    push_cast
    field_simp [hm.ne', hn.ne']
    ring

private lemma sample_sq_bound {N : ℕ} (t : Fin N → Fin N → ℝ) (k l : Fin N) :
    (∑ i, ∑ j, t i j * (mode N i k * mode N j l)) ^ 2 ≤
      (N : ℝ) ^ 2 * ∑ i, ∑ j, t i j ^ 2 := by
  let u : Fin N × Fin N → ℝ := fun p => t p.1 p.2
  let v : Fin N × Fin N → ℝ := fun p => mode N p.1 k * mode N p.2 l
  have hv : ∑ p, v p ^ 2 ≤ (N : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _p : Fin N × Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        dsimp [v]
        rw [mul_pow]
        exact mul_le_one₀ (Real.sin_sq_le_one _) (sq_nonneg _) (Real.sin_sq_le_one _)
      _ = _ := by simp [pow_two]
  calc
    _ = (∑ p, u p * v p) ^ 2 := by rw [Fintype.sum_prod_type]
    _ ≤ (∑ p, u p ^ 2) * ∑ p, v p ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    _ ≤ (∑ p, u p ^ 2) * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [Fintype.sum_prod_type, mul_comm]

private lemma part1 (f : ℝ × ℝ → ℝ) (lambda : ∀ N, Fin N → ℝ)
    (hLam : PrintedComparable lambda) :
    (∃ T : ∀ N, Fin N → Fin N → ℝ,
      expands f T ∧ uniform (fun N => eigenEnergy (lambda N) (T N))) ↔
      VanishesOnMidpoints f := by
  constructor
  · rintro ⟨T, hexp, C, hC⟩ M k l
    by_contra hc
    let c := sample M f k l
    obtain ⟨a, b, ha, hab⟩ := hLam
    have hc' : 0 < a ^ 5 * c ^ 2 := mul_pos (pow_pos ha _) (sq_pos_of_ne_zero hc)
    obtain ⟨m, hm⟩ := exists_nat_gt (max (C / (a ^ 5 * c ^ 2)) 1)
    have hm₁ : (1 : ℝ) < m := (le_max_right _ _).trans_lt hm
    have hm₂ : 1 < m := by exact_mod_cast hm₁
    let N := (2 * m + 1) * M
    have hMN : 2 * m + 1 ≤ N := by
      calc
        _ = (2 * m + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ N := Nat.mul_le_mul_left _ (show 1 ≤ M from k.pos)
    have hN₂ : 2 ≤ N := by omega
    have hNₘ : (m : ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
    have hN₁ : (1 : ℝ) ≤ N := hm₁.le.trans hNₘ
    obtain ⟨i, hi⟩ := midpoint_refine k m
    obtain ⟨j, hj⟩ := midpoint_refine l m
    have hs : c = ∑ p, ∑ q, T N p q * (mode N p i * mode N q j) := by
      have h := hexp N i j
      change midpoint N i = midpoint M k at hi
      change midpoint N j = midpoint M l at hj
      simpa only [sample, hi, hj, c] using h
    let S := ∑ p, ∑ q, T N p q ^ 2
    have hs' : c ^ 2 ≤ (N : ℝ) ^ 2 * S := by
      rw [hs]
      exact sample_sq_bound (T N) i j
    have hlo (p : Fin N) : a * (N : ℝ) ≤ lambda N p := by
      have hp : (1 : ℝ) ≤ (N : ℝ) * gamma N p := by
        have h := (gamma_bounds p).1
        have hv : (0 : ℝ) ≤ p.val := by positivity
        linarith
      refine le_trans ?_ (hab N hN₂ p).1
      unfold printedScale
      calc
        _ ≤ a * ((N : ℝ) * ((N : ℝ) * gamma N p)) := by
          have := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ N by positivity)
          exact mul_le_mul_of_nonneg_left (by simpa using this) ha.le
        _ = _ := by ring
    have hnon : 0 ≤ a * (N : ℝ) := by positivity
    have hE : (a * (N : ℝ)) ^ 5 * S ≤ eigenEnergy (lambda N) (T N) := by
      unfold S eigenEnergy
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
      calc
        _ = T N p q ^ 2 * (a * (N : ℝ)) ^ 5 := by ring
        _ ≤ T N p q ^ 2 * ((a * (N : ℝ)) ^ 2 * (a * (N : ℝ) + a * (N : ℝ)) ^ 3) := by
          have h : (a * (N : ℝ)) ^ 3 ≤ (a * (N : ℝ) + a * (N : ℝ)) ^ 3 := by
            gcongr
            linarith
          rw [show (a * (N : ℝ)) ^ 5 = (a * (N : ℝ)) ^ 2 * (a * (N : ℝ)) ^ 3 by ring]
          gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (weight_mono hnon hnon (hlo p) (hlo q)) (sq_nonneg _)
    have hbound : (a ^ 5 * c ^ 2) * (N : ℝ) ^ 3 ≤ C := calc
      _ = (a ^ 5 * (N : ℝ) ^ 3) * c ^ 2 := by ring
      _ ≤ (a ^ 5 * (N : ℝ) ^ 3) * ((N : ℝ) ^ 2 * S) :=
        mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = (a * (N : ℝ)) ^ 5 * S := by ring
      _ ≤ _ := hE.trans (hC N hN₂)
    have hpow : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
      calc
        _ = (N : ℝ) * 1 := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ 2 := by
          gcongr
          exact one_le_pow₀ hN₁
        _ = _ := by ring
    have hlt : C / (a ^ 5 * c ^ 2) < (N : ℝ) ^ 3 :=
      (le_max_left _ _).trans_lt (hm.trans_le (hNₘ.trans hpow))
    have h := (div_lt_iff₀ hc').mp hlt
    rw [mul_comm] at h
    exact (not_lt_of_ge hbound) h
  · intro hv
    refine ⟨fun _ _ _ => 0, ?_, ⟨0, fun N _ => ?_⟩⟩
    · intro N k l
      simpa using hv N k l
    · simp [eigenEnergy]

private lemma midpoint_mem {N : ℕ} (k : Fin N) : midpoint N k ∈ Set.Icc (0 : ℝ) 1 := by
  have hn := grid_pos k
  have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast (show k.val + 1 ≤ N by omega)
  unfold midpoint
  exact ⟨by positivity, (div_le_one hn).2 (by linarith)⟩

private lemma midpoint_near {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∃ k : Fin (n + 1), |midpoint _ k - x| ≤ 1 / ((n : ℝ) + 1) := by
  let r : ℝ := (n : ℝ) + 1
  let m := min n ⌊x * r⌋₊
  have hr : 0 < r := by dsimp [r]; positivity
  have hmr : m < n + 1 := (min_le_left _ _).trans_lt (Nat.lt_succ_self _)
  have hm₁ : (m : ℝ) ≤ x * r := by
    refine le_trans ?_ (Nat.floor_le (mul_nonneg hx.1 hr.le))
    exact_mod_cast (min_le_right n ⌊x * r⌋₊)
  have hm₂ : x * r ≤ (m : ℝ) + 1 := by
    by_cases h : n ≤ ⌊x * r⌋₊
    · change x * r ≤ ((min n ⌊x * r⌋₊ : ℕ) : ℝ) + 1
      rw [min_eq_left h]
      simpa [r] using mul_le_mul_of_nonneg_right hx.2 hr.le
    · change x * r ≤ ((min n ⌊x * r⌋₊ : ℕ) : ℝ) + 1
      rw [min_eq_right (by omega)]
      exact (Nat.lt_floor_add_one (x * r)).le
  refine ⟨⟨m, hmr⟩, ?_⟩
  have he : midpoint (n + 1) ⟨m, hmr⟩ - x = ((m : ℝ) + 1 / 2 - x * r) / r := by
    simp only [midpoint, Nat.cast_add, Nat.cast_one]
    change ((m : ℝ) + 1 / 2) / r - x = _
    field_simp [hr.ne']
  change |midpoint (n + 1) ⟨m, hmr⟩ - x| ≤ 1 / r
  rw [he, abs_div, abs_of_pos hr, div_le_div_iff_of_pos_right hr, abs_le]
  constructor <;> linarith

private lemma part2 (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f unitSquare) :
    VanishesOnMidpoints f ↔ ∀ p ∈ unitSquare, f p = 0 := by
  constructor
  · intro hv p hp
    choose k hk using midpoint_near hp.1
    choose l hl using midpoint_near hp.2
    have ht (x : ℝ) (u : ∀ n : ℕ, Fin (n + 1))
        (hu : ∀ n, |midpoint _ (u n) - x| ≤ 1 / ((n : ℝ) + 1)) :
        Tendsto (fun n => midpoint _ (u n)) atTop (nhds x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa only [Real.norm_eq_abs] using hu n)
        tendsto_one_div_add_atTop_nhds_zero_nat
    let u : ℕ → ℝ × ℝ := fun n => (midpoint _ (k n), midpoint _ (l n))
    have hu : Tendsto u atTop (nhdsWithin p unitSquare) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u
        ((ht _ k hk).prodMk_nhds (ht _ l hl))
        (Eventually.of_forall fun n => ⟨midpoint_mem (k n), midpoint_mem (l n)⟩)
    have hfu := (hf p hp).tendsto.comp hu
    have he : f ∘ u = fun _ => (0 : ℝ) := funext fun n => hv (n + 1) (k n) (l n)
    rw [he] at hfu
    exact tendsto_nhds_unique hfu tendsto_const_nhds
  · intro hv N k l
    exact hv _ ⟨midpoint_mem k, midpoint_mem l⟩

private def mu (N : ℕ) (i : Fin N) : ℝ := ((N : ℝ) * gamma N i) ^ 2

private def freq {N : ℕ} (i : Fin N) : ℝ := 2 * angle i

private lemma freq_end {N : ℕ} (i : Fin N) :
    (N : ℝ) * freq i = ((i.val + 1 : ℕ) : ℝ) * Real.pi := by
  have hn := grid_pos i
  simp only [freq, angle, Nat.cast_add, Nat.cast_one]
  field_simp [hn.ne']
 
private lemma mode_eq {N : ℕ} (i k : Fin N) :
    mode N i k = Real.sin (((k.val : ℝ) + 1 / 2) * freq i) := by
  unfold mode midpoint freq angle
  congr 1
  ring

private lemma entry_mode {N : ℕ} (i k : Fin N) :
    entry N (mode N i) k = mu N i * mode N i k := by
  let t := freq i
  let x := ((k.val : ℝ) + 1 / 2) * t
  have hx : mode N i k = Real.sin x := mode_eq i k
  have hl : (if h : k.val = 0 then -mode N i k else mode N i ⟨k.val - 1, by omega⟩) =
      Real.sin (x - t) := by
    split_ifs with hk
    · rw [hx, ← Real.sin_neg]
      congr 1
      simp only [x, hk, Nat.cast_zero]
      ring
    · rw [mode_eq]
      congr 1
      simp only [x, t, Nat.cast_sub (show 1 ≤ k.val by omega), Nat.cast_one]
      ring
  have hr : (if h : k.val + 1 < N then mode N i ⟨k.val + 1, h⟩ else -mode N i k) =
      Real.sin (x + t) := by
    split_ifs with hk
    · rw [mode_eq]
      congr 1
      simp only [x, t, Nat.cast_add, Nat.cast_one]
      ring
    · have hlast : (k.val : ℝ) + 1 = N := by
        exact_mod_cast (show k.val + 1 = N by omega)
      have ht : (N : ℝ) * t = ((i.val + 1 : ℕ) : ℝ) * Real.pi := freq_end i
      have ha : x = ((i.val + 1 : ℕ) : ℝ) * Real.pi - t / 2 := by
        dsimp only [x]
        rw [← ht, ← hlast]
        ring
      have hb : x + t = t / 2 + ((i.val + 1 : ℕ) : ℝ) * Real.pi := by rw [ha]; ring
      rw [hx, hb, ha, Real.sin_add_nat_mul_pi, Real.sin_nat_mul_pi_sub]
      ring
  unfold entry
  rw [hl, hr, hx, Real.sin_sub, Real.sin_add]
  have hc : Real.cos t = 1 - 2 * Real.sin (angle i) ^ 2 :=
    Real.cos_two_mul_eq_one_sub _
  rw [hc]
  change _ = ((N : ℝ) * (2 * Real.sin (angle i))) ^ 2 * Real.sin x
  ring

private lemma entry_symm {N : ℕ} (u v : Fin N → ℝ) :
    ∑ k, u k * entry N v k = ∑ k, v k * entry N u k := by
  cases N with
  | zero => simp
  | succ M =>
    let L (a b : Fin (M + 1) → ℝ) :=
      ∑ k : Fin (M + 1), a k * (if h : k.val = 0 then -b k else b ⟨k.val - 1, by omega⟩)
    let R (a b : Fin (M + 1) → ℝ) :=
      ∑ k : Fin (M + 1), a k * (if h : k.val + 1 < M + 1 then b ⟨k.val + 1, h⟩ else -b k)
    have hform (a b : Fin (M + 1) → ℝ) :
        ∑ k, a k * entry (M + 1) b k =
          ((M + 1 : ℕ) : ℝ) ^ 2 * (2 * (∑ k, a k * b k) - L a b - R a b) := by
      unfold entry L R
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hL (a b : Fin (M + 1) → ℝ) : L a b =
        -(a 0 * b 0) + ∑ k : Fin M, a k.succ * b k.castSucc := by
      unfold L
      rw [Fin.sum_univ_succ]
      rw [dif_pos (show (0 : Fin (M + 1)).val = 0 from rfl), mul_neg]
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        dif_neg not_false, Nat.add_one_sub_one]
      rfl
    have hR (a b : Fin (M + 1) → ℝ) : R a b =
        (∑ k : Fin M, a k.castSucc * b k.succ) - a (Fin.last M) * b (Fin.last M) := by
      unfold R
      rw [Fin.sum_univ_castSucc, sub_eq_add_neg]
      simp only [Fin.val_castSucc, Nat.add_lt_add_iff_right, Fin.isLt, dif_pos,
        Fin.val_last, lt_self_iff_false, dif_neg not_false, mul_neg]
      rfl
    have hdot : ∑ k, u k * v k = ∑ k, v k * u k :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h₁ : ∑ k : Fin M, u k.succ * v k.castSucc = ∑ k : Fin M, v k.castSucc * u k.succ :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h₂ : ∑ k : Fin M, u k.castSucc * v k.succ = ∑ k : Fin M, v k.succ * u k.castSucc :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hform, hform, hdot, hL, hL, hR, hR, h₁, h₂]
    ring

private lemma mu_strict {N : ℕ} : StrictMono (mu N) := by
  intro i j hij
  have hn := grid_pos i
  have hi := angle_pos i
  have hj := angle_pos j
  have h : angle i < angle j := by
    have hh : (i.val : ℝ) < j.val := by exact_mod_cast hij
    unfold angle
    gcongr
  have hs := Real.strictMonoOn_sin
    (show angle i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], angle_le i⟩)
    (show angle j ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], angle_le j⟩) h
  have hp := Real.sin_pos_of_pos_of_lt_pi hi ((angle_le i).trans_lt (by linarith [Real.pi_pos]))
  change ((N : ℝ) * (2 * Real.sin (angle i))) ^ 2 <
    ((N : ℝ) * (2 * Real.sin (angle j))) ^ 2
  gcongr

private lemma mode_orthogonal {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ∑ k, mode N i k * mode N j k = 0 := by
  have h := entry_symm (mode N i) (mode N j)
  simp_rw [entry_mode] at h
  let s := ∑ k, mode N i k * mode N j k
  have h₁ : ∑ k, mode N i k * (mu N j * mode N j k) = mu N j * s := by
    unfold s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₂ : ∑ k, mode N j k * (mu N i * mode N i k) = mu N i * s := by
    unfold s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h₁, h₂] at h
  have hz : (mu N i - mu N j) * s = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (mu_strict.injective.ne hij))

private def normMode {N : ℕ} (i : Fin N) : ℝ := ∑ k, mode N i k ^ 2

private lemma normMode_bounds {N : ℕ} (i : Fin N) :
    (N : ℝ) / 2 ≤ normMode i ∧ normMode i ≤ N := by
  have hn := grid_pos i
  have upper : normMode i ≤ N := calc
    _ ≤ ∑ _k : Fin N, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.sin_sq_le_one _
    _ = _ := by simp
  refine ⟨?_, upper⟩
  let t := freq i
  have ht : (N : ℝ) * t = ((i.val + 1 : ℕ) : ℝ) * Real.pi := freq_end i
  have hs (k : Fin N) : mode N i k ^ 2 = (1 - Real.cos ((2 * (k.val : ℝ) + 1) * t)) / 2 := by
    rw [mode_eq]
    have he : (2 * (k.val : ℝ) + 1) * t = 2 * (((k.val : ℝ) + 1 / 2) * freq i) := by
      dsimp [t]
      ring
    rw [he, Real.cos_two_mul_eq_one_sub]
    ring
  by_cases h : i.val + 1 = N
  · have he : t = Real.pi := by
      rw [h] at ht
      exact mul_left_cancel₀ hn.ne' ht
    have hone (k : Fin N) : mode N i k ^ 2 = 1 := by
      rw [hs, he, show (2 * (k.val : ℝ) + 1) * Real.pi =
        (k.val : ℝ) * (2 * Real.pi) + Real.pi by ring, Real.cos_nat_mul_two_pi_add_pi]
      norm_num
    simp only [normMode, hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  · have hi : (i.val : ℝ) + 1 < N := by
      exact_mod_cast (show i.val + 1 < N by omega)
    have ht₀ : 0 < t := by dsimp [t, freq]; positivity [angle_pos i]
    have htπ : t < Real.pi := by
      apply lt_of_mul_lt_mul_left _ hn.le
      rw [ht, Nat.cast_add, Nat.cast_one]
      exact mul_lt_mul_of_pos_right hi Real.pi_pos
    have hsin := Real.sin_pos_of_pos_of_lt_pi ht₀ htπ
    have hstep (k : ℕ) :
        2 * Real.sin t * Real.cos ((2 * (k : ℝ) + 1) * t) =
          Real.sin (2 * ((k + 1 : ℕ) : ℝ) * t) - Real.sin (2 * (k : ℝ) * t) := by
      rw [show 2 * ((k + 1 : ℕ) : ℝ) * t = (2 * (k : ℝ) + 1) * t + t by push_cast; ring,
        show 2 * (k : ℝ) * t = (2 * (k : ℝ) + 1) * t - t by ring,
        Real.sin_add, Real.sin_sub]
      ring
    have hsum : ∑ k ∈ Finset.range N, Real.cos ((2 * (k : ℝ) + 1) * t) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero two_ne_zero hsin.ne')
      rw [Finset.mul_sum]
      simp_rw [hstep]
      rw [Finset.sum_range_sub (fun k : ℕ => Real.sin (2 * (k : ℝ) * t)) N,
        show 2 * (N : ℝ) * t = ((2 * (i.val + 1) : ℕ) : ℝ) * Real.pi by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          linear_combination 2 * ht]
      simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero, Real.sin_nat_mul_pi]
    unfold normMode
    simp_rw [hs, ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.cos ((2 * (k : ℝ) + 1) * t)), hsum]
    simp

private lemma mu_bounds {N : ℕ} (i : Fin N) :
    4 * ((i.val : ℝ) + 1) ^ 2 ≤ mu N i ∧ mu N i ≤ Real.pi ^ 2 * ((i.val : ℝ) + 1) ^ 2 := by
  have hn := grid_pos i
  have h := gamma_bounds i
  have hp : 0 ≤ (2 : ℝ) * ((i.val : ℝ) + 1) := by positivity
  have hg := hp.trans h.1
  unfold mu
  rw [← show (2 * ((i.val : ℝ) + 1)) ^ 2 = 4 * ((i.val : ℝ) + 1) ^ 2 by ring,
    ← mul_pow]
  exact ⟨pow_le_pow_left₀ hp h.1 _, pow_le_pow_left₀ hg h.2 _⟩

private abbrev Grid (N : ℕ) := Fin N → Fin N → ℝ
private abbrev Pair (N : ℕ) := Fin N × Fin N

private def xMap (N : ℕ) : Grid N →ₗ[ℝ] Grid N where
  toFun := dx
  map_add' u v := by
    funext k l
    simp only [dx, entry, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c u := by
    funext k l
    simp only [dx, entry, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private def yMap (N : ℕ) : Grid N →ₗ[ℝ] Grid N where
  toFun := dy
  map_add' u v := by
    funext k l
    simp only [dy, entry, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c u := by
    funext k l
    simp only [dy, entry, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private def basis {N : ℕ} (p : Pair N) : Grid N :=
  fun k l => mode N p.1 k * mode N p.2 l

private def synth {N : ℕ} (t : Pair N → ℝ) : Grid N :=
  ∑ p, t p • basis p

private lemma x_basis {N : ℕ} (p : Pair N) : xMap N (basis p) = mu N p.1 • basis p := by
  funext k l
  change entry N (fun r => mode N p.1 r * mode N p.2 l) k = _
  have h (c : ℝ) (u : Fin N → ℝ) :
      entry N (fun r => u r * c) k = entry N u k * c := by
    unfold entry
    split_ifs <;> ring
  rw [h, entry_mode]
  simp only [basis, Pi.smul_apply, smul_eq_mul]
  ring

private lemma y_basis {N : ℕ} (p : Pair N) : yMap N (basis p) = mu N p.2 • basis p := by
  funext k l
  change entry N (fun r => mode N p.1 k * mode N p.2 r) l = _
  have h (c : ℝ) (u : Fin N → ℝ) :
      entry N (fun r => c * u r) l = c * entry N u l := by
    unfold entry
    split_ifs <;> ring
  rw [h, entry_mode]
  simp only [basis, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sum_basis {N : ℕ} (p : Pair N) :
    (xMap N + yMap N) (basis p) = (mu N p.1 + mu N p.2) • basis p := by
  rw [LinearMap.add_apply, x_basis, y_basis, add_smul]

private lemma synth_map {N : ℕ} (L : Grid N →ₗ[ℝ] Grid N)
    (w t : Pair N → ℝ) (h : ∀ p, L (basis p) = w p • basis p) :
    L (synth t) = synth (fun p => t p * w p) := by
  simp only [synth, map_sum, map_smul, h, mul_smul]

private def innerGrid {N : ℕ} (u : Grid N) : Grid N →ₗ[ℝ] ℝ where
  toFun v := ∑ k, ∑ l, u k l * v k l
  map_add' v w := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma inner_comm {N : ℕ} (u v : Grid N) : innerGrid u v = innerGrid v u := by
  change (∑ k, ∑ l, u k l * v k l) = ∑ k, ∑ l, v k l * u k l
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma inner_basis {N : ℕ} (p q : Pair N) :
    innerGrid (basis p) (basis q) =
      if p = q then normMode p.1 * normMode p.2 else 0 := by
  have he : innerGrid (basis p) (basis q) =
      (∑ k, mode N p.1 k * mode N q.1 k) * (∑ l, mode N p.2 l * mode N q.2 l) := by
    change (∑ k, ∑ l, basis p k l * basis q k l) = _
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [basis]
      ring
  rw [he]
  split_ifs with h
  · subst q
    simp only [normMode, pow_two]
  · by_cases hp : p.1 = q.1
    · have hq : p.2 ≠ q.2 := fun hq => h (Prod.ext hp hq)
      rw [mode_orthogonal hq, mul_zero]
    · rw [mode_orthogonal hp, zero_mul]

private lemma inner_synth_basis {N : ℕ} (t : Pair N → ℝ) (p : Pair N) :
    innerGrid (synth t) (basis p) = t p * (normMode p.1 * normMode p.2) := by
  rw [inner_comm]
  simp only [synth, map_sum, map_smul, smul_eq_mul, inner_basis]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

private def rho {N : ℕ} (i : Fin N) : ℝ := normMode i / N

private lemma rho_bounds {N : ℕ} (i : Fin N) : (1 / 2 : ℝ) ≤ rho i ∧ rho i ≤ 1 := by
  have hn := grid_pos i
  have h := normMode_bounds i
  unfold rho
  exact ⟨(le_div_iff₀ hn).2 (by linarith [h.1]), (div_le_one hn).2 h.2⟩

private lemma stencil_synth {N : ℕ} (hn : (0 : ℝ) < N) (t : Pair N → ℝ) :
    stencilEnergy N (synth t) =
      ∑ p, t p ^ 2 * ((rho p.1 * rho p.2) *
        (mu N p.2 ^ 2 * (mu N p.1 + mu N p.2) ^ 3)) := by
  let D := xMap N + yMap N
  let Y := yMap N
  let w (p : Pair N) := mu N p.2 ^ 2 * (mu N p.1 + mu N p.2) ^ 3
  have hD (c : Pair N → ℝ) :
      D (synth c) = synth (fun p => c p * (mu N p.1 + mu N p.2)) :=
    synth_map D _ c sum_basis
  have hY (c : Pair N → ℝ) :
      Y (synth c) = synth (fun p => c p * mu N p.2) :=
    synth_map Y _ c y_basis
  have hOp : Y (Y (D (D (D (synth t))))) = synth (fun p => t p * w p) := by
    rw [hD, hD, hD, hY, hY]
    congr 1
    funext p
    dsimp [w]
    ring
  change innerGrid (synth t) (Y (Y (D (D (D (synth t)))))) / (N : ℝ) ^ 2 = _
  rw [hOp]
  conv_lhs => arg 1; arg 2; unfold synth
  simp only [map_sum, map_smul, smul_eq_mul, inner_synth_basis, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold w rho
  field_simp [hn.ne']

private lemma part3 (f : ℝ × ℝ → ℝ) (T : ∀ N, Fin N → Fin N → ℝ) (he : expands f T) :
    uniform (fun N => eigenEnergy (fun i : Fin N => (i.val + 1 : ℝ) ^ 2) (T N)) ↔
      uniform (fun N => stencilEnergy N (sample N f)) := by
  let a (N : ℕ) (i : Fin N) := ((i.val : ℝ) + 1) ^ 2
  have hc (N : ℕ) (hN : 2 ≤ N) :
      256 * eigenEnergy (a N) (T N) ≤ stencilEnergy N (sample N f) ∧
        stencilEnergy N (sample N f) ≤ Real.pi ^ 10 * eigenEnergy (a N) (T N) := by
    let t (p : Pair N) := T N p.1 p.2
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hv : sample N f = synth t := by
      funext k l
      rw [he N k l]
      simp only [synth, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, t, basis, Fintype.sum_prod_type]
    rw [hv, stencil_synth hn]
    let W (p : Pair N) := a N p.2 ^ 2 * (a N p.1 + a N p.2) ^ 3
    let U (p : Pair N) := mu N p.2 ^ 2 * (mu N p.1 + mu N p.2) ^ 3
    let R (p : Pair N) := rho p.1 * rho p.2
    have hW : eigenEnergy (a N) (T N) = ∑ p, t p ^ 2 * W p := by
      rw [Fintype.sum_prod_type]
      rfl
    have hb (p : Pair N) : 256 * W p ≤ R p * U p ∧ R p * U p ≤ Real.pi ^ 10 * W p := by
      have ha (i : Fin N) : 0 ≤ a N i := sq_nonneg _
      have hm (i : Fin N) : 0 ≤ mu N i := sq_nonneg _
      have hw : 0 ≤ W p := by dsimp [W]; positivity [ha p.1, ha p.2]
      have hu : 0 ≤ U p := by dsimp [U]; positivity [hm p.1, hm p.2]
      have hwl : (4 : ℝ) ^ 5 * W p ≤ U p := by
        dsimp [W, U]
        rw [← weight_scale]
        exact weight_mono (by positivity [ha p.1]) (by positivity [ha p.2])
          (mu_bounds p.1).1 (mu_bounds p.2).1
      have hwu : U p ≤ Real.pi ^ 10 * W p := by
        dsimp [W, U]
        rw [show Real.pi ^ 10 = (Real.pi ^ 2) ^ 5 by ring, ← weight_scale]
        exact weight_mono (hm p.1) (hm p.2) (mu_bounds p.1).2 (mu_bounds p.2).2
      have hr (i : Fin N) : 0 ≤ rho i := (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.trans (rho_bounds i).1
      have hl : 1 / 4 ≤ R p := by
        calc
          _ = (1 / 2 : ℝ) * (1 / 2) := by norm_num
          _ ≤ _ := mul_le_mul (rho_bounds p.1).1 (rho_bounds p.2).1 (by norm_num) (hr p.1)
      have hh : R p ≤ 1 := mul_le_one₀ (rho_bounds p.1).2 (hr p.2) (rho_bounds p.2).2
      constructor
      · calc
          _ = (1 / 4 : ℝ) * ((4 : ℝ) ^ 5 * W p) := by ring
          _ ≤ _ := mul_le_mul hl hwl (by positivity [hw]) (mul_nonneg (hr p.1) (hr p.2))
      · calc
          _ ≤ 1 * U p := mul_le_mul_of_nonneg_right hh hu
          _ ≤ _ := by simpa only [one_mul] using hwu
    rw [hW, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun p _ => ?_
      calc
        _ = t p ^ 2 * (256 * W p) := by ring
        _ ≤ t p ^ 2 * (R p * U p) := mul_le_mul_of_nonneg_left (hb p).1 (sq_nonneg _)
        _ = _ := rfl
    · refine Finset.sum_le_sum fun p _ => ?_
      calc
        _ = t p ^ 2 * (R p * U p) := rfl
        _ ≤ t p ^ 2 * (Real.pi ^ 10 * W p) := mul_le_mul_of_nonneg_left (hb p).2 (sq_nonneg _)
        _ = _ := by ring
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨Real.pi ^ 10 * C, fun N hN =>
      (hc N hN).2.trans (mul_le_mul_of_nonneg_left (hC N hN) (by positivity))⟩
  · rintro ⟨C, hC⟩
    refine ⟨C / 256, fun N hN => (le_div_iff₀ (by norm_num)).2 ?_⟩
    rw [mul_comm]
    exact (hc N hN).1.trans (hC N hN)

end OMA.S_mo_250904

theorem OMA.solution : type_of% @OMA.S_mo_250904.main :=
  ⟨OMA.S_mo_250904.part1, OMA.S_mo_250904.part2, OMA.S_mo_250904.part3⟩
