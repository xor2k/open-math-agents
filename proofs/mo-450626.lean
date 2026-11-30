import OMAStatements.S_mo_450626
import Mathlib

namespace OMA.P_mo_450626

open Finset Filter MeasureTheory ProbabilityTheory

/-- distribution function of the exponential law -/
noncomputable def F (t : ℝ) : ℝ := 1 - Real.exp (-t)

lemma F_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ F t := by
  unfold F
  have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

lemma F_le_one (t : ℝ) : F t ≤ 1 := by
  unfold F
  have := Real.exp_pos (-t)
  linarith

lemma F_lip {y y' : ℝ} (h0 : 0 ≤ y') (h : y' ≤ y) : F y - F y' ≤ y - y' := by
  unfold F
  have h1 : Real.exp (-y) = Real.exp (-y') * Real.exp (-(y - y')) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 1 - (y - y') ≤ Real.exp (-(y - y')) := by
    have := Real.add_one_le_exp (-(y - y'))
    linarith
  have h3 : Real.exp (-y') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : 0 < Real.exp (-y') := Real.exp_pos _
  rw [h1]
  nlinarith [mul_nonneg h4.le (sub_nonneg.mpr h2), mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h)]

lemma F_mono {y y' : ℝ} (h : y' ≤ y) : F y' ≤ F y := by
  unfold F
  have : Real.exp (-y) ≤ Real.exp (-y') := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma F_abs {y y' : ℝ} (h0 : 0 ≤ y) (h0' : 0 ≤ y') : |F y - F y'| ≤ |y - y'| := by
  rcases le_total y' y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (F_mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact F_lip h0' h
  · rw [abs_sub_comm, abs_sub_comm y y', abs_of_nonneg (sub_nonneg.mpr (F_mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact F_lip h0 h

/-- the score of row n after k observations, for a fixed sample -/
noncomputable def sc (x : ℕ → ℝ) (s : ℝ) (n k : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0 (fun i a =>
    a + (if x i ≤ s + a then (1 : ℝ) / (n : ℝ) else 0)) k

/-- the number of observations at most t among the first k -/
noncomputable def cnt (x : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, (if x i ≤ t then (1 : ℝ) else 0)

section det
variable (x : ℕ → ℝ) (s : ℝ) (n : ℕ)

lemma sc_succ (k : ℕ) : sc x s n (k + 1) =
    sc x s n k + (if x k ≤ s + sc x s n k then (1 : ℝ) / (n : ℝ) else 0) := rfl

lemma cnt_succ (t : ℝ) (k : ℕ) : cnt x t (k + 1) = cnt x t k + (if x k ≤ t then 1 else 0) :=
  sum_range_succ _ _

lemma u_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity

lemma sc_mono {k k' : ℕ} (h : k ≤ k') : sc x s n k ≤ sc x s n k' := by
  apply monotone_nat_of_le_succ _ h
  intro i
  rw [sc_succ]
  have := u_nonneg n
  split_ifs <;> linarith

lemma sc_nonneg (k : ℕ) : 0 ≤ sc x s n k := sc_mono x s n (Nat.zero_le k)

lemma cnt_nonneg (t : ℝ) (k : ℕ) : 0 ≤ cnt x t k := by
  unfold cnt
  apply sum_nonneg
  intro i _
  split_ifs <;> norm_num

lemma cnt_le (t : ℝ) (k : ℕ) : cnt x t k ≤ k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    rw [cnt_succ]
    push_cast
    split_ifs <;> linarith

lemma lower {k k' : ℕ} (hkk : k ≤ k') (t : ℝ) (ht : t ≤ s + sc x s n k) :
    (cnt x t k' - cnt x t k) * (1 / (n : ℝ)) ≤ sc x s n k' - sc x s n k := by
  induction k', hkk using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [cnt_succ, sc_succ]
    have hm := sc_mono x s n hi
    have u0 := u_nonneg n
    split_ifs with h1 h2 h2 <;> nlinarith

lemma upper (k k' : ℕ) (t : ℝ) (ht : s + sc x s n k' ≤ t) :
    ∀ i, k ≤ i → i ≤ k' → sc x s n i - sc x s n k ≤ (cnt x t i - cnt x t k) * (1 / (n : ℝ)) := by
  intro i hki
  induction i, hki using Nat.le_induction with
  | base => intro _; simp
  | succ j hj ih =>
    intro hjk
    have ih' := ih (by omega)
    rw [cnt_succ, sc_succ]
    have hm := sc_mono x s n (show j ≤ k' by omega)
    have u0 := u_nonneg n
    split_ifs with h1 h2 h2 <;> nlinarith

lemma stepb {k i : ℕ} (hki : k ≤ i) :
    sc x s n i - sc x s n k ≤ ((i : ℝ) - k) * (1 / (n : ℝ)) := by
  induction i, hki using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [sc_succ]
    push_cast
    have u0 := u_nonneg n
    split_ifs <;> nlinarith

end det

lemma U (c : ℕ → ℝ) (f : ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ k) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) (h : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * c k) atTop (nhds f)) (ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |c k - k * f| ≤ ε * n := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h ε hε
  filter_upwards [eventually_ge_atTop (⌈(K : ℝ) / ε⌉₊ + K)] with n hn k hk
  have hnK : (K : ℝ) ≤ ε * n := by
    have h1 : (K : ℝ) / ε ≤ ⌈(K : ℝ) / ε⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(K : ℝ) / ε⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (Nat.le_add_right _ _).trans hn
    have h3 : (K : ℝ) / ε ≤ n := h1.trans h2
    rw [div_le_iff₀ hε] at h3
    linarith
  rcases Nat.lt_or_ge k (K + 1) with hk1 | hk1
  · have hkK : (k : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp hk1
    have h0 := hc0 k
    have h1 := hc1 k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkf : (k : ℝ) * f ≤ k := by nlinarith
    have hkf0 : 0 ≤ (k : ℝ) * f := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h4 := hK k (by omega)
    rw [Real.dist_eq] at h4
    have e : c k - k * f = k * ((k : ℝ)⁻¹ * c k - f) := by field_simp
    rw [e, abs_mul, abs_of_pos hkpos]
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
    calc (k : ℝ) * |(k : ℝ)⁻¹ * c k - f| ≤ k * ε := mul_le_mul_of_nonneg_left h4.le hkpos.le
      _ ≤ n * ε := mul_le_mul_of_nonneg_right hkn hε.le
      _ = ε * n := mul_comm _ _

lemma block (x : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s) (M n : ℕ) (hM : 1 ≤ M) (hn : M * M ≤ n) (I : ℕ)
    (hI : (s + 1) * M + 3 ≤ I)
    (hP : ∀ i ≤ I, ∀ k ≤ n,
      |cnt x ((i : ℝ) / M) k - k * F ((i : ℝ) / M)| * (1 / (n : ℝ)) ≤ (1 / (M : ℝ)) ^ 2)
    (k k' : ℕ) (hkk : k ≤ k') (hk' : k' ≤ n)
    (hL1 : ((k' : ℝ) - k) * (1 / (n : ℝ)) ≤ 1 / (M : ℝ) + 1 / (n : ℝ))
    (hL2 : 1 / (M : ℝ) - 1 / (n : ℝ) ≤ ((k' : ℝ) - k) * (1 / (n : ℝ))) :
    |sc x s n k' - sc x s n k - (1 / (M : ℝ)) * F (s + sc x s n k)| ≤ 6 * (1 / (M : ℝ)) ^ 2 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hnpos' : 0 < n := lt_of_lt_of_le (Nat.mul_pos hM hM) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnpos'
  have hMn : (M : ℝ) * M ≤ n := by exact_mod_cast hn
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set δ : ℝ := 1 / (M : ℝ) with hδ
  set u : ℝ := 1 / (n : ℝ) with hu
  have hδpos : 0 < δ := by positivity
  have hupos : 0 < u := by positivity
  have hMδ : (M : ℝ) * δ = 1 := by rw [hδ]; field_simp
  have hnu : (n : ℝ) * u = 1 := by rw [hu]; field_simp
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hMpos]; exact hM1
  have huδ : u ≤ δ ^ 2 := by
    rw [hu, hδ, one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]; exact hMn
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  set b := sc x s n k with hb
  set b' := sc x s n k' with hb'
  have hb0 : 0 ≤ b := sc_nonneg x s n k
  have hb1 : b ≤ 1 := by
    have h1 : b - 0 ≤ ((k : ℝ) - (0 : ℕ)) * u := stepb x s n (Nat.zero_le k)
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hkk.trans hk'
    have : ((k : ℝ) - (0 : ℕ)) * u ≤ n * u := by
      push_cast
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_right hkn hupos.le
    linarith
  have hsb : 0 ≤ (s + b) * M := by positivity
  set i := ⌊(s + b) * M⌋₊ with hi
  have hi1 : (i : ℝ) ≤ (s + b) * M := Nat.floor_le hsb
  have hi2 : (s + b) * M < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hiI : (i : ℝ) + 3 ≤ I := by
    have : (s + b) * M ≤ (s + 1) * M := mul_le_mul_of_nonneg_right (by linarith) hMpos.le
    linarith
  have hiI1 : i ≤ I := by
    have : (i : ℝ) ≤ I := by linarith
    exact_mod_cast this
  have hiI3 : i + 3 ≤ I := by exact_mod_cast hiI
  set tm : ℝ := (i : ℝ) / M with htm
  set tp : ℝ := ((i + 3 : ℕ) : ℝ) / M with htp
  have etm : tm = i * δ := by rw [htm, hδ]; ring
  have etp : tp = i * δ + 3 * δ := by rw [htp, hδ]; push_cast; ring
  have esb : (s + b) * M * δ = s + b := by rw [mul_assoc, hMδ, mul_one]
  have htm1 : tm ≤ s + b := by
    rw [etm, ← esb]
    exact mul_le_mul_of_nonneg_right hi1 hδpos.le
  have htm2 : s + b < tm + δ := by
    have := mul_lt_mul_of_pos_right hi2 hδpos
    rw [esb] at this
    rw [etm]
    linarith
  have htm0 : 0 ≤ tm := by rw [etm]; positivity
  have htp1 : tp = tm + 3 * δ := by rw [etp, etm]
  -- bounds from the uniform law
  have ab : ∀ a : ℝ, |a| * u ≤ δ ^ 2 → -(δ ^ 2) ≤ a * u ∧ a * u ≤ δ ^ 2 := by
    intro a ha
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self a) hupos.le
    have h2 := mul_le_mul_of_nonneg_right (neg_abs_le a) hupos.le
    constructor <;> linarith
  have Pm' := ab _ (hP i hiI1 k' hk')
  have Pm := ab _ (hP i hiI1 k (hkk.trans hk'))
  have Pp' := ab _ (hP (i + 3) hiI3 k' hk')
  have Pp := ab _ (hP (i + 3) hiI3 k (hkk.trans hk'))
  rw [← htm] at Pm Pm'
  rw [← htp] at Pp Pp'
  have hFb0 : 0 ≤ F (s + b) := F_nonneg (by linarith)
  have hFm0 : 0 ≤ F tm := F_nonneg htm0
  have hFm1 : F tm ≤ 1 := F_le_one _
  have hFp0 : 0 ≤ F tp := F_nonneg (by rw [htp1]; linarith)
  have hFp1 : F tp ≤ 1 := F_le_one _
  have hFm : F (s + b) - δ ≤ F tm := by
    have := F_lip htm0 htm1
    linarith
  have hFp : F tp ≤ F (s + b) + 3 * δ := by
    have := F_lip (show 0 ≤ s + b by linarith) (show s + b ≤ tp by rw [htp1]; linarith)
    rw [htp1] at this ⊢
    linarith
  have hlow : (cnt x tm k' - cnt x tm k) * u ≤ b' - b := lower x s n hkk tm htm1
  have hstep : b' - b ≤ ((k' : ℝ) - k) * u := stepb x s n hkk
  have hup0 : s + b' ≤ tp := by rw [htp1]; linarith
  have hup : b' - b ≤ (cnt x tp k' - cnt x tp k) * u := upper x s n k k' tp hup0 k' hkk le_rfl
  rw [abs_le]
  constructor
  · have A : ((k' : ℝ) - k) * u * F tm - 2 * δ ^ 2 ≤ (cnt x tm k' - cnt x tm k) * u := by
      linarith [Pm'.1, Pm.2]
    have B : (δ - u) * F tm ≤ ((k' : ℝ) - k) * u * F tm :=
      mul_le_mul_of_nonneg_right hL2 hFm0
    have C : δ * (F (s + b) - δ) ≤ δ * F tm := mul_le_mul_of_nonneg_left hFm hδpos.le
    have D : u * F tm ≤ u := mul_le_of_le_one_right hupos.le hFm1
    linarith [hlow, A, B, C, D, huδ]
  · have A : (cnt x tp k' - cnt x tp k) * u ≤ ((k' : ℝ) - k) * u * F tp + 2 * δ ^ 2 := by
      linarith [Pp'.2, Pp.1]
    have B : ((k' : ℝ) - k) * u * F tp ≤ (δ + u) * F tp :=
      mul_le_mul_of_nonneg_right hL1 hFp0
    have C : δ * F tp ≤ δ * (F (s + b) + 3 * δ) := mul_le_mul_of_nonneg_left hFp hδpos.le
    have D : u * F tp ≤ u := mul_le_of_le_one_right hupos.le hFp1
    linarith [hup, A, B, C, D, huδ]

/-- Euler scheme for the limiting equation -/
noncomputable def eu (s δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => eu s δ j + δ * F (s + eu s δ j)

lemma eu_nonneg (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (j : ℕ) : 0 ≤ eu s δ j := by
  induction j with
  | zero => simp [eu]
  | succ j ih =>
    rw [eu]
    have := F_nonneg (show 0 ≤ s + eu s δ j by linarith)
    positivity

lemma det (x : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s) (M n : ℕ) (hM : 1 ≤ M) (hn : M * M ≤ n) (I : ℕ)
    (hI : (s + 1) * M + 3 ≤ I)
    (hP : ∀ i ≤ I, ∀ k ≤ n,
      |cnt x ((i : ℝ) / M) k - k * F ((i : ℝ) / M)| * (1 / (n : ℝ)) ≤ (1 / (M : ℝ)) ^ 2) :
    |sc x s n n - eu s (1 / (M : ℝ)) M| ≤ 12 * (1 / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMpos' : 0 < M := hM
  have hnpos' : 0 < n := lt_of_lt_of_le (Nat.mul_pos hM hM) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnpos'
  set δ : ℝ := 1 / (M : ℝ) with hδ
  set u : ℝ := 1 / (n : ℝ) with hu
  have hδpos : 0 < δ := by positivity
  have hupos : 0 < u := by positivity
  have hMδ : (M : ℝ) * δ = 1 := by rw [hδ]; field_simp
  have hnu : (n : ℝ) * u = 1 := by rw [hu]; field_simp
  have key : ∀ j, j ≤ M →
      |sc x s n (j * n / M) - eu s δ j| ≤ 6 * δ * ((1 + δ) ^ j - 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : sc x s n 0 = 0 := rfl
      simp [eu, h0]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      set q := j * n / M with hq
      set q' := (j + 1) * n / M with hq'
      have hqq : q ≤ q' := Nat.div_le_div_right (Nat.mul_le_mul_right n (by omega))
      have hq'n : q' ≤ n := by
        rw [hq']
        calc (j + 1) * n / M ≤ M * n / M := Nat.div_le_div_right (Nat.mul_le_mul_right n hj)
          _ = n := Nat.mul_div_cancel_left n hMpos'
      have d1 := Nat.div_add_mod (j * n) M
      have d2 := Nat.div_add_mod ((j + 1) * n) M
      have m1 := Nat.mod_lt (j * n) hMpos'
      have m2 := Nat.mod_lt ((j + 1) * n) hMpos'
      rw [← hq] at d1
      rw [← hq'] at d2
      have c1 : M * q' ≤ M * q + n + M := by
        have : (j + 1) * n = j * n + n := by ring
        omega
      have c2 : M * q + n ≤ M * q' + M := by
        have : (j + 1) * n = j * n + n := by ring
        omega
      have r1 : (M : ℝ) * ((q' : ℝ) - q) ≤ n + M := by
        have : ((M * q' : ℕ) : ℝ) ≤ ((M * q + n + M : ℕ) : ℝ) := by exact_mod_cast c1
        push_cast at this
        linarith
      have r2 : (n : ℝ) - M ≤ (M : ℝ) * ((q' : ℝ) - q) := by
        have : ((M * q + n : ℕ) : ℝ) ≤ ((M * q' + M : ℕ) : ℝ) := by exact_mod_cast c2
        push_cast at this
        linarith
      have eL : ((q' : ℝ) - q) * u = ((M : ℝ) * ((q' : ℝ) - q)) * (δ * u) := by
        have : ((M : ℝ) * ((q' : ℝ) - q)) * (δ * u) = ((M : ℝ) * δ) * (((q' : ℝ) - q) * u) := by
          ring
        rw [this, hMδ, one_mul]
      have hδu : 0 ≤ δ * u := by positivity
      have hL1 : ((q' : ℝ) - q) * u ≤ δ + u := by
        rw [eL]
        calc ((M : ℝ) * ((q' : ℝ) - q)) * (δ * u) ≤ ((n : ℝ) + M) * (δ * u) :=
              mul_le_mul_of_nonneg_right r1 hδu
          _ = ((n : ℝ) * u) * δ + ((M : ℝ) * δ) * u := by ring
          _ = δ + u := by rw [hnu, hMδ, one_mul, one_mul]
      have hL2 : δ - u ≤ ((q' : ℝ) - q) * u := by
        rw [eL]
        calc δ - u = ((n : ℝ) * u) * δ - ((M : ℝ) * δ) * u := by rw [hnu, hMδ, one_mul, one_mul]
          _ = ((n : ℝ) - M) * (δ * u) := by ring
          _ ≤ ((M : ℝ) * ((q' : ℝ) - q)) * (δ * u) := mul_le_mul_of_nonneg_right r2 hδu
      have hb := block x s hs M n hM hn I hI hP q q' hqq hq'n hL1 hL2
      rw [← hδ] at hb
      have he : eu s δ (j + 1) = eu s δ j + δ * F (s + eu s δ j) := rfl
      rw [he]
      have hb0 := sc_nonneg x s n q
      have he0 := eu_nonneg s δ hs hδpos.le j
      have hF := F_abs (show 0 ≤ s + sc x s n q by linarith) (show 0 ≤ s + eu s δ j by linarith)
      have e2 : s + sc x s n q - (s + eu s δ j) = sc x s n q - eu s δ j := by ring
      rw [e2] at hF
      have hD0 := abs_nonneg (sc x s n q - eu s δ j)
      have hF' := abs_le.mp hF
      have h5 : δ * (F (s + sc x s n q) - F (s + eu s δ j)) ≤ δ * |sc x s n q - eu s δ j| :=
        mul_le_mul_of_nonneg_left hF'.2 hδpos.le
      have h6 : δ * (-|sc x s n q - eu s δ j|) ≤ δ * (F (s + sc x s n q) - F (s + eu s δ j)) :=
        mul_le_mul_of_nonneg_left hF'.1 hδpos.le
      have h7 : (1 + δ) * |sc x s n q - eu s δ j| ≤ (1 + δ) * (6 * δ * ((1 + δ) ^ j - 1)) :=
        mul_le_mul_of_nonneg_left ih' (by linarith)
      have hb2 := abs_le.mp hb
      have hih := abs_le.mp (le_refl |sc x s n q - eu s δ j|)
      rw [pow_succ, abs_le]
      constructor
      · linarith [hb2.1, h6, hih.1, h7]
      · linarith [hb2.2, h5, hih.2, h7]
  have hfin := key M le_rfl
  rw [Nat.mul_div_cancel_left n hMpos'] at hfin
  have hpow : (1 + δ) ^ M ≤ 3 := by
    have h1 : (1 + δ) ^ M ≤ (Real.exp δ) ^ M :=
      pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp δ; linarith) M
    have h2 : (Real.exp δ) ^ M = Real.exp 1 := by
      rw [← Real.exp_nat_mul, hMδ]
    have h3 := Real.exp_one_lt_d9
    rw [h2] at h1
    linarith
  have : 6 * δ * ((1 + δ) ^ M - 1) ≤ 12 * δ := by nlinarith
  linarith

lemma conv (S : ℕ → ℝ)
    (hS : ∀ M : ℕ, 1 ≤ M → ∃ c : ℝ, ∀ᶠ n in atTop, |S n - c| ≤ 12 * (1 / (M : ℝ))) :
    ∃ l : ℝ, Tendsto S atTop (nhds l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (24 / ε)
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM1 : 1 ≤ M := by exact_mod_cast hMpos
  obtain ⟨c, hc⟩ := hS M hM1
  rw [eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  refine ⟨N, fun n hn => ?_⟩
  have h1 := abs_le.mp (hN n hn)
  have h2 := abs_le.mp (hN N le_rfl)
  have hd : 12 * (1 / (M : ℝ)) + 12 * (1 / (M : ℝ)) < ε := by
    have e : 12 * (1 / (M : ℝ)) + 12 * (1 / (M : ℝ)) = 24 / M := by ring
    rw [e, div_lt_iff₀ hMpos]
    rw [div_lt_iff₀ hε] at hM
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma detAll (x : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (H : ∀ (i M : ℕ), Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * cnt x ((i : ℝ) / (M : ℝ)) k) atTop
      (nhds (F ((i : ℝ) / (M : ℝ))))) :
    ∃ l : ℝ, Tendsto (fun n => sc x s n n) atTop (nhds l) := by
  apply conv
  intro M hM
  refine ⟨eu s (1 / (M : ℝ)) M, ?_⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set I := ⌈(s + 1) * M + 3⌉₊ with hI
  have hev : ∀ i ∈ range (I + 1), ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      |cnt x ((i : ℝ) / M) k - k * F ((i : ℝ) / M)| ≤ (1 / (M : ℝ)) ^ 2 * n := by
    intro i _
    exact U (cnt x ((i : ℝ) / M)) (F ((i : ℝ) / M)) (cnt_nonneg x _) (cnt_le x _)
      (F_nonneg (by positivity)) (F_le_one _) (H i M) _ (by positivity)
  have hev' := (eventually_all_finset (range (I + 1))).mpr hev
  filter_upwards [hev', eventually_ge_atTop (M * M)] with n hP hn
  have hnpos' : 0 < n := lt_of_lt_of_le (Nat.mul_pos hM hM) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnpos'
  apply det x s hs M n hM hn I (Nat.le_ceil _)
  intro i hi k hk
  have := hP i (mem_range.mpr (by omega)) k hk
  rw [mul_one_div, div_le_iff₀ hnpos]
  exact this

lemma slln {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hid : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hexp : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → (μ {ω | x < X k ω}).toReal = Real.exp (-x))
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * cnt (fun i => X i ω) t k) atTop
      (nhds (F t)) := by
  let g : ℝ → ℝ := fun y => if y ≤ t then 1 else 0
  have hg : Measurable g :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const
  have hint : Integrable (g ∘ X 0) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hg.comp (hm 0)).aestronglyMeasurable
    apply ae_of_all
    intro ω
    simp only [g, Function.comp]
    split_ifs <;> norm_num
  have hsl := strong_law_ae (μ := μ) (fun i => g ∘ X i) hint
    (fun i j hij => (hindep.comp (fun _ => g) (fun _ => hg)).indepFun hij)
    (fun i => (hid i).comp hg)
  have hset : MeasurableSet {ω | t < X 0 ω} := measurableSet_lt measurable_const (hm 0)
  have e1 : g ∘ X 0 = Set.indicator ({ω | t < X 0 ω}ᶜ) 1 := by
    funext ω
    by_cases h : X 0 ω ≤ t
    · have hmem : ω ∈ {ω | t < X 0 ω}ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]; exact h
      rw [Set.indicator_of_mem hmem]
      simp [g, h]
    · have hmem : ω ∉ {ω | t < X 0 ω}ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]; exact h
      rw [Set.indicator_of_notMem hmem]
      simp [g, h]
  have hE : μ[g ∘ X 0] = F t := by
    rw [e1, integral_indicator_one hset.compl, probReal_compl_eq_one_sub hset]
    rw [show μ.real {ω | t < X 0 ω} = Real.exp (-t) from hexp 0 t ht]
    rfl
  rw [hE] at hsl
  filter_upwards [hsl] with ω hω
  refine hω.congr fun k => ?_
  rfl

end OMA.P_mo_450626

open OMA.P_mo_450626 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_450626.main := by
  intro Ω _ μ _ X hm hindep hid hexp s hs
  have hall : ∀ᵐ ω ∂μ, ∀ (i M : ℕ),
      Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * cnt (fun j => X j ω) ((i : ℝ) / (M : ℝ)) k)
        Filter.atTop (nhds (F ((i : ℝ) / (M : ℝ)))) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro M
    exact slln μ X hm hindep hid hexp _ (by positivity)
  filter_upwards [hall] with ω hω
  exact detAll (fun j => X j ω) s hs hω
