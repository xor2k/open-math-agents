import OMAStatements.S_mo_127290
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_127290.Helpers

private lemma natSum_eq_sum : ∀ (n : ℕ) (f : Fin n → ℕ), natSum n f = ∑ i, f i
  | 0, f => by simp [natSum]
  | n + 1, f => by
    rw [natSum, Fin.sum_univ_castSucc, natSum_eq_sum n]
    rfl

private lemma intSum_eq_sum : ∀ (n : ℕ) (f : Fin n → ℤ), intSum n f = ∑ i, f i
  | 0, f => by simp [intSum]
  | n + 1, f => by
    rw [intSum, Fin.sum_univ_castSucc, intSum_eq_sum n]
    rfl

private lemma sum_branchDeg (C : StableNodalCurve) :
    (∑ i, branchDeg C.src C.dst i) = 2 * C.δ := by
  simp only [branchDeg, natSum_eq_sum]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
  omega

private lemma degree_pos (C : StableNodalCurve) (i : Fin C.r) :
    1 ≤ dualizingDeg C i := by
  have h := C.stable i
  unfold dualizingDeg
  omega

private lemma nonloop_at_degree_one (C : StableNodalCurve) (i : Fin C.r)
    (hi : dualizingDeg C i = 1) :
    ∃ (e : Fin C.δ) (j : Fin C.r), j ≠ i ∧
      ((C.src e = i ∧ C.dst e = j) ∨ (C.src e = j ∧ C.dst e = i)) := by
  by_contra! h
  have evenSum : ∀ (n : ℕ) (f : Fin n → ℕ),
      (∀ j, f j % 2 = 0) → natSum n f % 2 = 0 := by
    intro n
    induction n with
    | zero => simp [natSum]
    | succ n ih =>
      intro f hf
      rw [natSum]
      have h₁ := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
      have h₂ := hf (Fin.last n)
      change (natSum n (fun j => f j.castSucc) + f (Fin.last n)) % 2 = 0
      omega
  have hb : branchDeg C.src C.dst i % 2 = 0 := by
    apply evenSum
    intro e
    by_cases hs : C.src e = i <;> by_cases hd : C.dst e = i
    · simp [hs, hd]
    · exact ((h e (C.dst e) hd).1 hs rfl).elim
    · exact ((h e (C.src e) hs).2 rfl hd).elim
    · simp [hs, hd]
  unfold dualizingDeg at hi
  omega

private lemma vanishes_small (C : StableNodalCurve) (active : Fin C.δ → Bool)
    (n : ℤ) (hn : 2 ≤ n) (b : Fin C.r → ℤ) (hb : ∀ i, b i < n - 1) :
    VanishesGlobally C active (fun i => (1 - n) * dualizingDeg C i + b i) := by
  intro supp hs i
  apply hs.1
  change (1 - n) * dualizingDeg C i + b i < 0
  have h := mul_le_mul_of_nonpos_left (degree_pos C i) (show 1 - n ≤ 0 by omega)
  simp only [mul_one] at h
  have := hb i
  omega

private lemma vanishes_pair (C : StableNodalCurve) (active : Fin C.δ → Bool)
    (ha : ∀ e, C.src e ≠ C.dst e → active e = true)
    (n : ℤ) (hn : 3 ≤ n) (p q : Fin C.r) :
    VanishesGlobally C active
      (fun i => (1 - n) * dualizingDeg C i + (if i = p then 1 else 0) +
        (if i = q then 1 else 0)) := by
  intro supp hs i
  let d (j : Fin C.r) : ℤ := (1 - n) * dualizingDeg C j + (if j = p then 1 else 0) +
    (if j = q then 1 else 0)
  have bound (j : Fin C.r) : (1 - n) * dualizingDeg C j ≤ -2 * dualizingDeg C j :=
    mul_le_mul_of_nonneg_right (by omega) (by have := degree_pos C j; omega)
  by_cases hneg : d i < 0
  · exact hs.1 i hneg
  have hbi := bound i
  have hi := degree_pos C i
  have hpq : i = p ∧ i = q ∧ dualizingDeg C i = 1 ∧ d i = 0 := by
    dsimp [d] at hneg ⊢
    split_ifs at hneg ⊢ <;> omega
  obtain ⟨hip, hiq, hdi, hzero⟩ := hpq
  obtain ⟨e, j, hji, he⟩ := nonloop_at_degree_one C i hdi
  have he' : C.src e ≠ C.dst e := by
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    · exact Ne.symm hji
    · exact hji
  have hjp : j ≠ p := hip ▸ hji
  have hjq : j ≠ q := hiq ▸ hji
  have hjneg : d j < 0 := by
    have := bound j
    have := degree_pos C j
    simp only [d, hjp, hjq, if_false, add_zero]
    omega
  exact hs.2 i j hzero ⟨e, ha e he', he⟩ (hs.1 j hjneg)

lemma partOne : Part1 := by
  intro C
  have hs : intSum C.r (dualizingDeg C) = 2 * arithGenus C - 2 := by
    have hb := congrArg (fun x : ℕ => (x : ℤ)) (sum_branchDeg C)
    push_cast at hb
    simp only [intSum_eq_sum, arithGenus, natSum_eq_sum, dualizingDeg, Nat.cast_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hb]
    ring
  refine ⟨⟨?_, hs⟩, ?_, ?_⟩
  · let i : Fin C.r := ⟨0, C.hr⟩
    have h := Finset.single_le_sum (f := dualizingDeg C)
      (fun j _ => (le_trans (by norm_num) (degree_pos C j))) (Finset.mem_univ i)
    rw [← intSum_eq_sum, hs] at h
    have := degree_pos C i
    omega
  · intro n hn
    simpa only [add_zero] using vanishes_small C (fun _ => true) n hn (fun _ => 0)
      (by intro i; omega)
  · intro n hn
    refine ⟨vanishes_pair C (fun _ => true) (fun _ _ => rfl) n hn, ?_, ?_, ?_, ?_⟩
    · intro p
      have h := vanishes_pair C (fun _ => true) (fun _ _ => rfl) n hn p p
      convert h using 1
      funext i
      split_ifs <;> ring
    · intro p e
      apply vanishes_small C _ n (by omega)
      intro i
      split_ifs <;> omega
    · intro e₁ e₂ _
      simpa only [add_zero] using
        vanishes_small C (fun e => decide (e ≠ e₁ ∧ e ≠ e₂)) n (by omega) (fun _ => 0)
          (by intro i; omega)
    · intro e
      by_cases h : C.src e = C.dst e
      · apply vanishes_pair (hn := hn)
        intro e' he'
        exact decide_eq_true (fun he => he' (he.symm ▸ h))
      · convert vanishes_small C (fun e' => decide (e' ≠ e)) n (by omega)
          (fun i => (if i = C.src e then 1 else 0) + (if i = C.dst e then 1 else 0)) ?_ using 1
        · funext i
          ring
        · intro i
          split_ifs with hs hd
          · exact (h (hs.symm.trans hd)).elim
          all_goals omega

private lemma fps_zero_left (g : FPS) : ∀ n, fpsMul (fun _ => 0) g n = 0
  | 0 => by simp [fpsMul]
  | 1 => by simp [fpsMul]
  | k + 2 => by
    change fpsMul.loop (fun _ => 0) g k (k + 2) = 0
    suffices h : ∀ m, fpsMul.loop (fun _ => 0) g k m = 0 from h _
    intro m
    induction m with
    | zero => simp [fpsMul.loop]
    | succ m ih => simp [fpsMul.loop, ih]

private lemma fps_shift_loop (g : FPS) (k : ℕ) :
    ∀ m, fpsMul.loop (fun n => if n = 1 then 1 else 0) g k (m + 1) = g (k + 1)
  | 0 => by simp [fpsMul.loop]
  | m + 1 => by
    rw [fpsMul.loop, fps_shift_loop g k m]
    simp

private lemma fps_shift (g : FPS) (hg : g 0 = 0) :
    ∀ n, fpsMul (fun j => if j = 1 then 1 else 0) g n = if n < 2 then 0 else g (n - 1)
  | 0 => by simp [fpsMul]
  | 1 => by simp [fpsMul, hg]
  | k + 2 => by
    rw [if_neg (show ¬ k + 2 < 2 by omega)]
    exact fps_shift_loop g k (k + 1)

private lemma maxSq_iff (u : NormNodeAlg) :
    InNodeMaxSq u ↔ (u.1 0 = 0 ∧ u.1 1 = 0 ∧ u.2 0 = 0 ∧ u.2 1 = 0) := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    simp [normAdd, normMul, fpsAdd, fpsMul, ha.1, ha.2, hb.1, hb.2,
      hc.1, hc.2, hd.1, hd.2]
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    let x : FPS := fun n => if n = 1 then 1 else 0
    refine ⟨(x, x), (fun n => u.1 (n + 1), fun n => u.2 (n + 1)),
      (fun _ => 0, fun _ => 0), (fun _ => 0, fun _ => 0),
      ⟨by simp [x], by simp [x]⟩, ⟨h₁, h₃⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
    ext n
    · simp only [normAdd, normMul, fpsAdd, x]
      rw [fps_shift (fun n => u.1 (n + 1)) h₁, fps_zero_left]
      rcases n with _ | _ | k <;> simp [h₀, h₁]
    · simp only [normAdd, normMul, fpsAdd, x]
      rw [fps_shift (fun n => u.2 (n + 1)) h₃, fps_zero_left]
      rcases n with _ | _ | k <;> simp [h₂, h₃]

lemma partTwo : Part2 := by
  refine ⟨?_, maxSq_iff, ?_, ?_⟩
  · intro u
    constructor
    · intro h
      have h₁ := h (fun _ => 1, fun _ => 0)
      have h₂ := h (fun _ => 0, fun _ => 1)
      simp [InNodeRing, normMul, fpsMul] at h₁ h₂
      exact ⟨h₁, h₂.symm⟩
    · intro h v
      simp [InNodeRing, normMul, fpsMul, h.1, h.2]
  · intro c₁ c₂
    exact ⟨(fun n => if n = 1 then c₁ else 0, fun n => if n = 1 then c₂ else 0),
      ⟨by simp, by simp⟩, by simp, by simp⟩
  · intro u h
    rw [maxSq_iff]
    simp [h.1, h.2]

open Filter Topology

private lemma tangent_fraction {f N D : ℚ → ℚ} {v : ℚ}
    (hN : ContinuousAt N 0) (hD : ContinuousAt D 0) (hD0 : D 0 ≠ 0)
    (h : ∀ᶠ u in 𝓝 (0 : ℚ), u ≠ 0 → f u - v * u = u ^ 2 * (N u / D u)) :
    HasBranchTangent f v := by
  let g (u : ℚ) := N u / D u
  let B : ℚ := |g 0| + 1
  have hg : ContinuousAt g 0 := hN.div hD hD0
  have hb : ∀ᶠ u in 𝓝 (0 : ℚ), |g u| < B :=
    hg.abs.eventually_lt continuousAt_const (by dsimp [B]; linarith)
  obtain ⟨l, r, ⟨hl, hr⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and hb)
  change l < 0 at hl
  change 0 < r at hr
  let δ := min (-l) r
  refine ⟨δ, B ^ 2, lt_min (by linarith) hr, sq_nonneg _, ?_⟩
  intro u hu h₁ h₂
  have hδl : δ ≤ -l := min_le_left _ _
  have hδr : δ ≤ r := min_le_right _ _
  obtain ⟨he, huB⟩ := hs (show u ∈ Set.Ioo l r from ⟨by linarith, by linarith⟩)
  have hsq : g u ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (g u)]
    exact pow_le_pow_left₀ (abs_nonneg _) huB.le _
  rw [he hu, mul_pow, ← pow_mul]
  change u ^ 4 * g u ^ 2 ≤ B ^ 2 * u ^ 4
  rw [mul_comm (u ^ 4)]
  exact mul_le_mul_of_nonneg_right hsq (by positivity)

private def a (t : ℚ) : ℚ := (2 * t) / (t ^ 2 - 1)

private def b (t : ℚ) : ℚ := (t * (t ^ 2 + 1)) / (t ^ 2 - 1) ^ 2

private lemma den_ne {t : ℚ} (h₁ : t ≠ 1) (h₂ : t ≠ -1) : t ^ 2 - 1 ≠ 0 := by
  rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr h₁) (by intro h; exact h₂ (by linarith))

private lemma inv_den {t : ℚ} (ht : t ≠ 0) :
    (-1 / t) ^ 2 - 1 = -(t ^ 2 - 1) / t ^ 2 := by
  field_simp [ht]
  ring

private lemma a_inv {t : ℚ} (ht : t ≠ 0) (hd : t ^ 2 - 1 ≠ 0) :
    a (-1 / t) = a t := by
  unfold a
  rw [inv_den ht]
  apply (div_eq_div_iff (div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero _ ht)) hd).mpr
  field_simp [ht]

private lemma b_inv {t : ℚ} (ht : t ≠ 0) (hd : t ^ 2 - 1 ≠ 0) :
    b (-1 / t) = -b t := by
  unfold b
  rw [inv_den ht, ← neg_div]
  apply (div_eq_div_iff
    (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero _ ht)))
    (pow_ne_zero _ hd)).mpr
  field_simp [ht]
  ring

private lemma a_neg (t : ℚ) : a (-t) = -a t := by simp [a, mul_neg, neg_div]

private lemma b_neg (t : ℚ) : b (-t) = -b t := by simp [b, neg_mul, neg_div]

private lemma phi2_last (t : ℚ) : phi2Smooth t 2 = a t ^ 2 := by
  change 4 * t ^ 2 / (t ^ 2 - 1) ^ 2 = ((2 * t) / (t ^ 2 - 1)) ^ 2
  rw [div_pow]
  congr 1
  ring

private lemma proj2_inv (t : ℚ) (ht : t ≠ 0) (h₁ : t ≠ 1) (h₂ : t ≠ -1) :
    ProjEq (phi2Smooth t) (phi2Smooth (-1 / t)) := by
  have ha := a_inv ht (den_ne h₁ h₂)
  refine ⟨1, one_ne_zero, ?_⟩
  intro i
  rw [one_mul]
  fin_cases i
  · rfl
  · exact ha.symm
  · change phi2Smooth t 2 = phi2Smooth (-1 / t) 2
    rw [phi2_last, phi2_last, ha]

private lemma proj3_inj (t s : ℚ) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) (ht₂ : t ≠ -1)
    (_ : s ≠ 0) (hs₁ : s ≠ 1) (hs₂ : s ≠ -1)
    (h : ProjEq (phi3Smooth t) (phi3Smooth s)) : t = s := by
  have ht := den_ne ht₁ ht₂
  have hs := den_ne hs₁ hs₂
  obtain ⟨c, _, h⟩ := h
  have hc := h (0 : Fin 5)
  change (1 : ℚ) = c * 1 at hc
  have hc' : c = 1 := by linarith
  subst c
  have ha := h (1 : Fin 5)
  change a t = 1 * a s at ha
  unfold a at ha
  rw [one_mul, div_eq_div_iff ht hs] at ha
  have hp : (t - s) * (t * s + 1) = 0 := by linear_combination -ha / 2
  rcases mul_eq_zero.mp hp with he | he
  · exact sub_eq_zero.mp he
  have he' : s = -1 / t := by
    apply (eq_div_iff ht₀).mpr
    linear_combination he
  have hb := h (4 : Fin 5)
  change b t = 1 * b s at hb
  rw [one_mul, he', b_inv ht₀ ht] at hb
  have hb₀ : b t ≠ 0 :=
    div_ne_zero (mul_ne_zero ht₀ (by positivity)) (pow_ne_zero _ ht)
  exact (hb₀ (by linarith)).elim

private lemma eventual_den (t : ℚ) (ht : t ^ 2 - 1 ≠ 0) :
    ∀ᶠ u in 𝓝 (0 : ℚ), (t + u) ^ 2 - 1 ≠ 0 := by
  have h : ContinuousAt (fun u : ℚ => (t + u) ^ 2 - 1) 0 := by fun_prop
  exact h.eventually_ne (by simpa only [add_zero] using ht)

private lemma smooth_tangent (t : ℚ) (h₁ : t ≠ 1) (h₂ : t ≠ -1) :
    ∃ v : ℚ, v ≠ 0 ∧ HasBranchTangent (fun u => a (t + u) - a t) v := by
  have ht := den_ne h₁ h₂
  refine ⟨-2 * (t ^ 2 + 1) / (t ^ 2 - 1) ^ 2,
    div_ne_zero (mul_ne_zero (by norm_num) (by positivity)) (pow_ne_zero 2 ht), ?_⟩
  refine tangent_fraction
    (N := fun u => 2 * (t ^ 3 + 3 * t + (t ^ 2 + 1) * u))
    (D := fun u => ((t + u) ^ 2 - 1) * (t ^ 2 - 1) ^ 2)
    (by fun_prop) (by fun_prop) ?_ ?_
  · simpa only [add_zero] using mul_ne_zero ht (pow_ne_zero 2 ht)
  · filter_upwards [eventual_den t ht] with u hu _
    dsimp [a]
    field_simp [ht, hu]
    ring

private lemma nodeOneTangents :
    HasBranchTangent a (-2) ∧ HasBranchTangent b 1 ∧
    HasBranchTangent (fun u => a (1 / u)) 2 ∧
    HasBranchTangent (fun u => b (1 / u)) 1 := by
  have h : ∀ᶠ u in 𝓝 (0 : ℚ), u ^ 2 - 1 ≠ 0 := by
    simpa only [zero_add] using eventual_den 0 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tangent_fraction (N := fun u => 2 * u) (D := fun u => u ^ 2 - 1)
      (by fun_prop) (by fun_prop) (by norm_num) ?_
    filter_upwards [h] with u hd _
    dsimp [a]
    field_simp [hd]
    ring
  · refine tangent_fraction (N := fun u => u * (3 - u ^ 2))
      (D := fun u => (u ^ 2 - 1) ^ 2) (by fun_prop) (by fun_prop) (by norm_num) ?_
    filter_upwards [h] with u hd _
    dsimp [b]
    field_simp [hd]
    ring
  · refine tangent_fraction (N := fun u => -(2 * u)) (D := fun u => u ^ 2 - 1)
      (by fun_prop) (by fun_prop) (by norm_num) ?_
    filter_upwards [h] with u hd hu
    rw [show 1 / u = -(-1 / u) by ring, a_neg, a_inv hu hd]
    dsimp [a]
    field_simp [hd]
    ring
  · refine tangent_fraction (N := fun u => u * (3 - u ^ 2))
      (D := fun u => (u ^ 2 - 1) ^ 2) (by fun_prop) (by fun_prop) (by norm_num) ?_
    filter_upwards [h] with u hd hu
    rw [show 1 / u = -(-1 / u) by ring, b_neg, b_inv hu hd, neg_neg]
    dsimp [b]
    field_simp [hd]
    ring

private lemma chart_second {t : ℚ} (ht : t ≠ 0) (hd : t ^ 2 - 1 ≠ 0) :
    phi3Smooth t 2 / phi3Smooth t 3 = (t ^ 2 - 1) / (2 * t) := by
  change ((4 * t ^ 2) / (t ^ 2 - 1) ^ 2) / ((8 * t ^ 3) / (t ^ 2 - 1) ^ 3) = _
  field_simp [ht, hd]
  ring

private lemma chart_fourth {t : ℚ} (ht : t ≠ 0) (hd : t ^ 2 - 1 ≠ 0) :
    phi3Smooth t 4 / phi3Smooth t 3 = (t ^ 2 + 1) * (t ^ 2 - 1) / (8 * t ^ 2) := by
  change ((t * (t ^ 2 + 1)) / (t ^ 2 - 1) ^ 2) / ((8 * t ^ 3) / (t ^ 2 - 1) ^ 3) = _
  field_simp [ht, hd]

private lemma nodeTwoTangents (s : ℚ) (hs : s ^ 2 = 1) :
    HasBranchTangent (fun u => phi3Smooth (s + u) 2 / phi3Smooth (s + u) 3) 1 ∧
    HasBranchTangent (fun u => phi3Smooth (s + u) 4 / phi3Smooth (s + u) 3) (s / 2) := by
  have hs₀ : s ≠ 0 := by
    intro he
    norm_num [he] at hs
  have h₁ : ContinuousAt (fun u : ℚ => s + u) 0 := by fun_prop
  have h₂ : ContinuousAt (fun u : ℚ => 2 * s + u) 0 := by fun_prop
  have h : ∀ᶠ u in 𝓝 (0 : ℚ), s + u ≠ 0 ∧ 2 * s + u ≠ 0 :=
    (h₁.eventually_ne (by simpa only [add_zero] using hs₀)).and
      (h₂.eventually_ne (by simpa only [add_zero] using mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hs₀))
  have hd (u : ℚ) : (s + u) ^ 2 - 1 = u * (2 * s + u) := by linear_combination hs
  constructor
  · refine tangent_fraction (N := fun _ => -1) (D := fun u => 2 * (s + u))
      (by fun_prop) (by fun_prop) ?_ ?_
    · simpa only [add_zero] using mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hs₀
    · filter_upwards [h] with u hu hu₀
      rw [chart_second hu.1 (by rw [hd]; exact mul_ne_zero hu₀ hu.2), hd]
      field_simp [hu.1]
      ring
  · refine tangent_fraction (N := fun u => u ^ 2 - 2) (D := fun u => 8 * (s + u) ^ 2)
      (by fun_prop) (by fun_prop) ?_ ?_
    · simpa only [add_zero] using mul_ne_zero (by norm_num : (8 : ℚ) ≠ 0) (pow_ne_zero 2 hs₀)
    · filter_upwards [h] with u hu hu₀
      rw [chart_fourth hu.1 (by rw [hd]; exact mul_ne_zero hu₀ hu.2), hd]
      have hh : (s - 1) * (s + 1) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hh with he | he
      · have : s = 1 := by linarith
        subst s
        field_simp [hu.1]
        ring
      · have : s = -1 := by linarith
        subst s
        field_simp [hu.1]
        ring

lemma partThree : Part3 := by
  refine ⟨proj2_inv, ?_, proj3_inj, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨2, -1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, proj2_inv 2 (by norm_num) (by norm_num) (by norm_num)⟩
  · intro t h₀ h₁ h₂
    constructor
    · rintro ⟨c, _, h⟩
      have he := h (1 : Fin 5)
      change a t = c * 0 at he
      rw [mul_zero] at he
      exact div_ne_zero (mul_ne_zero (by norm_num) h₀) (den_ne h₁ h₂) he
    · rintro ⟨c, _, h⟩
      have he := h (0 : Fin 5)
      change (1 : ℚ) = c * 0 at he
      norm_num at he
  · rintro ⟨c, _, h⟩
    have he := h (0 : Fin 5)
    change (1 : ℚ) = c * 0 at he
    norm_num at he
  · intro t _ h₁ h₂
    exact smooth_tangent t h₁ h₂
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := nodeOneTangents
    exact ⟨-2, 1, 2, 1, h₁, h₂, h₃, h₄, by norm_num⟩
  · obtain ⟨h₁, h₂⟩ := nodeTwoTangents 1 (by norm_num)
    obtain ⟨h₃, h₄⟩ := nodeTwoTangents (-1) (by norm_num)
    exact ⟨1, 1 / 2, 1, -1 / 2, h₁, h₂, h₃, h₄, by norm_num⟩

end OMA.S_mo_127290.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_127290.main :=
  ⟨OMA.S_mo_127290.Helpers.partOne, OMA.S_mo_127290.Helpers.partTwo,
    OMA.S_mo_127290.Helpers.partThree⟩
