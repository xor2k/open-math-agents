import OMAStatements.S_mo_451903
import Mathlib

/-!
Disproof for mo-451903. The function is the step function `F t = (-1)^m / m` with
`m = ⌈1/t⌉₊` (so `F = (-1)^m / m` on `[1/m, 1/(m-1))` and `F 0 = 0`). It is càdlàg on `[0,1]`,
it is discontinuous at every point `1/(k+2)` with a jump of absolute value at least `1/(k+2)`,
and it is continuous at `0`. In a nice partition of the discontinuity set the least part
contains all points `1/(k+2)` below one of its elements, so it is not absolutely summable.
-/

namespace OMA.P451903

open Set Filter Topology OMA.S_mo_451903

noncomputable def g (m : ℕ) : ℝ := (-1) ^ m / m

noncomputable def F (t : ℝ) : ℝ := g ⌈1 / t⌉₊

noncomputable def f : Icc (0:ℝ) 1 → ℝ := fun t => F t

lemma g_abs (m : ℕ) : |g m| = 1 / m := by
  simp [g, abs_div]

lemma F_abs_le {t : ℝ} (ht : 0 ≤ t) : |F t| ≤ t := by
  rcases ht.eq_or_lt with rfl | h
  · simp [F, g]
  · unfold F
    rw [g_abs]
    have h1 : 1 / t ≤ (⌈1 / t⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 0 < 1 / t := by positivity
    rw [div_le_iff₀ (by linarith)]
    calc (1:ℝ) = t * (1 / t) := by field_simp
      _ ≤ t * (⌈1 / t⌉₊ : ℝ) := by gcongr

lemma F_right {t : ℝ} (ht : 0 < t) : ∀ᶠ s in 𝓝[≥] t, F s = F t := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈1 / t⌉₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact Nat.ceil_pos.2 (by positivity)
  have hlt : ((m:ℝ) - 1) < 1 / t := by
    have := Nat.ceil_lt_add_one (a := 1 / t) (by positivity)
    rw [← hm] at this
    linarith
  have hle : 1 / t ≤ (m:ℝ) := by
    rw [hm]
    exact Nat.le_ceil _
  have hopen : ∀ᶠ s in 𝓝 t, ((m:ℝ) - 1) * s < 1 := by
    have hc : ContinuousAt (fun s : ℝ => ((m:ℝ) - 1) * s) t := by fun_prop
    refine hc.eventually_lt continuousAt_const ?_
    rw [lt_div_iff₀ ht] at hlt
    exact hlt
  filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs hts
  have hts' : t ≤ s := hts
  have hs0 : 0 < s := lt_of_lt_of_le ht hts'
  have key : ⌈1 / s⌉₊ = m := by
    rw [Nat.ceil_eq_iff (by omega)]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hs0, Nat.cast_sub hm1]
      simpa using hs
    · calc 1 / s ≤ 1 / t := one_div_le_one_div_of_le ht hts'
        _ ≤ m := hle
  simp only [F]
  rw [key, hm]

lemma F_left {t : ℝ} (ht : 0 < t) : ∀ᶠ s in 𝓝[<] t, F s = g (⌊1 / t⌋₊ + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊1 / t⌋₊ := ⟨_, rfl⟩
  have hk1 : (k:ℝ) ≤ 1 / t := by
    rw [hk]
    exact Nat.floor_le (by positivity)
  have hk2 : 1 / t < (k:ℝ) + 1 := by
    rw [hk]
    exact Nat.lt_floor_add_one _
  have hopen : ∀ᶠ s in 𝓝 t, 1 < ((k:ℝ) + 1) * s := by
    have hc : ContinuousAt (fun s : ℝ => ((k:ℝ) + 1) * s) t := by fun_prop
    refine ContinuousAt.eventually_lt continuousAt_const hc ?_
    rw [div_lt_iff₀ ht] at hk2
    exact hk2
  have hpos : ∀ᶠ s in 𝓝 t, 0 < s := lt_mem_nhds ht
  filter_upwards [nhdsWithin_le_nhds hopen, nhdsWithin_le_nhds hpos, self_mem_nhdsWithin]
    with s hs hs0 hst
  have hst' : s < t := hst
  have key : ⌈1 / s⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    refine ⟨?_, ?_⟩
    · simp only [Nat.add_sub_cancel]
      calc (k:ℝ) ≤ 1 / t := hk1
        _ < 1 / s := one_div_lt_one_div_of_lt hs0 hst'
    · rw [div_le_iff₀ hs0]
      push_cast
      linarith
  simp only [F]
  rw [key, hk]

lemma val_tendsto_lt (t : Icc (0:ℝ) 1) :
    Tendsto (Subtype.val : Icc (0:ℝ) 1 → ℝ) (𝓝[<] t) (𝓝[<] (t:ℝ)) :=
  continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin (fun _ hs => hs)

lemma val_tendsto_ge (t : Icc (0:ℝ) 1) :
    Tendsto (Subtype.val : Icc (0:ℝ) 1 → ℝ) (𝓝[≥] t) (𝓝[≥] (t:ℝ)) :=
  continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin (fun _ hs => hs)

lemma f_left (t : Icc (0:ℝ) 1) (ht : 0 < (t:ℝ)) :
    Tendsto f (𝓝[<] t) (𝓝 (g (⌊1 / (t:ℝ)⌋₊ + 1))) := by
  have h : ∀ᶠ s in 𝓝[<] t, f s = g (⌊1 / (t:ℝ)⌋₊ + 1) :=
    (val_tendsto_lt t).eventually (F_left ht)
  exact tendsto_const_nhds.congr' (h.mono fun s hs => hs.symm)

lemma f_cont_zero (t : Icc (0:ℝ) 1) (ht : (t:ℝ) = 0) : ContinuousAt f t := by
  have hft : f t = 0 := by
    have := F_abs_le (t := (t:ℝ)) t.2.1
    rw [ht] at this
    have h2 : |F (t:ℝ)| = 0 := le_antisymm (by rw [ht]; exact this) (abs_nonneg _)
    exact abs_eq_zero.1 h2
  unfold ContinuousAt
  rw [hft]
  have hv : Tendsto (fun s : Icc (0:ℝ) 1 => (s:ℝ)) (𝓝 t) (𝓝 0) := by
    have := (continuous_subtype_val (p := fun x : ℝ => x ∈ Icc (0:ℝ) 1)).tendsto t
    rw [ht] at this
    exact this
  refine squeeze_zero_norm (fun s => ?_) hv
  rw [Real.norm_eq_abs]
  exact F_abs_le s.2.1

lemma f_cadlag : IsCadlag f := by
  intro t
  rcases t.2.1.eq_or_lt with h0 | hpos
  · refine ⟨(f_cont_zero t h0.symm).continuousWithinAt, 0, ?_⟩
    have : Iio t = ∅ := by
      ext s
      simp only [mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      show (t:ℝ) ≤ (s:ℝ)
      rw [← h0]
      exact s.2.1
    rw [this, nhdsWithin_empty]
    exact tendsto_bot
  · refine ⟨?_, _, f_left t hpos⟩
    have h : ∀ᶠ s in 𝓝[≥] t, f s = f t := (val_tendsto_ge t).eventually (F_right hpos)
    exact tendsto_const_nhds.congr' (h.mono fun s hs => hs.symm)

lemma neBot_left (t : Icc (0:ℝ) 1) (ht : 0 < (t:ℝ)) : NeBot (𝓝[<] t) := by
  have hmem : ∀ k : ℕ, (t:ℝ) - (t:ℝ) * (1 / ((k:ℝ) + 1)) ∈ Icc (0:ℝ) 1 := by
    intro k
    have h1 : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
    have h2 : 1 / ((k:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h3 := t.2.2
    constructor
    · nlinarith
    · nlinarith
  let u : ℕ → Icc (0:ℝ) 1 := fun k => ⟨_, hmem k⟩
  have hu : Tendsto u atTop (𝓝[<] t) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · rw [tendsto_subtype_rng]
      have h := (tendsto_const_nhds (x := (t:ℝ))).sub
        ((tendsto_const_nhds (x := (t:ℝ))).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      rw [mul_zero, sub_zero] at h
      exact h
    · refine Eventually.of_forall fun k => ?_
      show ((u k : Icc (0:ℝ) 1) : ℝ) < (t:ℝ)
      have h1 : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
      show (t:ℝ) - (t:ℝ) * (1 / ((k:ℝ) + 1)) < (t:ℝ)
      nlinarith
  exact hu.neBot

/-- The point `1/(k+2)` of `[0,1]`. -/
noncomputable def pt (k : ℕ) : Icc (0:ℝ) 1 :=
  ⟨1 / ((k:ℝ) + 2), by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      linarith⟩

lemma pt_val (k : ℕ) : ((pt k : Icc (0:ℝ) 1) : ℝ) = 1 / ((k:ℝ) + 2) := rfl

lemma pt_pos (k : ℕ) : 0 < ((pt k : Icc (0:ℝ) 1) : ℝ) := by
  rw [pt_val]
  positivity

lemma inv_pt (k : ℕ) : 1 / ((pt k : Icc (0:ℝ) 1) : ℝ) = ((k + 2 : ℕ) : ℝ) := by
  rw [pt_val]
  push_cast
  field_simp

lemma f_pt (k : ℕ) : f (pt k) = g (k + 2) := by
  show g ⌈1 / ((pt k : Icc (0:ℝ) 1) : ℝ)⌉₊ = g (k + 2)
  rw [inv_pt, Nat.ceil_natCast]

lemma f_pt_left (k : ℕ) : Tendsto f (𝓝[<] (pt k)) (𝓝 (g (k + 3))) := by
  have h := f_left (pt k) (pt_pos k)
  rw [inv_pt, Nat.floor_natCast] at h
  exact h

lemma g_diff (k : ℕ) : g (k + 2) - g (k + 3) =
    (-1) ^ (k + 2) * (1 / ((k:ℝ) + 2) + 1 / ((k:ℝ) + 3)) := by
  unfold g
  have h2 : ((k:ℝ) + 2) ≠ 0 := by positivity
  have h3 : ((k:ℝ) + 3) ≠ 0 := by positivity
  push_cast
  rw [pow_succ (-1 : ℝ) (k + 2)]
  field_simp
  ring

lemma g_diff_abs (k : ℕ) : 1 / ((k:ℝ) + 2) ≤ |g (k + 2) - g (k + 3)| := by
  rw [g_diff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h3 : (0:ℝ) < 1 / ((k:ℝ) + 3) := by positivity
  have h2 : (0:ℝ) < 1 / ((k:ℝ) + 2) := by positivity
  rw [abs_of_pos (by linarith)]
  linarith

lemma pt_disc (k : ℕ) : ¬ ContinuousAt f (pt k) := by
  intro hc
  haveI := neBot_left (pt k) (pt_pos k)
  have h1 : Tendsto f (𝓝[<] (pt k)) (𝓝 (f (pt k))) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_nhds_unique h1 (f_pt_left k)
  rw [f_pt] at h2
  have h3 := g_diff_abs k
  rw [h2, sub_self, abs_zero] at h3
  have : (0:ℝ) < 1 / ((k:ℝ) + 2) := by positivity
  linarith

/-- The point `1/(k+2)` as a discontinuity point. -/
noncomputable def q (k : ℕ) : {t // ¬ ContinuousAt f t} := ⟨pt k, pt_disc k⟩

lemma jump_q (k : ℕ) : 1 / ((k:ℝ) + 2) ≤ ‖jumps f (q k)‖ := by
  haveI := neBot_left (pt k) (pt_pos k)
  have h : limUnder (𝓝[<] (pt k)) f = g (k + 3) := (f_pt_left k).limUnder_eq
  show 1 / ((k:ℝ) + 2) ≤ ‖f (pt k) - limUnder (𝓝[<] (pt k)) f‖
  rw [h, f_pt, Real.norm_eq_abs]
  exact g_diff_abs k

end OMA.P451903

open OMA.P451903 OMA.S_mo_451903 Set Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451903.main) := by
  intro hmain
  obtain ⟨P, ⟨⟨hpart, -, hwo⟩, hsum⟩, -⟩ := hmain f f_cadlag
  obtain ⟨b, hbP, -⟩ : ∃ b, b ∈ P ∧ q 0 ∈ b := by
    obtain ⟨b, hb, -⟩ := hpart.2 (q 0)
    exact ⟨b, hb.1, hb.2⟩
  obtain ⟨I0, hI0, hleast⟩ := hwo P Subset.rfl ⟨b, hbP⟩
  have hne : I0.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hpart.1 hI0
  obtain ⟨a, ha⟩ := hne
  have ha0 : 0 < ((a : Icc (0:ℝ) 1) : ℝ) := by
    rcases a.1.2.1.eq_or_lt with h | h
    · exact absurd (f_cont_zero a.1 h.symm) a.2
    · exact h
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha0
  have hmem : ∀ n : ℕ, q (n + N) ∈ I0 := by
    intro n
    obtain ⟨I', hI', -⟩ := hpart.2 (q (n + N))
    by_contra hnot
    have hneq : I' ≠ I0 := by
      rintro rfl
      exact hnot hI'.2
    have hlt : a < q (n + N) := hleast I' hI'.1 hneq a ha (q (n + N)) hI'.2
    have hlt1 : (a : Icc (0:ℝ) 1) < pt (n + N) := Subtype.coe_lt_coe.2 hlt
    have hlt' : ((a : Icc (0:ℝ) 1) : ℝ) < ((pt (n + N) : Icc (0:ℝ) 1) : ℝ) :=
      Subtype.coe_lt_coe.2 hlt1
    rw [pt_val] at hlt'
    have h1 : 1 / (((n + N : ℕ) : ℝ) + 2) ≤ 1 / ((N:ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    linarith
  let φ : ℕ → I0 := fun n => ⟨q (n + N), hmem n⟩
  have hφ : Function.Injective φ := by
    intro n m hnm
    have h1 : q (n + N) = q (m + N) := congrArg Subtype.val hnm
    have h2 : ((pt (n + N) : Icc (0:ℝ) 1) : ℝ) = ((pt (m + N) : Icc (0:ℝ) 1) : ℝ) :=
      congrArg (fun z : {t // ¬ ContinuousAt f t} => ((z : Icc (0:ℝ) 1) : ℝ)) h1
    rw [pt_val, pt_val] at h2
    have h3 : (((n + N : ℕ) : ℝ) + 2) = (((m + N : ℕ) : ℝ) + 2) := by
      have := congrArg (fun z : ℝ => 1 / z) h2
      simpa using this
    have h4 : ((n + N : ℕ) : ℝ) = ((m + N : ℕ) : ℝ) := by linarith
    have h5 : n + N = m + N := by exact_mod_cast h4
    omega
  have hs0 := (hsum I0 hI0).comp_injective hφ
  have hs1 : Summable (fun n : ℕ => ‖jumps f (q (n + N))‖) := by
    refine hs0.congr (fun n => ?_)
    rfl
  have hs2 : Summable (fun n : ℕ => 1 / (((n + (N + 2) : ℕ)) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs1
    have := jump_q (n + N)
    have he : (((n + (N + 2) : ℕ)) : ℝ) = ((n + N : ℕ) : ℝ) + 2 := by
      push_cast
      ring
    rw [he]
    exact this
  have hs3 : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) (N + 2)).1 hs2
  exact Real.not_summable_one_div_natCast hs3
