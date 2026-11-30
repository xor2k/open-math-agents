import OMAStatements.S_mo_489640
import Mathlib

namespace P489640
open OMA.S_mo_489640 Filter Topology
open scoped ContDiff

noncomputable def a (n : ℕ) : ℝ := -(1 + (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 2))

noncomputable def psi (n : ℕ) (x : ℝ) : ℝ := ((n : ℝ) * x) ^ 2 / (1 + ((n : ℝ) * x) ^ 2)

noncomputable def F (n : ℕ) (p : Plane) : Plane := (a n * p.1, psi n p.1)

lemma psi_zero (n : ℕ) : psi n 0 = 0 := by simp [psi]

lemma psi_smooth (n : ℕ) : ContDiff ℝ ∞ (psi n) := by
  unfold psi
  apply ContDiff.div
  · exact (contDiff_const.mul contDiff_id).pow 2
  · exact contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)
  · intro x; positivity

lemma F_smooth (n : ℕ) : ContDiff ℝ ∞ (F n) := by
  unfold F
  exact (contDiff_const.mul contDiff_fst).prodMk ((psi_smooth n).comp contDiff_fst)

lemma a_neg (n : ℕ) : a n < 0 := by
  unfold a
  have h1 : |(-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0:ℝ) ≤ n := n.cast_nonneg
    linarith
  have := neg_abs_le ((-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 2))
  linarith

lemma a_even (n : ℕ) : a (2 * n) = -(1 - 1 / ((2 * n : ℕ) + 2 : ℝ)) := by
  unfold a
  rw [pow_succ, pow_mul]
  norm_num
  ring

lemma a_odd (n : ℕ) : a (2 * n + 1) = -(1 + 1 / ((2 * n + 1 : ℕ) + 2 : ℝ)) := by
  unfold a
  rw [pow_succ, pow_succ, pow_mul]
  norm_num

lemma iter_fst (n : ℕ) (p : Plane) (k : ℕ) : ((F n)^[k] p).1 = a n ^ k * p.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [F, ih]
    ring

lemma iter_snd (n : ℕ) (p : Plane) (k : ℕ) : ((F n)^[k + 1] p).2 = psi n (a n ^ k * p.1) := by
  rw [Function.iterate_succ_apply']
  simp only [F, iter_fst]

end P489640

open OMA.S_mo_489640 P489640 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_489640.main := by
  refine ⟨F, F_smooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have ha : Tendsto a atTop (𝓝 (-1)) := by
      have ht : Tendsto (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        apply squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1))
        · intro n
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by positivity)]
          apply one_div_le_one_div_of_le (by positivity)
          linarith
        · exact tendsto_one_div_add_atTop_nhds_zero_nat
      have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).add ht).neg
      simp only [add_zero] at h3
      exact h3
    apply Tendsto.prodMk_nhds
    · simpa [F] using ha.mul_const p.1
    · show Tendsto (fun n => psi n p.1) atTop (𝓝 (if p.1 = 0 then 0 else 1))
      split_ifs with hx
      · simp [hx, psi_zero]
      · have hx2 : 0 < p.1 ^ 2 := by positivity
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) * p.1) ^ 2) atTop atTop := by
          have := (tendsto_pow_atTop (two_ne_zero)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
          have h := this.atTop_mul_const hx2
          refine h.congr (fun n => ?_)
          simp only [Function.comp_apply]
          ring
        have h2 : Tendsto (fun n : ℕ => 1 - 1 / (1 + ((n : ℝ) * p.1) ^ 2)) atTop (𝓝 (1 - 0)) := by
          apply tendsto_const_nhds.sub
          have := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 h1)
          refine this.congr (fun n => ?_)
          simp
        rw [sub_zero] at h2
        refine h2.congr (fun n => ?_)
        unfold psi
        have : (0:ℝ) < 1 + ((n : ℝ) * p.1) ^ 2 := by positivity
        field_simp
        ring
  · intro hc
    have hseq : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).prodMk_nhds
        (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
      rw [← Prod.zero_eq_mk] at this
      exact this
    have h := ((continuous_snd (X := ℝ) (Y := ℝ)).tendsto (limitMap 0)).comp (hc.tendsto.comp hseq)
    have e : ∀ k : ℕ, (Prod.snd ∘ limitMap ∘ fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))) k = 1 := by
      intro k
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      simp [limitMap, this]
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (limitMap 0).2) := h.congr e
    have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
    have h0 : (limitMap 0).2 = 0 := by simp [limitMap]
    rw [h0] at h2
    norm_num at h2
  · rintro ⟨x, y⟩
    simp only [limitMap, Prod.mk.injEq, Prod.mk_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x = 0 := by linarith
      subst hx
      simp at h2
      exact ⟨rfl, h2.symm⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · intro n ⟨x, y⟩
    simp only [F, Prod.mk.injEq, Prod.mk_eq_zero]
    have han := a_neg n
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x = 0 := by
        by_contra hx
        have : a n = 1 := by
          have := mul_right_cancel₀ hx (h1.trans (one_mul x).symm)
          exact this
        linarith
      subst hx
      rw [psi_zero] at h2
      exact ⟨rfl, h2.symm⟩
    · rintro ⟨rfl, rfl⟩
      simp [psi_zero]
  · intro n
    ext p
    simp only [stable, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hα := a_even n
    have hlt : |a (2 * n)| < 1 := by
      rw [hα, abs_lt]
      have : (0 : ℝ) < 1 / (((2 * n : ℕ) : ℝ) + 2) := by positivity
      have : 1 / (((2 * n : ℕ) : ℝ) + 2) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have := (Nat.cast_nonneg (2 * n) : (0:ℝ) ≤ _)
        linarith
      constructor <;> linarith
    have h1 : Tendsto (fun k => a (2 * n) ^ k * p.1) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const p.1
    rw [Prod.tendsto_iff]
    refine ⟨?_, ?_⟩
    · simp only [iter_fst]
      exact h1
    · rw [← tendsto_add_atTop_iff_nat 1]
      simp only [iter_snd]
      have hc : Continuous (psi (2 * n)) := (psi_smooth _).continuous
      have := (hc.tendsto 0).comp h1
      rw [psi_zero] at this
      exact this
  · intro n
    ext p
    simp only [stable, Set.mem_ofPred_eq]
    have hα := a_odd n
    have hgt : 1 < |a (2 * n + 1)| := by
      rw [hα, abs_neg, abs_of_pos (by positivity)]
      have : (0 : ℝ) < 1 / (((2 * n + 1 : ℕ) : ℝ) + 2) := by positivity
      linarith
    constructor
    · intro h
      by_contra hx
      have h1 := (continuous_fst.tendsto _).comp h
      simp only [Function.comp_def, iter_fst] at h1
      have hx' : 0 < |p.1| := abs_pos.2 hx
      have := (Metric.tendsto_nhds.1 h1) |p.1| hx'
      obtain ⟨k, hk⟩ := this.exists
      rw [Real.dist_eq, Prod.fst_zero, sub_zero, abs_mul, abs_pow] at hk
      have : 1 ≤ |a (2 * n + 1)| ^ k := one_le_pow₀ hgt.le
      nlinarith
    · intro hx
      rw [Prod.tendsto_iff]
      refine ⟨?_, ?_⟩
      · simp only [iter_fst, hx, mul_zero]
        exact tendsto_const_nhds
      · rw [← tendsto_add_atTop_iff_nat 1]
        simp only [iter_snd, hx, mul_zero, psi_zero]
        exact tendsto_const_nhds
