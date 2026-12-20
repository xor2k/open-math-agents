import OMAStatements.S_mo_303960
import Mathlib

open Complex Finset OMA.S_mo_303960

namespace OMA_Helpers

theorem pairs (d : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (x y : ι → ℝ), Fintype.card ι = 2^d ∧
      (∃ i, x i = 0) ∧
      (∀ i, x i ∈ Set.Icc (0:ℝ) 1 ∧ y i ∈ Set.Ioc (0:ℝ) 1) ∧
      ∀ k ≤ d, ∑ i, x i ^ k = ∑ i, y i ^ k := by
  induction d with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, by simp, ⟨(), rfl⟩,
      by simp, ?_⟩
    intro k hk
    simp [show k = 0 by omega]
  | succ d ih =>
    obtain ⟨ι, fi, x, y, hc, ⟨j, hj⟩, hb, hm⟩ := ih
    refine ⟨ι ⊕ ι, inferInstance,
      Sum.elim (fun i => x i / 2) (fun i => (y i + 1) / 2),
      Sum.elim (fun i => y i / 2) (fun i => (x i + 1) / 2),
      by simp [hc, pow_succ, mul_two], ⟨.inl j, by simp [hj]⟩, ?_, ?_⟩
    · rintro (i|i) <;> obtain ⟨⟨a,b⟩,c,e⟩ := hb i <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Set.mem_Icc, Set.mem_Ioc] <;>
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    intro k hk
    have expand (f : ι → ℝ) :
        ∑ i, (f i + 1)^k =
          (∑ l ∈ range k, (∑ i, f i ^ l) * k.choose l) + ∑ i, f i ^ k := by
      simp only [add_pow, one_pow, mul_one]
      rw [sum_comm, sum_range_succ]
      simp [sum_mul]
    have low : (∑ l ∈ range k, (∑ i, x i ^ l) * (k.choose l : ℝ)) =
        ∑ l ∈ range k, (∑ i, y i ^ l) * (k.choose l : ℝ) := by
      refine sum_congr rfl fun l hl => ?_
      rw [hm l (by have := mem_range.mp hl; omega)]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, div_pow,
      ← sum_div, expand, low]
    ring

theorem localSep : LocalSeparation := by
  intro d
  obtain ⟨ι, fi, x, y, hc, ⟨j, hj⟩, hb, hm⟩ := pairs d
  refine ⟨ι, fi, x, y, hc, fun i =>
    ⟨(hb i).1, (hb i).2.1.le, (hb i).2.2⟩, ?_, ?_⟩
  · intro k hk
    unfold moment
    rw [hm k hk]
  intro M δ hM hδ
  have hn : 0 < (Fintype.card ι : ℝ) := by rw [hc]; positivity
  have hy (i : ι) : 0 < y i := (hb i).2.1
  let B := ∑ i, (y i)⁻¹
  have hB : 0 ≤ B := sum_nonneg fun i _ => (inv_pos.mpr (hy i)).le
  have hp : 0 < (Fintype.card ι : ℝ) * M + B := by positivity
  obtain ⟨η, he, hd⟩ := exists_between (lt_min hδ (inv_pos.mpr hp))
  obtain ⟨hd, hs⟩ := lt_min_iff.mp hd
  refine ⟨η, he, hd, lt_of_lt_of_le ?_ (Complex.im_le_norm _)⟩
  have hx : η⁻¹ ≤ ∑ i, ((x i - (η : ℂ) * I)⁻¹ : ℂ).im := by
    refine le_trans ?_ (single_le_sum (f := fun i => ((x i - (η : ℂ) * I)⁻¹ : ℂ).im)
      (fun i _ => ?_) (mem_univ j))
    · simp [hj, Complex.inv_im, Complex.normSq_apply]
    · rw [Complex.inv_im]
      apply div_nonneg _ (Complex.normSq_nonneg _)
      simpa using he.le
  have hu : (∑ i, ((y i - (η : ℂ) * I)⁻¹ : ℂ).im) ≤ B := by
    refine sum_le_sum fun i _ => (Complex.im_le_norm _).trans ?_
    rw [norm_inv]
    apply inv_anti₀ (hy i)
    simpa using Complex.re_le_norm ((y i : ℂ) - η * I)
  simp only [OMA.S_mo_303960.resolvent, sub_im, Complex.smul_im, smul_eq_mul, Complex.im_sum]
  rw [← mul_sub, lt_inv_mul_iff₀ hn]
  have ht := (inv_lt_inv₀ (inv_pos.mpr hp) he).mpr hs
  rw [inv_inv] at ht
  linarith

theorem tailSep : TailSeparation := by
  intro h ε M hh he hM
  obtain ⟨n, hn⟩ := exists_nat_gt ((h⁻¹ + h⁻¹) / ε)
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hn'
  let j : Fin n := ⟨0, hn0⟩
  let A := M * n + 1
  let x : Fin n → ℝ := fun i => if i = j then A else 0
  refine ⟨n, x, fun _ => 0, j, fun i hi => if_neg hi, ?_, ?_⟩
  · simp [moment, x, ite_pow, lt_div_iff₀ hn']
    unfold A
    nlinarith [mul_pos hM hn']
  intro z hz
  have bound (a : ℝ) : ‖((a : ℂ) - z)⁻¹‖ ≤ h⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀ hh
    rw [norm_sub_rev]
    exact hz.trans (by simpa using Complex.im_le_norm (z - (a : ℂ)))
  unfold OMA.S_mo_303960.resolvent
  rw [← smul_sub, ← sum_sub_distrib, sum_eq_single j]
  · rw [norm_smul, Fintype.card_fin, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn'),
      inv_mul_lt_iff₀ hn']
    exact lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add (bound (x j)) (bound 0)))
      ((div_lt_iff₀ he).mp hn)
  · intro i _ hi
    simp [x, hi]
  · simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_303960.main := by
  exact ⟨OMA_Helpers.localSep, OMA_Helpers.tailSep⟩
