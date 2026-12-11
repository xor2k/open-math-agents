import OMAStatements.S_mo_297421
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Finset Filter OMA.S_mo_297421
open scoped Topology

namespace OMA.H297421

private noncomputable def centers (m : ℕ) : Finset ℤ := Finset.Icc (-(m : ℤ)) m

private noncomputable def weight (n : ℤ) : ℝ := 1 / ((n : ℝ) ^ 2 + 1)

private lemma weight_nonneg (n : ℤ) : 0 ≤ weight n := by
  unfold weight
  positivity

private lemma shell {A : Type*} [AddCommMonoid A] (g : ℤ → A) (m : ℕ) :
    ∑ n ∈ centers (m + 1), g n =
      g (-((m : ℤ) + 1)) + (g ((m : ℤ) + 1) + ∑ n ∈ centers m, g n) := by
  have he : centers (m + 1) =
      insert (-((m : ℤ) + 1)) (insert ((m : ℤ) + 1) (centers m)) := by
    ext n
    simp only [centers, mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
    omega
  rw [he, sum_insert, sum_insert]
  · simp [centers]
  · simp [centers]
    omega

private lemma weight_neg (n : ℤ) : weight (-n) = weight n := by
  simp [weight]

private lemma endpoint {m : ℕ} (hm : 1 ≤ m) :
    weight ((m : ℤ) + 1) ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hq : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [weight, Int.cast_add, Int.cast_natCast, Int.cast_one,
    div_sub_div _ _ hp.ne' hq.ne', show (1 : ℝ) * (↑m + 1) - ↑m * 1 = 1 by ring]
  apply div_le_div_of_nonneg_left zero_le_one (mul_pos hp hq)
  nlinarith

private lemma weight_sum (m : ℕ) : ∑ n ∈ centers m, weight n ≤ 4 := by
  have h (m : ℕ) (hm : 1 ≤ m) :
      ∑ n ∈ centers m, weight n ≤ 4 - 2 / (m : ℝ) := by
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : 1 ≤ k
      · rw [shell, weight_neg, Nat.cast_succ]
        have he := endpoint hk
        simp only [div_eq_mul_inv, one_mul] at he ih ⊢
        linarith [ih hk]
      · have : k = 0 := by omega
        subst k
        rw [shell, weight_neg]
        norm_num [centers, weight, show Finset.Icc (0 : ℤ) 0 = {0} by simp]
  cases m with
  | zero => norm_num [centers, weight, show Finset.Icc (0 : ℤ) 0 = {0} by simp]
  | succ k =>
    exact (h _ (by omega)).trans (sub_le_self _ (by positivity))

private lemma tail_weight (k m : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ centers m, (if (k : ℤ) < |n| then weight n else 0) ≤ 2 / (k : ℝ) := by
  let g : ℤ → ℝ := fun n => if (k : ℤ) < |n| then weight n else 0
  change ∑ n ∈ centers m, g n ≤ _
  have small (i : ℕ) (hi : i ≤ k) : ∑ n ∈ centers i, g n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨hl, hr⟩ := mem_Icc.mp hn
    have hh : |n| ≤ (k : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    simp [g, not_lt.mpr hh]
  by_cases hm : m ≤ k
  · rw [small m hm]
    positivity
  have hm' : k ≤ m := by omega
  have h (i : ℕ) (hi : k ≤ i) :
      ∑ n ∈ centers i, g n ≤ 2 / (k : ℝ) - 2 / (i : ℝ) := by
    induction i with
    | zero => omega
    | succ j ih =>
      by_cases hj : k ≤ j
      · have hj1 : 1 ≤ j := hk.trans hj
        have hpos : (0 : ℤ) ≤ (j : ℤ) + 1 := by omega
        have hlt : (k : ℤ) < (j : ℤ) + 1 := by omega
        rw [shell, Nat.cast_succ]
        simp only [g, abs_neg, abs_of_nonneg hpos, hlt, if_true, weight_neg]
        have he := endpoint hj1
        have hs := ih hj
        dsimp only [g] at hs
        simp only [div_eq_mul_inv, one_mul] at he hs ⊢
        linarith
      · have heq : j + 1 = k := by omega
        change ∑ n ∈ centers (j + 1), g n ≤ 2 / (k : ℝ) - 2 / ((j + 1 : ℕ) : ℝ)
        rw [heq, small k le_rfl, sub_self]
  exact (h m hm').trans (sub_le_self _ (by positivity))

private lemma local_subset {m : ℕ} {n : ℤ} (hn : n ∈ centers m) :
    Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ⊆
      Set.Icc (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) := by
  obtain ⟨hl, hr⟩ := mem_Icc.mp hn
  have hl' : -(m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl
  have hr' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
  exact Set.Icc_subset_Icc (sub_le_sub_right hl' _) (add_le_add_left hr' _)

private lemma sup_bounds (G : ℝ → ℂ) (a b t B : ℝ) (ht : t ∈ Set.Icc a b)
    (hB : ∀ s ∈ Set.Icc a b, ‖G s‖ ≤ B) :
    0 ≤ intervalSup G a b ∧ intervalSup G a b ≤ B := by
  have hmem : ‖G t‖ ∈ (fun s => ‖G s‖) '' Set.Icc a b := ⟨t, ht, rfl⟩
  have hb : ∀ y ∈ (fun s => ‖G s‖) '' Set.Icc a b, y ≤ B := by
    rintro y ⟨s, hs, rfl⟩
    exact hB s hs
  exact ⟨(norm_nonneg _).trans (le_csSup ⟨B, hb⟩ hmem), csSup_le ⟨_, hmem⟩ hb⟩

private lemma center_mem (r : ℝ) : r ∈ Set.Icc (r - 1 / 2) (r + 1 / 2) :=
  ⟨by linarith, by linarith⟩

private lemma upper (G : ℝ → ℂ) (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ t ∈ Set.Icc (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2), ‖G t‖ ≤ B) :
    halaszL G m ≤ 2 * B := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change (∑ n ∈ centers m, weight n * (intervalSup G (↑n - 1 / 2) (↑n + 1 / 2)) ^ 2) ≤ _
  calc
    _ ≤ ∑ n ∈ centers m, weight n * B ^ 2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hp, hq⟩ := sup_bounds G _ _ n B (center_mem n) (fun t ht => hG t (local_subset hn ht))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hq 2) (weight_nonneg n)
    _ = (∑ n ∈ centers m, weight n) * B ^ 2 := by rw [sum_mul]
    _ ≤ 4 * B ^ 2 := mul_le_mul_of_nonneg_right (weight_sum m) (sq_nonneg _)
    _ = (2 * B) ^ 2 := by ring

private lemma upper_sup (G : ℝ → ℂ) (m : ℕ)
    (hb : BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2))) :
    halaszL G m ≤ 2 * intervalSup G (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) := by
  have h : ∀ t ∈ Set.Icc (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2),
      ‖G t‖ ≤ intervalSup G (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) :=
    fun t ht => le_csSup hb ⟨t, ht, rfl⟩
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  exact upper G m _ ((norm_nonneg _).trans (h 0 ⟨by linarith, by linarith⟩)) h

private lemma lower (G : ℝ → ℂ) (m : ℕ)
    (hb : BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)))
    (t : ℝ) (ht : t ∈ Set.Icc (-(m : ℝ)) (m : ℝ)) :
    ‖G t‖ / (Real.sqrt 2 * (1 + |t|)) ≤ halaszL G m := by
  let n : ℤ := round t
  have hr := abs_le.mp (abs_sub_round t)
  change -(1 / 2 : ℝ) ≤ t - (n : ℝ) ∧ t - (n : ℝ) ≤ 1 / 2 at hr
  have hn : n ∈ centers m := by
    have h₁ : (-(m : ℝ) - 1) < (n : ℝ) := by linarith [ht.1, hr.2]
    have h₂ : (n : ℝ) < (m : ℝ) + 1 := by linarith [ht.2, hr.1]
    have h₁' : (-(m : ℤ) - 1) < n := by exact_mod_cast h₁
    have h₂' : n < (m : ℤ) + 1 := by exact_mod_cast h₂
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have ht' : t ∈ Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hsup : ‖G t‖ ≤ intervalSup G ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) :=
    le_csSup (hb.mono (Set.image_mono (local_subset hn))) ⟨t, ht', rfl⟩
  have hna : |(n : ℝ)| ≤ 1 + |t| := by
    apply abs_le.mpr
    constructor <;> linarith [hr.1, hr.2, le_abs_self t, neg_abs_le t]
  have hden : (n : ℝ) ^ 2 + 1 ≤ 2 * (1 + |t|) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (n : ℝ)) hna 2
    rw [sq_abs] at h
    nlinarith [abs_nonneg t, sq_nonneg |t|]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  change ‖G t‖ ^ 2 / (2 * (1 + |t|) ^ 2) ≤
    ∑ i ∈ centers m, weight i * (intervalSup G (↑i - 1 / 2) (↑i + 1 / 2)) ^ 2
  calc
    _ ≤ ‖G t‖ ^ 2 / ((n : ℝ) ^ 2 + 1) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    _ = weight n * ‖G t‖ ^ 2 := by simp [weight, div_eq_mul_inv, mul_comm]
    _ ≤ weight n * (intervalSup G (↑n - 1 / 2) (↑n + 1 / 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsup 2) (weight_nonneg _)
    _ ≤ _ := single_le_sum (f := fun i => weight i * (intervalSup G (↑i - 1 / 2) (↑i + 1 / 2)) ^ 2)
      (fun i _ => mul_nonneg (weight_nonneg i) (sq_nonneg _)) hn

private lemma profile_mono (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    halaszProfile u ≤ halaszProfile v := by
  let g : ℝ → ℝ := fun x => x * (1 - Real.log x)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt g (-Real.log x) x := by
    have hl := (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx.ne')
    convert (hasDerivAt_id x).mul hl using 1
    all_goals try rfl
    simp [Pi.sub_apply, hx.ne']
    ring
  have hm : MonotoneOn g (Set.Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun x hx => (hd x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(hd x hx.1).deriv]
      exact neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
  by_cases hu' : 0 < u
  · have hv' : 0 < v := hu'.trans_le huv
    simpa [halaszProfile, not_le.mpr hu', not_le.mpr hv', g] using
      hm ⟨hu', huv.trans hv⟩ ⟨hv', hv⟩ huv
  · have hu0 : u = 0 := le_antisymm (le_of_not_gt hu') hu
    subst u
    by_cases hv' : 0 < v
    · simp [halaszProfile, not_le.mpr hv']
      exact mul_nonneg hv'.le (by linarith [Real.log_nonpos hv'.le hv])
    · simp [halaszProfile, le_of_not_gt hv']

private lemma profile_exp (m : ℝ) : halaszProfile (Real.exp (-m)) = (1 + m) * Real.exp (-m) := by
  simp [halaszProfile, not_le.mpr (Real.exp_pos _)]
  ring

private lemma classical (G : ℝ → ℂ) (M : ℕ) (x C m : ℝ) (hx : 1 < x) (hC : 1 ≤ C) (hm : 0 ≤ m)
    (hG : ∀ t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2),
      ‖G t‖ ≤ C * Real.log x * Real.exp (-m)) :
    halaszProfile (min 1 (halaszL G M / Real.log x)) ≤ 2 * C * (1 + m) * Real.exp (-m) := by
  have hlog := Real.log_pos hx
  have hCp : 0 < C := by linarith
  have hL := upper G M _ (show 0 ≤ C * Real.log x * Real.exp (-m) by positivity) hG
  let a := 2 * C * Real.exp (-m)
  have ha : 0 < a := by dsimp [a]; positivity
  have hdiv : halaszL G M / Real.log x ≤ a := by
    apply (div_le_iff₀ hlog).mpr
    dsimp [a]
    linarith only [hL]
  have hL0 : 0 ≤ halaszL G M := Real.sqrt_nonneg _
  have hu : 0 ≤ min 1 (halaszL G M / Real.log x) :=
    le_min zero_le_one (div_nonneg hL0 hlog.le)
  have he : a * (1 + m) = 2 * C * (1 + m) * Real.exp (-m) := by dsimp [a]; ring
  rw [← he]
  by_cases h : a ≤ 1
  · refine (profile_mono _ _ hu ((min_le_right _ _).trans hdiv) h).trans ?_
    have hlogC : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
    rw [halaszProfile, if_neg (not_le.mpr ha)]
    have halog : Real.log a = Real.log (2 * C) - m := by
      dsimp [a]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [halog]
    exact mul_le_mul_of_nonneg_left (by linarith) ha.le
  · refine (profile_mono _ 1 hu (min_le_left _ _) le_rfl).trans ?_
    have h1 : halaszProfile 1 = 1 := by norm_num [halaszProfile]
    rw [h1]
    exact le_trans (le_of_not_ge h) (le_mul_of_one_le_right ha.le (by linarith))

private noncomputable def line (s j t : ℝ) : ℂ := (s : ℂ) + ((t - j : ℝ) : ℂ) * Complex.I

private noncomputable def twist (s j : ℝ) (n : ℕ) : ℂ :=
  (n : ℂ) ^ ((1 : ℂ) - (s : ℂ) + (j : ℂ) * Complex.I)

private lemma twist_mul (s j : ℝ) (hs : 1 < s) : IsCompletelyMultiplicativeBounded (twist s j) := by
  refine ⟨by simp [twist], ?_, ?_⟩
  · intro a b _ _
    simp only [twist, Nat.cast_mul]
    simpa only [Complex.ofReal_natCast] using
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
        ((1 : ℂ) - (s : ℂ) + (j : ℂ) * Complex.I)
  · intro n
    let z : ℂ := 1 - (s : ℂ) + (j : ℂ) * Complex.I
    have hz : z.re = 1 - s := by simp [z, Complex.add_re, Complex.sub_re, Complex.mul_re]
    change ‖(n : ℂ) ^ z‖ ≤ 1
    by_cases hn : n = 0
    · have hne : z ≠ 0 := by
        intro he
        have := congrArg Complex.re he
        simp only [hz, Complex.zero_re] at this
        linarith
      simp [hn, Complex.zero_cpow hne]
    · rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hz]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Nat.pos_of_ne_zero hn)) (by linarith)

private lemma line_re (s j t : ℝ) : (line s j t).re = s := by
  simp [line, Complex.add_re, Complex.mul_re]

private noncomputable def zTerm (s j t : ℝ) (n : ℕ) : ℂ := 1 / (n : ℂ) ^ line s j t
private noncomputable def rTerm (s : ℝ) (n : ℕ) : ℝ := 1 / (n : ℝ) ^ s

private lemma zTerm_norm (s j t : ℝ) (hs : 1 < s) (n : ℕ) : ‖zTerm s j t n‖ = rTerm s n := by
  by_cases hn : n = 0
  · have hs' : line s j t ≠ 0 := by
      intro he
      have := congrArg Complex.re he
      simp only [line_re, Complex.zero_re] at this
      linarith
    simp [hn, zTerm, rTerm, Complex.zero_cpow hs', Real.zero_rpow (by linarith : s ≠ 0)]
  · rw [zTerm, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), line_re]
    rfl

private lemma zTerm_peak (s j : ℝ) (n : ℕ) : zTerm s j j n = ((rTerm s n : ℝ) : ℂ) := by
  simp only [zTerm, line, sub_self, Complex.ofReal_zero, zero_mul, add_zero, rTerm, Complex.ofReal_div,
    Complex.ofReal_one]
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]

private lemma partial_eq (s j t : ℝ) (hs : 1 < s) (X : ℕ) :
    truncDirichlet (twist s j) X t = ∑ n ∈ range (X + 1), zTerm s j t n := by
  have hset : range (X + 1) = insert 0 (Finset.Icc 1 X) := by
    ext n
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hz : line s j t ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp only [line_re, Complex.zero_re] at this
    linarith
  rw [hset, sum_insert (by simp), show zTerm s j t 0 = 0 by simp [zTerm, Complex.zero_cpow hz], zero_add]
  unfold truncDirichlet
  apply sum_congr rfl
  intro n hn
  have np : 0 < n := (mem_Icc.mp hn).1
  have nn : (n : ℂ) ≠ 0 := by exact_mod_cast np.ne'
  have hex : Complex.exp (-(t * Real.log (n : ℝ)) * Complex.I) =
      (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero nn, ← Complex.natCast_log]
    push_cast
    congr 1
    ring
  rw [hex, twist, zTerm, one_div, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
    ← Complex.cpow_neg_one (↑(n : ℝ) : ℂ), Complex.ofReal_natCast, ← Complex.cpow_add _ _ nn,
    ← Complex.cpow_add _ _ nn]
  congr 1
  unfold line
  push_cast
  ring

private lemma peak (s j : ℝ) (hs : 1 < s) (X : ℕ) :
    ‖truncDirichlet (twist s j) X j‖ = ∑ n ∈ range (X + 1), rTerm s n := by
  simp_rw [partial_eq s j j hs, zTerm_peak, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg fun n _ => by unfold rTerm; positivity)

private lemma global_bound (s j : ℝ) (hs : 1 < s) (X : ℕ) (t : ℝ) :
    ‖truncDirichlet (twist s j) X t‖ ≤ ∑ n ∈ range (X + 1), rTerm s n := by
  rw [partial_eq s j t hs, ← sum_congr rfl (fun n _ => zTerm_norm s j t hs n)]
  exact norm_sum_le _ _

private lemma weighted_bound (G : ℝ → ℂ) (k m : ℕ) (hk : 1 ≤ k) (B A : ℝ)
    (hB : ∀ t ∈ Set.Icc (-(k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), ‖G t‖ ≤ B)
    (hA : ∀ t, ‖G t‖ ≤ A) :
    halaszL G m ^ 2 ≤ 4 * B ^ 2 + (2 / (k : ℝ)) * A ^ 2 := by
  let g : ℤ → ℝ := fun n => if (k : ℤ) < |n| then weight n else 0
  have ht : ∑ n ∈ centers m, g n ≤ 2 / (k : ℝ) := tail_weight k m hk
  unfold halaszL
  change (Real.sqrt (∑ n ∈ centers m, weight n * (intervalSup G (↑n - 1 / 2) (↑n + 1 / 2)) ^ 2)) ^ 2 ≤ _
  rw [Real.sq_sqrt (sum_nonneg fun n _ => mul_nonneg (weight_nonneg n) (sq_nonneg _))]
  calc
    _ ≤ ∑ n ∈ centers m, (weight n * B ^ 2 + g n * A ^ 2) := by
      apply sum_le_sum
      intro n hn
      by_cases h : (k : ℤ) < |n|
      · obtain ⟨hp, hq⟩ := sup_bounds G _ _ n A (center_mem n) (fun t _ => hA t)
        rw [show g n = weight n by simp [g, h]]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hq 2) (weight_nonneg n)).trans
          (le_add_of_nonneg_left (mul_nonneg (weight_nonneg n) (sq_nonneg _)))
      · have hn' : n ∈ centers k := mem_Icc.mpr (abs_le.mp (le_of_not_gt h))
        obtain ⟨hp, hq⟩ := sup_bounds G _ _ n B (center_mem n)
          (fun t ht => hB t (local_subset hn' ht))
        simpa [g, h] using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hq 2) (weight_nonneg n)
    _ = (∑ n ∈ centers m, weight n) * B ^ 2 + (∑ n ∈ centers m, g n) * A ^ 2 := by
      rw [sum_add_distrib, sum_mul, sum_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (weight_sum m) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ht (sq_nonneg _))

private lemma large_real_sum (D : ℝ) (hD : 0 < D) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ D < ∑' n, rTerm s n := by
  have hlim : ∀ᶠ s in 𝓝[>] (1 : ℝ), (1 / 2 : ℝ) < (s - 1) * ∑' n, rTerm s n :=
    tendsto_sub_mul_tsum_nat_rpow.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hs : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s := self_mem_nhdsWithin
  have hδ : ∀ᶠ s in 𝓝[>] (1 : ℝ), s < min 2 (1 + 1 / (2 * D)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by norm_num) (by linarith [show 0 < 1 / (2 * D) by positivity])))
  obtain ⟨s, hs, hδ, hlim⟩ := (hs.and (hδ.and hlim)).exists
  refine ⟨s, hs, hδ.le.trans (min_le_left _ _), ?_⟩
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.le)
  have h₂ : s - 1 < 1 / (2 * D) := by linarith [hδ.trans_le (min_le_right _ _)]
  have h₃ := (lt_div_iff₀ (show 0 < 2 * D by positivity)).mp h₂
  linarith

private lemma uniform_tail (s j : ℝ) (hs : 1 < s) :
    ∀ᶠ N in atTop, ∀ t : ℝ,
      ‖riemannZeta (line s j t) - ∑ n ∈ range N, zTerm s j t n‖ < 1 := by
  have hu : Summable (rTerm s) := Real.summable_one_div_nat_rpow.mpr hs
  have h := tendstoUniformlyOn_tsum_nat (f := fun n t => zTerm s j t n)
    (s := Set.univ) hu (fun n t _ => (zTerm_norm s j t hs n).le)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one] with N hN t
  have hζ := zeta_eq_tsum_one_div_nat_cpow (show 1 < (line s j t).re by rwa [line_re])
  rw [hζ]
  simpa only [dist_eq_norm, zTerm] using hN t (Set.mem_univ _)

private lemma compact_bound (k : ℕ) (j : ℝ) (hj : (k : ℝ) + 1 / 2 < j) :
    ∃ C : ℝ, ∀ s ∈ Set.Icc (1 : ℝ) 2,
      ∀ t ∈ Set.Icc (-(k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), ‖riemannZeta (line s j t)‖ ≤ C := by
  let S := Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-(k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hline : Continuous fun p : ℝ × ℝ => line p.1 j p.2 := by unfold line; fun_prop
  have hf : ContinuousOn (fun p : ℝ × ℝ => riemannZeta (line p.1 j p.2)) S := by
    intro p hp
    have hne : line p.1 j p.2 ≠ 1 := by
      intro he
      have hh := congrArg Complex.im he
      have ht : p.2 ≤ (k : ℝ) + 1 / 2 := hp.2.2
      simp [line, Complex.add_im, Complex.mul_im] at hh
      linarith
    have hl : ContinuousAt (fun q : ℝ × ℝ => line q.1 j q.2) p := hline.continuousAt
    exact (ContinuousAt.comp (f := fun q : ℝ × ℝ => line q.1 j q.2)
      (differentiableAt_riemannZeta hne).continuousAt hl).continuousWithinAt
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf
  exact ⟨C, fun s hs t ht => hC (s, t) ⟨hs, ht⟩⟩

private lemma example_small (c : ℝ) (hc : 0 < c) :
    ∃ (X : ℕ) (f : ℕ → ℂ),
      3 ≤ X ∧ IsCompletelyMultiplicativeBounded f ∧
        halaszL (truncDirichlet f X) (Nat.floor ((Real.log (X : ℝ)) ^ 2) + 1) <
          c * intervalSup (truncDirichlet f X) (-((Real.log (X : ℝ)) ^ 2)) ((Real.log (X : ℝ)) ^ 2) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (8 / c ^ 2))
  have hk1 : 1 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk.le : (1 : ℝ) ≤ k)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have htail : 2 / (k : ℝ) < c ^ 2 / 4 := by
    apply (div_lt_iff₀ hkpos).mpr
    have hh := (div_lt_iff₀ (sq_pos_of_pos hc)).mp ((le_max_right _ _).trans_lt hk)
    nlinarith only [hh]
  let j : ℝ := (k : ℝ) + 1
  obtain ⟨C, hC⟩ := compact_bound k j (by dsimp [j]; linarith)
  let B := max C 0 + 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  let D := max 1 (4 * B / c)
  have hD1 : 1 ≤ D := le_max_left _ _
  obtain ⟨s, hs, hs2, hDs⟩ := large_real_sum D (zero_lt_one.trans_le hD1)
  have hu : Summable (rTerm s) := Real.summable_one_div_nat_rpow.mpr hs
  have hAev : ∀ᶠ n in atTop, D < ∑ i ∈ range n, rTerm s i :=
    hu.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds hDs)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hAev.and (uniform_tail s j hs))
  obtain ⟨P, hP⟩ := exists_nat_gt (Real.exp j)
  let X := N + P + 3
  have hX3 : 3 ≤ X := by dsimp [X]; omega
  have hP' : (P : ℝ) ≤ X := by exact_mod_cast (show P ≤ X by dsimp [X]; omega)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hjlog : j ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hXpos).mpr (hP.le.trans hP')
  have hj1 : 1 ≤ j := by dsimp [j]; linarith
  have hjmem : j ∈ Set.Icc (-((Real.log (X : ℝ)) ^ 2)) ((Real.log (X : ℝ)) ^ 2) := by
    have hlog1 := hj1.trans hjlog
    exact ⟨by linarith [sq_nonneg (Real.log (X : ℝ))],
      by nlinarith [sq_nonneg (Real.log (X : ℝ) - 1)]⟩
  let f := twist s j
  let G := truncDirichlet f X
  let A := ∑ n ∈ range (X + 1), rTerm s n
  let m := Nat.floor ((Real.log (X : ℝ)) ^ 2) + 1
  have hN' : N ≤ X + 1 := by dsimp [X]; omega
  obtain ⟨hDA, htail'⟩ := hN (X + 1) hN'
  have hDA' : D < A := hDA
  have hApos : 0 < A := (zero_lt_one.trans_le hD1).trans hDA'
  have hglob : ∀ t, ‖G t‖ ≤ A := global_bound s j hs X
  have hlocal (t : ℝ) (ht : t ∈ Set.Icc (-(k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) :
      ‖G t‖ ≤ B := by
    have hCt := hC s ⟨hs.le, hs2⟩ t ht
    have ht' := htail' t
    rw [← partial_eq s j t hs X] at ht'
    change ‖riemannZeta (line s j t) - G t‖ < 1 at ht'
    have hdiff : ‖G t - riemannZeta (line s j t)‖ < 1 := by rwa [norm_sub_rev]
    calc
      ‖G t‖ = ‖G t - riemannZeta (line s j t) + riemannZeta (line s j t)‖ := by rw [sub_add_cancel]
      _ ≤ ‖G t - riemannZeta (line s j t)‖ + ‖riemannZeta (line s j t)‖ := norm_add_le _ _
      _ ≤ B := by dsimp [B]; linarith [le_max_left C 0]
  have hsup : A ≤ intervalSup G (-((Real.log (X : ℝ)) ^ 2)) ((Real.log (X : ℝ)) ^ 2) := by
    have hpeak : ‖G j‖ = A := peak s j hs X
    rw [← hpeak]
    apply le_csSup
    · exact ⟨A, by rintro _ ⟨t, _, rfl⟩; exact hglob t⟩
    · exact ⟨j, hjmem, rfl⟩
  have h4B : 4 * B < c * A := by
    have hh : 4 * B / c < A := (le_max_right 1 _).trans_lt hDA'
    exact (div_lt_iff₀' hc).mp hh
  have hBsq := pow_lt_pow_left₀ h4B (show 0 ≤ 4 * B by positivity) (by decide : 2 ≠ 0)
  have hAsq := mul_lt_mul_of_pos_right htail (sq_pos_of_pos hApos)
  have hweighted := weighted_bound G k m hk1 B A hlocal hglob
  have hsq : halaszL G m ^ 2 < (c * A) ^ 2 := by
    nlinarith only [hweighted, hBsq, hAsq, sq_nonneg (c * A)]
  have hL : halaszL G m < c * A := by
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ (show 0 ≤ c * A by positivity) h 2)) hsq
  exact ⟨X, f, hX3, twist_mul s j hs, hL.trans_le (mul_le_mul_of_nonneg_left hsup hc.le)⟩

end OMA.H297421

theorem OMA.solution : type_of% @OMA.S_mo_297421.main :=
  ⟨OMA.H297421.upper, OMA.H297421.upper_sup, OMA.H297421.lower, OMA.H297421.profile_mono,
    fun m _ => OMA.H297421.profile_exp m, OMA.H297421.classical, OMA.H297421.example_small⟩
