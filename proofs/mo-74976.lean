import OMAStatements.S_mo_74976
import Mathlib

open scoped MeasureTheory

private noncomputable def term_ci (n : ℕ) (s : ℝ) : ℝ :=
  (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ) / n) s

private noncomputable def term_oi (n : ℕ) (s : ℝ) : ℝ :=
  (Set.Ioi (n : ℝ)).indicator (fun _ => (1 : ℝ) / n) s

private lemma term_ci_ae_eq_term_oi (n : ℕ) :
    term_ci n =ᵐ[MeasureTheory.volume] term_oi n := by
  have hne : ∀ᵐ s ∂MeasureTheory.volume, s ≠ (n : ℝ) :=
    MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hne] with s hs
  simp only [term_ci, term_oi, Set.indicator, Set.mem_Ici, Set.mem_Ioi]
  by_cases h : (n : ℝ) ≤ s
  · have hlt : (n : ℝ) < s := lt_of_le_of_ne h (Ne.symm hs)
    simp [h, hlt]
  · have hnlt : ¬ ((n : ℝ) < s) := fun hlt => h (le_of_lt hlt)
    simp [h, hnlt]

private lemma term_oi_integrable_and_integral {n : ℕ} {t : ℝ} (hn : (n : ℝ) ≤ t) :
    IntervalIntegrable (term_oi n) MeasureTheory.volume 0 t ∧
      ∫ s in (0 : ℝ)..t, term_oi n s = (t - n) / n := by
  have h0n : Set.EqOn (fun _ => (0 : ℝ)) (term_oi n) (Set.uIoc 0 (n : ℝ)) := by
    intro s hs
    rw [Set.uIoc_of_le (Nat.cast_nonneg n)] at hs
    simp only [term_oi, Set.indicator, Set.mem_Ioi]
    rw [if_neg (not_lt.mpr hs.2)]
  have hnt : Set.EqOn (fun _ => (1 : ℝ) / n) (term_oi n) (Set.uIoc (n : ℝ) t) := by
    intro s hs
    rw [Set.uIoc_of_le hn] at hs
    simp only [term_oi, Set.indicator, Set.mem_Ioi]
    rw [if_pos hs.1]
  have hi0n : IntervalIntegrable (term_oi n) MeasureTheory.volume 0 (n : ℝ) :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr h0n
  have hint : IntervalIntegrable (term_oi n) MeasureTheory.volume (n : ℝ) t :=
    (intervalIntegrable_const (c := (1 : ℝ) / n)).congr hnt
  refine ⟨hi0n.trans hint, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi0n hint]
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => (h0n hs).symm),
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => (hnt hs).symm)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, zero_add]
  ring

private lemma term_ci_integrable_and_integral {n : ℕ} {t : ℝ} (hn : (n : ℝ) ≤ t) :
    IntervalIntegrable (term_ci n) MeasureTheory.volume 0 t ∧
      ∫ s in (0 : ℝ)..t, term_ci n s = (t - n) / n := by
  obtain ⟨hi, heq⟩ := term_oi_integrable_and_integral hn
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc 0 t → term_ci n s = term_oi n s :=
    (term_ci_ae_eq_term_oi n).mono (fun _ hs _ => hs)
  refine ⟨hi.congr_ae (MeasureTheory.ae_restrict_of_ae (term_ci_ae_eq_term_oi n).symm), ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, heq]

theorem OMA.solution : type_of% @OMA.S_mo_74976.main := by
  intro t ht
  dsimp only [OMA.S_mo_74976.F, OMA.S_mo_74976.f]
  let g : ℝ → ℝ := fun s => ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (1 : ℝ) / n
  let h : ℝ → ℝ := fun s => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, term_ci n s
  have hg_eq : Set.EqOn h g (Set.uIoc 0 t) := by
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have hst : s ≤ t := hs.2
    simp only [h, g, term_ci, Set.indicator, Set.mem_Ici]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, _⟩, hns⟩
      exact ⟨hn1, (Nat.le_floor_iff hs0).mpr hns⟩
    · rintro ⟨hn1, hns⟩
      have hns' : (n : ℝ) ≤ s := (Nat.le_floor_iff hs0).mp hns
      exact ⟨⟨hn1, (Nat.le_floor_iff ht).mpr (hns'.trans hst)⟩, hns'⟩
  have h_term : ∀ n ∈ Finset.Icc 1 ⌊t⌋₊,
      IntervalIntegrable (term_ci n) MeasureTheory.volume 0 t ∧
        ∫ s in (0 : ℝ)..t, term_ci n s = (t - n) / n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact term_ci_integrable_and_integral ((Nat.le_floor_iff ht).mp hn.2)
  have hh_int : IntervalIntegrable h MeasureTheory.volume 0 t :=
    (IntervalIntegrable.sum (Finset.Icc 1 ⌊t⌋₊) (fun n hn => (h_term n hn).1)).congr
      (fun s _ => by simp [h])
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 t :=
    hh_int.congr hg_eq
  have h_int_eq : ∫ s in (0 : ℝ)..t, g s = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (t - n) / n := by
    rw [← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => hg_eq hs)]
    dsimp only [h]
    rw [intervalIntegral.integral_finsetSum (fun n hn => (h_term n hn).1)]
    exact Finset.sum_congr rfl (fun n hn => (h_term n hn).2)
  change ∫ s in (0 : ℝ)..t, (g s - Real.log s) = _
  rw [intervalIntegral.integral_sub hg_int intervalIntegral.intervalIntegrable_log']
  rw [h_int_eq, integral_log]
  ring
