import OMAStatements.S_mo_407489
import Mathlib

open OMA.S_mo_407489

theorem OMA.solution : type_of% @OMA.S_mo_407489.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Rescaled derivative scaling and gradient normalization
    intro f s0 r s hdf
    constructor
    · have hin : HasDerivAt (fun x : ℝ => s0 + r * x) r s := by
        have h := ((hasDerivAt_id' s).const_mul r).const_add s0
        simpa using h
      have h := hdf.hasDerivAt.comp s hin
      have hv : deriv f (s0 + r * s) * r = r * deriv f (s0 + r * s) := mul_comm _ _
      exact (hv ▸ h).deriv
    · intro hr; rw [mul_inv_cancel₀ hr.ne', one_pow]
  · -- (2) Conformal energy change-of-variables scaling
    intro g s0 r a b hr hc
    have h := intervalIntegral.integral_comp_mul_add (f := g) (a := a) (b := b) (c := r) (d := s0) hr
    have hfn : (fun s => r * g (s0 + r * s)) = fun s => r • g (r * s + s0) :=
      funext fun s => by simp only [smul_eq_mul, add_comm s0]
    rw [hfn, intervalIntegral.integral_smul, h,
      show r * a + s0 = s0 + r * a by ring, show r * b + s0 = s0 + r * b by ring,
      smul_smul, mul_inv_cancel₀ hr, one_smul]
  · -- (3) Sphere-bubble domain exhaustion (t0 in (0, 1))
    intro t_seq r_seq t0 h0 h1 ht hr hrpos t
    have hmul : Filter.Tendsto (fun n => t_seq n + r_seq n * t) Filter.atTop (nhds t0) := by
      simpa using ht.add (hr.mul_const t)
    filter_upwards [hmul.eventually (isOpen_Ioo.mem_nhds ⟨h0, h1⟩)] with n hn
    exact ⟨hn.1.le, hn.2.le⟩
  · -- (4) Disk-bubble half-plane domain exhaustion (t_n / r_n -> c)
    intro t_seq r_seq c hrpos ht hr hratio
    constructor
    · intro t hgt
      have hpos : Filter.Tendsto (fun n => t_seq n / r_seq n + t) Filter.atTop (nhds (c + t)) :=
        hratio.add_const t
      have hup : Filter.Tendsto (fun n => t_seq n + r_seq n * t) Filter.atTop (nhds 0) := by
        simpa using ht.add (hr.mul_const t)
      filter_upwards [hpos.eventually (isOpen_Ioi.mem_nhds (by linarith : 0 < c + t)),
        hup.eventually (isOpen_Iio.mem_nhds one_pos)] with n hn1 hn2
      have hlb : 0 < t_seq n + r_seq n * t := by
        have := mul_pos (hrpos n) hn1
        have heq : r_seq n * (t_seq n / r_seq n + t) = t_seq n + r_seq n * t := by
          field_simp [(hrpos n).ne']
        linarith
      exact ⟨hlb.le, hn2.le⟩
    · intro t hlt
      have hneg : Filter.Tendsto (fun n => t_seq n / r_seq n + t) Filter.atTop (nhds (c + t)) :=
        hratio.add_const t
      filter_upwards [hneg.eventually (isOpen_Iio.mem_nhds (by linarith : c + t < 0))] with n hn
      have := mul_neg_of_pos_of_neg (hrpos n) hn
      have heq : r_seq n * (t_seq n / r_seq n + t) = t_seq n + r_seq n * t := by
        field_simp [(hrpos n).ne']
      linarith
  · -- (5) Finite-energy strip tail vanishing (pigeonhole on unit intervals)
    intro e E0 M hM _ hint hbd
    have h0N : ∀ N : ℕ, IntervalIntegrable e MeasureTheory.volume (0 : ℝ) (N : ℝ) := fun N => by
      induction N with
      | zero => simp
      | succ k ih => exact ih.trans (hint k)
    have hsum_all : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), e x) =
        ∫ x in (0 : ℝ)..(N : ℝ), e x := fun N => by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals (h0N m) (hint m)
    have hsum := hsum_all M
    by_contra h
    push Not at h
    have hgt : (M : ℝ) * (E0 / (M : ℝ)) <
        ∑ k ∈ Finset.range M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), e x := by
      calc (M : ℝ) * (E0 / (M : ℝ))
          = ∑ _ ∈ Finset.range M, (E0 / (M : ℝ)) := by simp
        _ < ∑ k ∈ Finset.range M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), e x :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hM.ne')
              fun k hk => h k (Finset.mem_range.mp hk)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    rw [mul_div_cancel₀ _ hMpos.ne', hsum] at hgt
    linarith [hbd M]
