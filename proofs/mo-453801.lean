import OMAStatements.S_mo_453801
import Mathlib

namespace H453801
open OMA.S_mo_453801

lemma shift_marg {f : Table} {p q r : PairTable} (t : ℝ) (h : HasMarginals f p q r) :
    HasMarginals (shift f t) p q r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x y => ?_, fun x z => ?_, fun y z => ?_⟩
  · rw [← h1]; cases x <;> cases y <;> simp [shift] <;> ring
  · rw [← h2]; cases x <;> cases z <;> simp [shift] <;> ring
  · rw [← h3]; cases y <;> cases z <;> simp [shift] <;> ring

lemma shift_shift (f : Table) (t : ℝ) : shift (shift f t) (-t) = f := by
  funext x y z; cases x <;> cases y <;> cases z <;> simp [shift]

lemma eq_shift {g : Table} {p q r : PairTable} (h : HasMarginals g p q r) :
    g = shift (signed p q r) (g false false false) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Bool.forall_bool] at h1 h2 h3
  funext x y z; cases x <;> cases y <;> cases z <;> simp [shift, signed] <;> linarith

lemma nonneg_iff (f : Table) (s : ℝ) :
    (∀ x y z, 0 ≤ shift f s x y z) ↔ lower f ≤ s ∧ s ≤ upper f := by
  simp only [Bool.forall_bool, shift, lower, upper, max_le_iff, le_min_iff]
  simp
  constructor
  · intro h; refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h]
  · intro h
    obtain ⟨⟨⟨a, b⟩, c, d⟩, ⟨e, e'⟩, g, i⟩ := h
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma ev_eq (f : Table) (s : ℝ) : evenProduct (shift f s) =
    (f false false false + s) * (f false true true + s) * (f true false true + s) * (f true true false + s) := by
  simp [evenProduct, shift]

lemma od_eq (f : Table) (s : ℝ) : oddProduct (shift f s) =
    (f false false true - s) * (f false true false - s) * (f true false false - s) * (f true true true - s) := by
  simp [oddProduct, shift, sub_eq_add_neg]

lemma total {g : Table} {p q r : PairTable} (h : HasMarginals g p q r) (hp : IsPairLaw p) :
    ((g false false false + g false false true) + (g false true false + g false true true) +
    (g true false false + g true false true) + (g true true false + g true true true)) = 1 := by
  rw [h.1, h.1, h.1, h.1]; exact hp.2

lemma prod_lt {a1 a2 a3 a4 b1 b2 b3 b4 : ℝ} (h1 : a1 < b1) (h2 : a2 < b2) (h3 : a3 < b3) (h4 : a4 < b4)
    (g1 : 0 ≤ a1) (g2 : 0 ≤ a2) (g3 : 0 ≤ a3) (g4 : 0 ≤ a4) : a1 * a2 * a3 * a4 < b1 * b2 * b3 * b4 := by
  have := mul_lt_mul'' h1 h2 g1 g2
  have := mul_lt_mul'' this h3 (mul_nonneg g1 g2) g3
  exact mul_lt_mul'' this h4 (mul_nonneg (mul_nonneg g1 g2) g3) g4

lemma gibbs_lt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) :
    Real.negMulLog a < -a * Real.log b + b - a := by
  by_cases ha0 : a = 0
  · subst ha0; simp [Real.negMulLog]; exact hb
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hx : Real.log (b / a) < b / a - 1 := by
    refine Real.log_lt_sub_one_of_pos (div_pos hb ha') ?_
    intro h; rw [div_eq_one_iff_eq ha'.ne'] at h; exact hab h.symm
  rw [Real.log_div hb.ne' ha'.ne'] at hx
  have h2 := mul_lt_mul_of_pos_left hx ha'
  have h3 : a * (b / a - 1) = b - a := by field_simp
  rw [h3] at h2
  simp only [Real.negMulLog]
  nlinarith

lemma gibbs_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    Real.negMulLog a ≤ -a * Real.log b + b - a := by
  by_cases hab : a = b
  · subst hab; simp [Real.negMulLog]
  · exact le_of_lt (gibbs_lt a b ha hb hab)

lemma ent_nonneg (f : Table) (s : ℝ) (h : lower f ≤ s ∧ s ≤ upper f) :
    0 ≤ f false false false + s ∧ 0 ≤ f false true true + s ∧ 0 ≤ f true false true + s ∧
    0 ≤ f true true false + s ∧ 0 ≤ f false false true - s ∧ 0 ≤ f false true false - s ∧
    0 ≤ f true false false - s ∧ 0 ≤ f true true true - s := by
  simp only [lower, upper, max_le_iff, le_min_iff] at h
  obtain ⟨⟨⟨a, b⟩, c, d⟩, ⟨e, e'⟩, g, i⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma ev_lower (f : Table) : evenProduct (shift f (lower f)) = 0 := by
  rw [ev_eq]; simp only [lower]
  rcases max_choice (max (-f false false false) (-f false true true))
    (max (-f true false true) (-f true true false)) with h | h <;> rw [h]
  · rcases max_choice (-f false false false) (-f false true true) with h' | h' <;> rw [h'] <;> ring
  · rcases max_choice (-f true false true) (-f true true false) with h' | h' <;> rw [h'] <;> ring

lemma od_upper (f : Table) : oddProduct (shift f (upper f)) = 0 := by
  rw [od_eq]; simp only [upper]
  rcases min_choice (min (f false false true) (f false true false))
    (min (f true false false) (f true true true)) with h | h <;> rw [h]
  · rcases min_choice (f false false true) (f false true false) with h' | h' <;> rw [h'] <;> ring
  · rcases min_choice (f true false false) (f true true true) with h' | h' <;> rw [h'] <;> ring

lemma strict (f : Table) (s1 s2 : ℝ) (h1 : lower f ≤ s1) (h12 : s1 < s2) (h2 : s2 ≤ upper f) :
    evenProduct (shift f s1) - oddProduct (shift f s1) <
      evenProduct (shift f s2) - oddProduct (shift f s2) := by
  obtain ⟨a1, a2, a3, a4, -, -, -, -⟩ := ent_nonneg f s1 ⟨h1, h12.le.trans h2⟩
  obtain ⟨-, -, -, -, b1, b2, b3, b4⟩ := ent_nonneg f s2 ⟨h1.trans h12.le, h2⟩
  have E := prod_lt (by linarith : f false false false + s1 < f false false false + s2)
    (by linarith : f false true true + s1 < f false true true + s2)
    (by linarith : f true false true + s1 < f true false true + s2)
    (by linarith : f true true false + s1 < f true true false + s2) a1 a2 a3 a4
  have O := prod_lt (by linarith : f false false true - s2 < f false false true - s1)
    (by linarith : f false true false - s2 < f false true false - s1)
    (by linarith : f true false false - s2 < f true false false - s1)
    (by linarith : f true true true - s2 < f true true true - s1) b1 b2 b3 b4
  rw [ev_eq, ev_eq, od_eq, od_eq]
  linarith

lemma ent_eq (f : Table) (s : ℝ) : entropy (shift f s) =
    Real.negMulLog (f false false false + s) + Real.negMulLog (f false true true + s) +
    Real.negMulLog (f true false true + s) + Real.negMulLog (f true true false + s) +
    Real.negMulLog (f false false true - s) + Real.negMulLog (f false true false - s) +
    Real.negMulLog (f true false false - s) + Real.negMulLog (f true true true - s) := by
  simp [entropy, shift, sub_eq_add_neg]

lemma log4 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.log (a * b * c * d) = Real.log a + Real.log b + Real.log c + Real.log d := by
  rw [Real.log_mul (by positivity) hd.ne', Real.log_mul (by positivity) hc.ne',
    Real.log_mul ha.ne' hb.ne']

end H453801

open OMA.S_mo_453801 H453801 in
theorem OMA.solution : type_of% @OMA.S_mo_453801.main := by
  intro p q r hp hq hr f
  have key : ∀ g : Table, HasMarginals g p q r → g = shift f (g false false false) := fun g h => eq_shift h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g, hgJ, hgM⟩
    obtain ⟨s, hs⟩ : ∃ s, g = shift f s := ⟨_, key g hgM⟩
    subst hs
    have hM : HasMarginals f p q r := by
      have := shift_marg (-s) hgM
      rwa [shift_shift] at this
    refine ⟨hM, ?_⟩
    have := (nonneg_iff f s).1 hgJ.1
    linarith [this.1, this.2]
  · rintro ⟨hM, hlu⟩
    refine ⟨shift f (lower f), ⟨(nonneg_iff f _).2 ⟨le_refl _, hlu⟩, ?_⟩, shift_marg _ hM⟩
    exact total (shift_marg _ hM) hp
  · intro hM hlu
    set φ : ℝ → ℝ := fun s => evenProduct (shift f s) - oddProduct (shift f s) with hφ
    have hφc : Continuous φ := by
      simp only [hφ, ev_eq, od_eq]; fun_prop
    have hl0 : φ (lower f) ≤ 0 := by
      simp only [hφ, ev_lower, od_eq]
      obtain ⟨-, -, -, -, b1, b2, b3, b4⟩ := ent_nonneg f (lower f) ⟨le_refl _, hlu⟩
      have := mul_nonneg (mul_nonneg (mul_nonneg b1 b2) b3) b4
      linarith
    have hu0 : 0 ≤ φ (upper f) := by
      simp only [hφ, od_upper, ev_eq]
      obtain ⟨b1, b2, b3, b4, -, -, -, -⟩ := ent_nonneg f (upper f) ⟨hlu, le_refl _⟩
      have := mul_nonneg (mul_nonneg (mul_nonneg b1 b2) b3) b4
      linarith
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hlu hφc.continuousOn ⟨hl0, hu0⟩
    have hEO : evenProduct (shift f t) = oddProduct (shift f t) := by
      simp only [hφ] at hφt; linarith
    refine ⟨t, ht, hEO, ?_, ⟨(nonneg_iff f t).2 ht, total (shift_marg _ hM) hp⟩, shift_marg _ hM, ?_⟩
    · intro s hs hes
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := strict f s t hs.1 h ht.2; linarith
      · have := strict f t s ht.1 h hs.2; linarith
    · intro g hgJ hgM hne
      obtain ⟨s, hs⟩ : ∃ s, g = shift f s := ⟨_, key g hgM⟩
      subst hs
      have hsI := (nonneg_iff f s).1 hgJ.1
      have hst : s ≠ t := by rintro rfl; exact hne rfl
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ent_nonneg f s hsI
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := ent_nonneg f t ht
      have hE := hEO
      rw [ev_eq, od_eq] at hE
      by_cases E0 : (f false false false + t) * (f false true true + t) * (f true false true + t) *
          (f true true false + t) = 0
      · exfalso
        have O0 := hE ▸ E0
        have h1 : t ≤ s := by
          rcases mul_eq_zero.1 E0 with E | E
          · rcases mul_eq_zero.1 E with E | E
            · rcases mul_eq_zero.1 E with E | E <;> linarith
            · linarith
          · linarith
        have h2 : s ≤ t := by
          rcases mul_eq_zero.1 O0 with E | E
          · rcases mul_eq_zero.1 E with E | E
            · rcases mul_eq_zero.1 E with E | E <;> linarith
            · linarith
          · linarith
        exact hst (le_antisymm h2 h1)
      have O0 : (f false false true - t) * (f false true false - t) * (f true false false - t) *
          (f true true true - t) ≠ 0 := hE ▸ E0
      simp only [mul_ne_zero_iff] at E0 O0
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := E0
      obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := O0
      have p1 := lt_of_le_of_ne b1 (Ne.symm e1)
      have p2 := lt_of_le_of_ne b2 (Ne.symm e2)
      have p3 := lt_of_le_of_ne b3 (Ne.symm e3)
      have p4 := lt_of_le_of_ne b4 (Ne.symm e4)
      have p5 := lt_of_le_of_ne b5 (Ne.symm o1)
      have p6 := lt_of_le_of_ne b6 (Ne.symm o2)
      have p7 := lt_of_le_of_ne b7 (Ne.symm o3)
      have p8 := lt_of_le_of_ne b8 (Ne.symm o4)
      have hL := congrArg Real.log hE
      rw [log4 p1 p2 p3 p4, log4 p5 p6 p7 p8] at hL
      have hL2 := congrArg (fun x => (s - t) * x) hL
      have g1 := gibbs_lt _ _ a1 p1 (by intro h; exact hst (by linarith))
      have g2 := gibbs_le _ _ a2 p2
      have g3 := gibbs_le _ _ a3 p3
      have g4 := gibbs_le _ _ a4 p4
      have g5 := gibbs_le _ _ a5 p5
      have g6 := gibbs_le _ _ a6 p6
      have g7 := gibbs_le _ _ a7 p7
      have g8 := gibbs_le _ _ a8 p8
      rw [ent_eq, ent_eq]
      simp only [Real.negMulLog] at g1 g2 g3 g4 g5 g6 g7 g8 ⊢
      linear_combination g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8 - hL2

