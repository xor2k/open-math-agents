import OMAStatements.S_mo_215798

open OMA.S_mo_215798 Filter Asymptotics
open scoped Filter

universe u

private theorem extend_from_ray (f : ℝ → ℝ) (s : ℝ)
    (hf : ContinuousOn f (Set.Ioi s)) :
    ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n : ℝ) ≤ x → g x = f x := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  have hcontinuous : Continuous (fun x : ℝ => max (n : ℝ) x) :=
    continuous_const.max continuous_id
  refine ⟨⟨fun x => f (max (n : ℝ) x), hf.comp_continuous hcontinuous ?_⟩, n, ?_⟩
  · intro x
    exact hn.trans_le (le_max_left (n : ℝ) x)
  · intro x hx
    change f (max (n : ℝ) x) = f x
    rw [max_eq_right hx]

private theorem ratio_bounds {a b C : ℝ} (hC : 0 ≤ C) :
    |a| ≤ C * |b| ↔ ((↑(-C) : EReal) ≤ ratio a b ∧ ratio a b ≤ (↑C : EReal)) := by
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · subst a
      simp [ratio, hC]
    · simp [ratio, ha, (abs_pos.mpr ha).not_ge]
  · rw [ratio, if_neg (fun h => hb h.1), EReal.coe_le_coe_iff, EReal.coe_le_coe_iff,
      ← abs_le, abs_div, div_le_iff₀ (abs_pos.mpr hb)]

private theorem domination_iff_finite_limits (f g : FunctionRep) :
    ofFunction none f ≤ ofFunction none g ↔ finiteLimits f g := by
  change ((f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ)) ↔ _
  constructor
  · intro h
    obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp h
    have hratio : ∀ᶠ x in atTop,
        ((↑(-C) : EReal) ≤ ratio (f x) (g x) ∧ ratio (f x) (g x) ≤ (↑C : EReal)) :=
      hbound.mono fun x hx => (ratio_bounds hC.le).mp (by simpa only [Real.norm_eq_abs] using hx)
    exact ⟨(EReal.bot_lt_coe (-C)).trans_le (le_liminf_of_le (h := hratio.mono fun _ hx => hx.1)),
      (limsup_le_of_le (h := hratio.mono fun _ hx => hx.2)).trans_lt (EReal.coe_lt_top C)⟩
  · rintro ⟨hlower, hupper⟩
    obtain ⟨a, _, ha⟩ := EReal.exists_between_coe_real hlower
    obtain ⟨b, hb, _⟩ := EReal.exists_between_coe_real hupper
    let C : ℝ := max |a| |b|
    have hC : 0 ≤ C := (abs_nonneg a).trans (le_max_left _ _)
    have hCa : (↑(-C) : EReal) ≤ ↑a :=
      EReal.coe_le_coe <| (neg_le_neg (le_max_left |a| |b|)).trans (neg_abs_le a)
    have hbC : (↑b : EReal) ≤ ↑C :=
      EReal.coe_le_coe <| (le_abs_self b).trans (le_max_right _ _)
    apply IsBigO.of_bound C
    filter_upwards [eventually_lt_of_lt_liminf ha, eventually_lt_of_limsup_lt hb] with x hx hy
    simpa only [Real.norm_eq_abs] using
      (ratio_bounds hC).mpr ⟨hCa.trans hx.le, hy.le.trans hbC⟩

private theorem not_domination_of_peaks (f g : FunctionRep)
    (h : ∀ r : ℝ, ∃ x ≥ r, f x = 1 + x ^ 2 ∧ g x = 1) :
    ¬ ofFunction none f ≤ ofFunction none g := by
  intro hfg
  change (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ) at hfg
  obtain ⟨C, hC⟩ := hfg.bound
  obtain ⟨r, hr⟩ := eventually_atTop.mp hC
  obtain ⟨x, hx, hfx, hgx⟩ := h (max r (max C 1))
  obtain ⟨hrx, hthreshold⟩ := max_le_iff.mp hx
  obtain ⟨hCx, hx1⟩ := max_le_iff.mp hthreshold
  have hx_sq : x ≤ x ^ 2 := by
    nlinarith [mul_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans hx1) (sub_nonneg.mpr hx1)]
  have hbound := hr x hrx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hfx, hgx, abs_of_nonneg (by positivity),
    abs_one, mul_one] at hbound
  linarith

private theorem incomparable_positive :
    ∃ f g : FunctionRep, (∀ x, 0 < f x ∧ 0 < g x) ∧
      ¬ ofFunction none f ≤ ofFunction none g ∧ ¬ ofFunction none g ≤ ofFunction none f := by
  let f : FunctionRep := ⟨fun x => 1 + x ^ 2 * |Real.cos x|, by fun_prop⟩
  let g : FunctionRep := ⟨fun x => 1 + x ^ 2 * |Real.sin x|, by fun_prop⟩
  have hπ (n : ℕ) : (n : ℝ) ≤ n * Real.pi :=
    le_mul_of_one_le_right (Nat.cast_nonneg n) (by linarith [Real.one_le_pi_div_two])
  refine ⟨f, g, ?_, not_domination_of_peaks f g ?_, not_domination_of_peaks g f ?_⟩
  · intro x
    change 0 < 1 + x ^ 2 * |Real.cos x| ∧ 0 < 1 + x ^ 2 * |Real.sin x|
    constructor <;> positivity
  · intro r
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨n * Real.pi, hn.trans (hπ n), ?_, ?_⟩
    · simp [f, Real.cos_nat_mul_pi, abs_pow]
    · simp [g, Real.sin_nat_mul_pi]
  · intro r
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨n * Real.pi + Real.pi / 2, (hn.trans (hπ n)).trans ?_, ?_, ?_⟩
    · linarith [Real.pi_pos]
    · simp [g, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, abs_pow]
    · simp [f, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]

private theorem domination_on_some_tail {f g : FunctionRep}
    (h : ofFunction none f ≤ ofFunction none g) :
    ∃ n : ℕ, ofFunction (some n) f ≤ ofFunction (some n) g := by
  change (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ) at h
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨r, hr⟩ := eventually_atTop.mp hC
  obtain ⟨n, hn⟩ := exists_nat_ge r
  refine ⟨n, ?_⟩
  change (f : ℝ → ℝ) =O[𝓟 (Set.Ici (n : ℝ))] (g : ℝ → ℝ)
  exact IsBigO.of_bound C (eventually_principal.mpr fun x hx => hr x (hn.trans hx))

private theorem lift_compatible_family (P : Type u) [PartialOrder P]
    (F : ∀ n : ℕ, Stage (some n) →o P)
    (hF : ∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)), F m (transition n m h x) = F n x) :
    ∃! v : Stage none →o P, ∀ (n : ℕ) (x : Stage (some n)), v (inclusion n x) = F n x := by
  have hvalue (n : ℕ) (f : FunctionRep) :
      F n (ofFunction (some n) f) = F 0 (ofFunction (some 0) f) :=
    hF 0 n (Nat.zero_le n) (ofFunction (some 0) f)
  let value (f : Representative none) : P := F 0 (ofFunction (some 0) f.val)
  have hmonotone : Monotone value := by
    intro f g h
    obtain ⟨n, hn⟩ := domination_on_some_tail (f := f.val) (g := g.val) h
    exact ((hvalue n f.val).symm.trans_le ((F n).monotone hn)).trans_eq (hvalue n g.val)
  let v : Stage none →o P :=
    { toFun := Quotient.lift value (fun _ _ h => le_antisymm (hmonotone h.1) (hmonotone h.2))
      monotone' := fun a b => Quotient.inductionOn₂' a b (fun _ _ h => hmonotone h) }
  have hv (n : ℕ) (x : Stage (some n)) : v (inclusion n x) = F n x := by
    refine Antisymmetrization.induction_on (· ≤ ·) x ?_
    intro f
    exact (hvalue n f.val).symm
  refine ⟨v, hv, ?_⟩
  intro w hw
  ext x
  refine Antisymmetrization.induction_on (· ≤ ·) x ?_
  intro f
  exact (hw 0 (ofFunction (some 0) f.val)).trans (hv 0 (ofFunction (some 0) f.val)).symm

theorem OMA.solution : type_of% @OMA.S_mo_215798.main := by
  refine ⟨extend_from_ray, domination_iff_finite_limits, incomparable_positive, ?_,
    lift_compatible_family⟩
  intro n m h x
  refine Antisymmetrization.induction_on (· ≤ ·) x ?_
  intro f
  rfl
