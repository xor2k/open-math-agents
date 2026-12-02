import OMAStatements.S_mo_514842

open Finset
open scoped BigOperators
open OMA.S_mo_514842

section

variable {ι : Type} [Fintype ι]

-- Clipping the unreduced height gives a tangent lower bound for the reciprocal gap.
private theorem inverse_gap_lower {x f level : ℝ}
    (hx : 0 < x) (hxf : x ≤ f) (hl : 0 < level) :
    (min f level)⁻¹ - f⁻¹ + (min f level - x) / level ^ 2 ≤ x⁻¹ - f⁻¹ := by
  let t := min f level
  have ht : 0 < t := lt_min (hx.trans_le hxf) hl
  have htl : t ≤ level := min_le_right _ _
  change t⁻¹ - f⁻¹ + (t - x) / level ^ 2 ≤ x⁻¹ - f⁻¹
  suffices (t - x) / level ^ 2 ≤ x⁻¹ - t⁻¹ by linarith
  rw [inv_sub_inv hx.ne' ht.ne']
  by_cases hxt : x ≤ t
  · apply div_le_div_of_nonneg_left (sub_nonneg.mpr hxt) (mul_pos hx ht)
    rw [pow_two]
    exact mul_le_mul (hxt.trans htl) htl ht.le hl.le
  · have hlt : level ≤ f := by
      by_contra! hfl
      exact hxt (by simpa [t, min_eq_left hfl.le] using hxf)
    have hteq : t = level := min_eq_right hlt
    rw [hteq] at hxt ⊢
    have hprod : level ^ 2 ≤ x * level := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hxt) hl.le
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left (inv_anti₀ (pow_pos hl _) hprod)
      (sub_nonpos.mpr (le_of_not_ge hxt))

-- Split the phase cost at the fill level and bound the two pieces separately.
private theorem inverse_cost_upper {a b f level rho : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (haf : a ≤ f)
    (hl : 0 < level) (hbl : b ≤ level) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hnear : b < a → rho * level ≤ b) :
    rho ^ 2 * (b⁻¹ - a⁻¹) ≤
      (min f level)⁻¹ - f⁻¹ + (min f level - b) / level ^ 2 := by
  let c := min a level
  let t := min f level
  have hbc : b ≤ c := le_min hba hbl
  have hct : c ≤ t := min_le_min_right _ haf
  have hc : 0 < c := hb.trans_le hbc
  have ht : 0 < t := hc.trans_le hct
  have ha : 0 < a := hb.trans_le hba
  have htf : t ≤ f := min_le_left _ _
  have hca : c ≤ a := min_le_left _ _
  change rho ^ 2 * (b⁻¹ - a⁻¹) ≤ t⁻¹ - f⁻¹ + (t - b) / level ^ 2
  by_cases hlt : b < a
  · have hbr := hnear hlt
    have hprod : rho ^ 2 * level ^ 2 ≤ b * c := by
      calc
        rho ^ 2 * level ^ 2 = (rho * level) * (rho * level) := by ring
        _ ≤ b * c := mul_le_mul hbr (hbr.trans hbc) (mul_nonneg hr.le hl.le) hb.le
    have hbelow : rho ^ 2 * (b⁻¹ - c⁻¹) ≤ (t - b) / level ^ 2 := calc
      rho ^ 2 * (b⁻¹ - c⁻¹) = (rho ^ 2 * (c - b)) / (b * c) := by
        rw [inv_sub_inv hb.ne' hc.ne', mul_div_assoc]
      _ ≤ (rho ^ 2 * (c - b)) / (rho ^ 2 * level ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg rho) (sub_nonneg.mpr hbc))
          (mul_pos (pow_pos hr _) (pow_pos hl _)) hprod
      _ = (c - b) / level ^ 2 := by field_simp
      _ ≤ (t - b) / level ^ 2 :=
        div_le_div_of_nonneg_right (sub_le_sub_right hct b) (sq_nonneg level)
    have habove : rho ^ 2 * (c⁻¹ - a⁻¹) ≤ t⁻¹ - f⁻¹ := calc
      rho ^ 2 * (c⁻¹ - a⁻¹) ≤ c⁻¹ - a⁻¹ :=
        mul_le_of_le_one_left (sub_nonneg.mpr (inv_anti₀ hc hca)) (pow_le_one₀ hr.le hr1)
      _ ≤ t⁻¹ - f⁻¹ := by
        by_cases hal : a ≤ level
        · have hceq : c = a := min_eq_left hal
          rw [hceq, sub_self]
          exact sub_nonneg.mpr (inv_anti₀ ht htf)
        · have hla : level ≤ a := le_of_not_ge hal
          have hceq : c = level := min_eq_right hla
          have hteq : t = level := min_eq_right (hla.trans haf)
          rw [hceq, hteq]
          exact sub_le_sub_left (inv_anti₀ ha haf) _
    calc
      rho ^ 2 * (b⁻¹ - a⁻¹) =
          rho ^ 2 * (b⁻¹ - c⁻¹) + rho ^ 2 * (c⁻¹ - a⁻¹) := by ring
      _ ≤ _ := by linarith
  · have hzero : b⁻¹ - a⁻¹ = 0 := by rw [le_antisymm hba (le_of_not_gt hlt), sub_self]
    rw [hzero, mul_zero]
    exact add_nonneg (sub_nonneg.mpr (inv_anti₀ ht htf))
      (div_nonneg (sub_nonneg.mpr (hbc.trans hct)) (sq_nonneg level))

private theorem phase_cost_bound {cap endpoint free offline : ι → ℝ} {rho : ℝ}
    (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hend : ∀ i, 0 < endpoint i ∧ endpoint i ≤ cap i)
    (hcap : ∀ i, cap i ≤ free i)
    (hoff : ∀ i, 0 < offline i ∧ offline i ≤ free i)
    (hsum : ∑ i, endpoint i = ∑ i, offline i)
    (hnear : NearWaterFill cap endpoint rho) :
    rho ^ 2 * (potential endpoint - potential cap) ≤ potential offline - potential free := by
  obtain ⟨level, hl, hle, hnear⟩ := hnear
  rw [potential, potential, potential, potential, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  calc
    _ ≤ ∑ i, ((min (free i) level)⁻¹ - (free i)⁻¹ +
        (min (free i) level - endpoint i) / level ^ 2) :=
      sum_le_sum fun i _ =>
        inverse_cost_upper (hend i).1 (hend i).2 (hcap i) hl (hle i) hr hr1 (hnear i)
    _ = ∑ i, ((min (free i) level)⁻¹ - (free i)⁻¹ +
        (min (free i) level - offline i) / level ^ 2) := by
      simp only [div_eq_mul_inv, sum_add_distrib, ← sum_mul, sum_sub_distrib, hsum]
    _ ≤ _ := sum_le_sum fun i _ => inverse_gap_lower (hoff i).1 (hoff i).2 hl

private theorem phaseStart_le_free {s : Schedule ι} {plan : ℕ → ι → ℝ} {n : ℕ}
    (hplan : Feasible s plan n) :
    ∀ k < n, ∀ i, phaseStart s plan k i ≤ freeHeight s k i := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
      intro hk i
      have hk' := (Nat.lt_succ_self k).trans hk
      simpa only [phaseStart, freeHeight, Pi.add_apply] using
        add_le_add ((hplan k hk').1 i |>.2.trans (ih hk' i)) (le_refl (s.boost k i))

-- Adding a common nonnegative boost contracts the reciprocal gap.
private theorem inverse_gap_add_le {x y boost : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hb : 0 ≤ boost) :
    (x + boost)⁻¹ - (y + boost)⁻¹ ≤ x⁻¹ - y⁻¹ := by
  have hy := hx.trans_le hxy
  have hx' := add_pos_of_pos_of_nonneg hx hb
  have hy' := add_pos_of_pos_of_nonneg hy hb
  rw [inv_sub_inv hx'.ne' hy'.ne', inv_sub_inv hx.ne' hy.ne', add_sub_add_right_eq_sub]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (mul_pos hx hy)
    (mul_le_mul (le_add_of_nonneg_right hb) (le_add_of_nonneg_right hb) hy.le hx'.le)

private theorem spend_succ (s : Schedule ι) (plan : ℕ → ι → ℝ) (k : ℕ) :
    spend s plan (k + 1) =
      spend s plan k + (potential (plan k) - potential (phaseStart s plan k)) :=
  sum_range_succ _ _

private theorem free_gap_le_spend {s : Schedule ι} {plan : ℕ → ι → ℝ} {n : ℕ}
    (hboost : ∀ k i, 0 ≤ s.boost k i) (hplan : Feasible s plan n) :
    ∀ k < n, potential (plan k) - potential (freeHeight s k) ≤ spend s plan n := by
  have hprefix : ∀ k < n,
      potential (plan k) - potential (freeHeight s k) ≤ spend s plan (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp [spend, phaseStart, freeHeight]
    | succ k ih =>
        intro hk
        have hk' := (Nat.lt_succ_self k).trans hk
        have hgap : potential (phaseStart s plan (k + 1)) - potential (freeHeight s (k + 1)) ≤
            potential (plan k) - potential (freeHeight s k) := by
          simp only [potential, ← sum_sub_distrib, phaseStart, freeHeight, Pi.add_apply]
          exact sum_le_sum fun i _ =>
            inverse_gap_add_le ((hplan k hk').1 i).1
              (((hplan k hk').1 i).2.trans (phaseStart_le_free hplan k hk' i)) (hboost k i)
        rw [spend_succ]
        linarith [ih hk']
  intro k hk
  refine (hprefix k hk).trans ?_
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt hk))
  intro j hj _
  rw [potential, potential, ← sum_sub_distrib]
  exact sum_nonneg fun i _ =>
    sub_nonneg.mpr (inv_anti₀ ((hplan j (mem_range.mp hj)).1 i).1
      ((hplan j (mem_range.mp hj)).1 i).2)

private theorem near_spend_bound {s : Schedule ι} {offline plan : ℕ → ι → ℝ} {n : ℕ}
    {rho : ℝ} (hboost : ∀ k i, 0 ≤ s.boost k i) (hoff : Feasible s offline n)
    (hr : 0 < rho) (hr1 : rho ≤ 1) (hplan : Feasible s plan n)
    (hnear : ∀ k < n, NearWaterFill (phaseStart s plan k) (plan k) rho) :
    spend s plan n ≤ (n : ℝ) / rho ^ 2 * spend s offline n := by
  have hscaled : rho ^ 2 * spend s plan n ≤ (n : ℝ) * spend s offline n := by
    rw [spend, mul_sum]
    calc
      _ ≤ ∑ _k ∈ range n, spend s offline n := by
        refine sum_le_sum fun k hk => ?_
        have hkn := mem_range.mp hk
        have hstep := phase_cost_bound hr hr1 (hplan k hkn).1 (phaseStart_le_free hplan k hkn)
          (fun i => ⟨((hoff k hkn).1 i).1,
            ((hoff k hkn).1 i).2.trans (phaseStart_le_free hoff k hkn i)⟩)
          ((hplan k hkn).2.trans (hoff k hkn).2.symm) (hnear k hkn)
        exact hstep.trans (free_gap_le_spend hboost hoff k hkn)
      _ = _ := by simp
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (pow_pos hr _)).2 (by simpa only [mul_comm] using hscaled)

private theorem waterLevel_spec {cap : ι → ℝ} {remaining : ℝ}
    (hcap : ∀ i, 0 < cap i) (hrem : 0 < remaining) (hbound : remaining ≤ ∑ i, cap i) :
    0 < waterLevel cap remaining ∧ (∑ i, min (cap i) (waterLevel cap remaining)) = remaining := by
  let F : ℝ → ℝ := fun level => ∑ i, min (cap i) level
  let top := ∑ i, cap i
  have htop : 0 ≤ top := sum_nonneg fun i _ => (hcap i).le
  have hzero : F 0 = 0 := sum_eq_zero fun i _ => min_eq_right (hcap i).le
  have hmax : F top = top := by
    exact sum_congr rfl fun i _ =>
      min_eq_left (single_le_sum (fun j _ => (hcap j).le) (mem_univ i))
  have hcont : Continuous F :=
    continuous_finsetSum univ fun _ _ => continuous_const.min continuous_id
  have hmem : remaining ∈ Set.Icc (F 0) (F top) := by
    rw [hzero, hmax]
    exact ⟨hrem.le, hbound⟩
  obtain ⟨level, hlevel, hvalue⟩ := intermediate_value_Icc htop hcont.continuousOn hmem
  have hl : 0 < level := by
    by_contra! h
    rw [le_antisymm h hlevel.1, hzero] at hvalue
    exact hrem.ne' hvalue.symm
  have hex : ∃ level > 0, (∑ i, min (cap i) level) = remaining := ⟨level, hl, hvalue⟩
  classical
  simpa only [waterLevel, dif_pos hex] using Classical.choose_spec hex

private theorem online_eq_min (s : Schedule ι) (k : ℕ) (i : ι) :
    onlinePlan s k i = min (phaseStart s (onlinePlan s) k i)
      (waterLevel (phaseStart s (onlinePlan s) k) (s.remaining k)) := by
  cases k <;> rfl

private theorem online_phases [Nonempty ι] {s : Schedule ι} {offline : ℕ → ι → ℝ} {n : ℕ}
    (hinit : ∀ i, 0 < s.initial i) (hboost : ∀ k i, 0 ≤ s.boost k i)
    (hoff : Feasible s offline n) :
    ∀ k < n,
      ((∀ i, 0 < onlinePlan s k i ∧ onlinePlan s k i ≤ phaseStart s (onlinePlan s) k i) ∧
        (∑ i, onlinePlan s k i) = s.remaining k) ∧
      NearWaterFill (phaseStart s (onlinePlan s) k) (onlinePlan s k) 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      have hc : (∀ i, 0 < phaseStart s (onlinePlan s) k i) ∧
          (∑ i, phaseStart s (onlinePlan s) k i) = ∑ i, phaseStart s offline k i := by
        cases k with
        | zero => exact ⟨hinit, rfl⟩
        | succ k =>
            have hk' := (Nat.lt_succ_self k).trans hk
            have hprev := (ih k (Nat.lt_succ_self k) hk').1
            constructor
            · exact fun i => add_pos_of_pos_of_nonneg (hprev.1 i).1 (hboost k i)
            · simp only [phaseStart, Pi.add_apply, sum_add_distrib, hprev.2, (hoff k hk').2]
      have hrem : 0 < s.remaining k := by
        rw [← (hoff k hk).2]
        exact sum_pos (fun i _ => ((hoff k hk).1 i).1) univ_nonempty
      have hbound : s.remaining k ≤ ∑ i, phaseStart s (onlinePlan s) k i := by
        rw [hc.2, ← (hoff k hk).2]
        exact sum_le_sum fun i _ => ((hoff k hk).1 i).2
      obtain ⟨hl, hsum⟩ := waterLevel_spec hc.1 hrem hbound
      refine ⟨⟨fun i => ?_, ?_⟩, ⟨_, hl, fun i => ?_, fun i hi => ?_⟩⟩
      · rw [online_eq_min]
        exact ⟨lt_min (hc.1 i) hl, min_le_left _ _⟩
      · simpa only [online_eq_min] using hsum
      · rw [online_eq_min]
        exact min_le_right _ _
      · rw [online_eq_min] at hi ⊢
        have hle : waterLevel (phaseStart s (onlinePlan s) k) (s.remaining k) ≤
            phaseStart s (onlinePlan s) k i := by
          by_contra! h
          rw [min_eq_left h.le] at hi
          exact (lt_irrefl _ hi)
        rw [one_mul, min_eq_right hle]

end

theorem OMA.solution : type_of% @OMA.S_mo_514842.main := by
  intro ι _ _ s offline n hinit hboost hoff
  have honline := online_phases hinit hboost hoff
  have hfeas : Feasible s (onlinePlan s) n := fun k hk => (honline k hk).1
  have hnear : ∀ k < n, NearWaterFill (phaseStart s (onlinePlan s) k) (onlinePlan s k) 1 :=
    fun k hk => (honline k hk).2
  refine ⟨⟨hfeas, ?_⟩, fun plan rho hr hr1 hp hn => near_spend_bound hboost hoff hr hr1 hp hn⟩
  simpa using near_spend_bound hboost hoff (rho := 1) zero_lt_one le_rfl hfeas hnear
