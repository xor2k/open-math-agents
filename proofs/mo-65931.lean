import OMAStatements.S_mo_65931

open OMA.S_mo_65931
open scoped BigOperators Topology
open Filter

namespace MO65931Proof

private theorem gapTail_nonneg {gap : ℕ → ℝ} (h : ∀ i, 0 ≤ gap i) (i : ℕ) :
    0 ≤ gapTail gap i :=
  tsum_nonneg fun j => h (j + i)

private theorem runs_normalization (α β : ℝ) (ones : ℕ → ℝ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hβ : 0 ≤ β) (hβ₁ : β < 1)
    (hs : Summable ones) (hn : ∀ i, 0 ≤ ones i) (ht : (∑' i, ones i) = 1)
    (hb : ∀ i, gapTail ones i ≤ β ^ i) :
    Summable (runsGap α ones) ∧ (∀ i, 0 ≤ runsGap α ones i) ∧
      (∑' i, runsGap α ones i) = 1 ∧ 0 < runsGap α ones 0 ∧
      Summable (gapTail (runsGap α ones)) := by
  have hscale : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  have hs' : Summable (runsGap α ones) :=
    (summable_nat_add_iff 1).1 (hs.mul_left (1 - α))
  have hn' (i : ℕ) : 0 ≤ runsGap α ones i := by
    cases i with
    | zero => exact hα.le
    | succ i => exact mul_nonneg hscale (hn i)
  refine ⟨hs', hn', ?_, hα, ?_⟩
  · rw [hs'.tsum_eq_zero_add]
    change α + (∑' i, (1 - α) * ones i) = 1
    rw [Summable.tsum_mul_left _ hs, ht, mul_one]
    ring
  · apply (summable_nat_add_iff 1).1
    refine ((summable_geometric_of_lt_one hβ hβ₁).mul_left (1 - α)).of_nonneg_of_le ?_ ?_
    · exact fun i => gapTail_nonneg hn' (i + 1)
    · intro i
      have hshift : Summable (fun j : ℕ => ones (j + i)) := (summable_nat_add_iff i).2 hs
      change (∑' j : ℕ, (1 - α) * ones (j + i)) ≤ (1 - α) * β ^ i
      rw [Summable.tsum_mul_left (1 - α) hshift]
      exact mul_le_mul_of_nonneg_left (hb i) hscale

private theorem isolated_obstruction (joint : (Bool × Bool) → (Bool × Bool) → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hn : ∀ x y, 0 ≤ joint x y)
    (hord : ∀ x y, ¬ ((y.1 = true → x.1 = true) ∧ (y.2 = true → x.2 = true)) →
      joint x y = 0)
    (hz : (∑ y : Bool × Bool, joint (true, true) y) = 0) :
    (∑ x : Bool × Bool, joint x (true, true)) ≠ δ ^ 2 := by
  have hdiag : joint (true, true) (true, true) = 0 := by
    refine le_antisymm (?_ : joint (true, true) (true, true) ≤ 0) (hn _ _)
    rw [← hz]
    exact Finset.single_le_sum (f := joint (true, true)) (fun y _ => hn _ y) (Finset.mem_univ _)
  have hcol : (∑ x : Bool × Bool, joint x (true, true)) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ -
    cases a <;> cases b
    · exact hord _ _ (by simp)
    · exact hord _ _ (by simp)
    · exact hord _ _ (by simp)
    · exact hdiag
  rw [hcol]
  exact (pow_pos hδ 2).ne

private theorem gapTail_step (gap : ℕ → ℝ) (hg : Summable gap) (i : ℕ) :
    gapTail gap i = gap i + gapTail gap (i + 1) := by
  have hshift : Summable (fun j : ℕ => gap (j + i)) := (summable_nat_add_iff i).2 hg
  simpa only [gapTail, zero_add, Nat.add_assoc, Nat.add_comm 1 i] using
    hshift.tsum_eq_zero_add

private theorem equilibrium_facts (gap : ℕ → ℝ) (hg : Summable gap)
    (hn : ∀ i, 0 ≤ gap i) (hs : (∑' i, gap i) = 1) (hTail : Summable (gapTail gap)) :
    let k := countdownKernel gap hg hn hs
    let v := equilibrium gap hTail
    0 < density gap ∧ 0 ≤ v ∧ k.total v = 1 ∧ k.advance v = v ∧ k.hit v = density gap := by
  dsimp only
  have hhead : gapTail gap 0 = 1 := by simpa [gapTail] using hs
  have hmean : 0 < ∑' i, gapTail gap i := by
    have h := hTail.le_tsum 0 fun i _ => gapTail_nonneg hn i
    rw [hhead] at h
    exact zero_lt_one.trans_le h
  have hd : 0 < density gap := inv_pos.mpr hmean
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · intro i
    exact mul_nonneg hd.le (gapTail_nonneg hn i)
  · change (∑' i, density gap * gapTail gap i) = 1
    rw [Summable.tsum_mul_left _ hTail, density, inv_mul_cancel₀ hmean.ne']
  · apply Subtype.ext
    funext i
    change density gap * gapTail gap (i + 1) + (density gap * gapTail gap 0) * gap i =
      density gap * gapTail gap i
    rw [hhead, mul_one, gapTail_step gap hg i]
    ring
  · change density gap * gapTail gap 0 = density gap
    rw [hhead, mul_one]

private theorem restart_hits_pos (gap : ℕ → ℝ) (hg : Summable gap)
    (hn : ∀ i, 0 ≤ gap i) (hs : (∑' i, gap i) = 1) (hu : 0 < gap 0) :
    let k := countdownKernel gap hg hn hs
    ∀ n, 0 < hits k (restart k) n := by
  let k := countdownKernel gap hg hn hs
  change ∀ n, 0 < hits k (restart k) n
  suffices h : ∀ n, 0 ≤ (k.advance^[n]) (restart k) ∧ 0 < hits k (restart k) n by
    exact fun n => (h n).2
  intro n
  induction n with
  | zero =>
    refine ⟨k.advance_nonneg _ k.atom_nonneg, ?_⟩
    change 0 < atom.val 1 + atom.val 0 * gap 0
    simpa [atom] using hu
  | succ n ih =>
    let v := (k.advance^[n]) (restart k)
    have hn' : 0 ≤ v := ih.1
    have hp : 0 < v.val 0 := ih.2
    rw [hits, Function.iterate_succ_apply']
    refine ⟨k.advance_nonneg _ hn', ?_⟩
    change 0 < v.val 1 + v.val 0 * gap 0
    exact add_pos_of_nonneg_of_pos (hn' 1) (mul_pos hp hu)

private theorem uniform_hit_lower_bound {u : ℕ → ℝ} {c K ρ : ℝ} (hc : 0 < c)
    (hu : ∀ n, 0 < u n) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hb : ∀ n, |u n - c| ≤ K * ρ ^ (n + 1)) :
    ∃ m : ℝ, 0 < m ∧ m ≤ c ∧ ∀ n, m ≤ u n := by
  have hlim : Tendsto (fun n : ℕ => K * ρ ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [pow_succ', ← mul_assoc, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ₁).const_mul (K * ρ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hc)))
  have hex : (Finset.range (N + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  obtain ⟨j, _, hjmin⟩ := Finset.exists_min_image (Finset.range (N + 1)) u hex
  refine ⟨min (c / 2) (u j), lt_min (half_pos hc) (hu j), (min_le_left _ _).trans ?_, ?_⟩
  · linarith
  · intro n
    by_cases h : n < N
    · exact (min_le_right _ _).trans (hjmin n (Finset.mem_range.mpr (by omega)))
    · have hsmall : K * ρ ^ (n + 1) < c / 2 := hN n (Nat.le_of_not_gt h)
      refine (min_le_left _ _).trans ?_
      linarith [hb n, neg_abs_le (u n - c)]

section Kernel

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [LE M]

private theorem raw_eq (k : Kernel M) (δ : ℝ) (v : M) (n : ℕ) :
    raw k δ v n = (k.advance^[n]) v -
      ∑ j ∈ Finset.range n, (δ * (1 - δ) ^ (n - (j + 1))) • (k.advance^[j]) (restart k) := by
  induction n with
  | zero => simp [raw]
  | succ n ih =>
    rw [raw, ih, Finset.sum_range_succ']
    simp only [map_sub, map_add, map_sum, map_smul, Function.iterate_succ_apply',
      Nat.add_sub_add_right, zero_add, Nat.add_sub_cancel, Function.iterate_zero_apply,
      restart, sub_sub]

private theorem hit_raw (k : Kernel M) (δ : ℝ) (v : M) (n : ℕ) :
    k.hit (raw k δ v n) = available δ (hits k (restart k)) (hits k v) n := by
  simp only [raw_eq, available, hits, map_sub, map_sum, map_smul, smul_eq_mul]

private theorem branch_smul (k : Kernel M) (p a : ℝ) (v : M) (b : Bool) :
    branch k p (a • v) b = a • branch k p v b := by
  have hselected : selected k p (a • v) = a • selected k p v := by
    simp only [selected, map_smul, smul_eq_mul, smul_smul, mul_left_comm]
  cases b <;> simp only [branch, hselected, ← smul_sub, map_smul]

/- The stepwise coupling discussed by jdods in MathOverflow 65931 uses conditional
branch probabilities. Here the history of the accepted renewals determines the
latent state up to a scalar, and each true branch has conditional mass `δ`. -/
private theorem thinning_of_lower_bound (k : Kernel M) (v₀ : M) (hv : 0 ≤ v₀)
    (htotal : k.total v₀ = 1) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hbound : ∀ seen n, δ * (1 - δ) ^ n ≤ k.hit (raw k δ (base k v₀ seen) n)) :
    BernoulliThinning k v₀ := by
  let q := 1 - δ
  let r (seen : Bool) (n : ℕ) := raw k δ (base k v₀ seen) n
  let p (seen : Bool) (n : ℕ) := accept k δ (base k v₀ seen) n
  have hnum (n : ℕ) : 0 < δ * q ^ n := mul_pos hδ (pow_pos (sub_pos.mpr hδ₁) n)
  have hhit (seen : Bool) (n : ℕ) : 0 < k.hit (r seen n) :=
    (hnum n).trans_le (hbound seen n)
  have hsel (seen : Bool) (n : ℕ) : selected k (p seen n) (r seen n) =
      (δ * q ^ n) • k.atom := by
    change (δ * q ^ n / k.hit (r seen n) * k.hit (r seen n)) • k.atom = _
    rw [div_mul_cancel₀ _ (hhit seen n).ne']
  have htrue (seen : Bool) (n : ℕ) : branch k (p seen n) (r seen n) true =
      (δ * q ^ n) • restart k := by
    rw [branch, hsel, map_smul, restart]
  have hfalse (seen : Bool) (n : ℕ) : branch k (p seen n) (r seen n) false =
      r seen (n + 1) := by
    rw [branch, hsel]
    rfl
  have hr (seen : Bool) : ∀ n, 0 ≤ r seen n := by
    intro n
    induction n with
    | zero =>
      cases seen
      · exact hv
      · exact k.advance_nonneg _ k.atom_nonneg
    | succ n ih =>
      exact k.advance_nonneg _ (k.remove_nonneg _ _ ih (hnum n).le (hbound seen n))
  have hmass (seen : Bool) : ∀ n, k.total (r seen n) = q ^ n := by
    intro n
    induction n with
    | zero =>
      cases seen
      · simpa [r, raw, base] using htotal
      · simp [r, raw, base, restart, k.total_advance, k.total_atom]
    | succ n ih =>
      change k.total (k.advance (r seen n - (δ * q ^ n) • k.atom)) = q ^ (n + 1)
      rw [k.total_advance, map_sub, map_smul, smul_eq_mul, k.total_atom, mul_one, ih, pow_succ]
      change q ^ n - δ * q ^ n = q ^ n * (1 - δ)
      ring
  have hword (w : List Bool) : ∀ (a : ℝ) (seen : Bool) (n : ℕ),
      k.total (observe k δ v₀ (a • r seen n) seen n w) = a * q ^ n * coinWord δ w := by
    induction w with
    | nil =>
      intro a seen n
      simp [observe, coinWord, hmass, map_smul, smul_eq_mul]
    | cons b w ih =>
      intro a seen n
      cases b with
      | false =>
        change k.total (observe k δ v₀ (branch k (p seen n) (a • r seen n) false)
          seen (n + 1) w) = _
        rw [branch_smul, hfalse, ih, coinWord, pow_succ]
        change a * (q ^ n * q) * coinWord δ w = a * q ^ n * (q * coinWord δ w)
        ring
      | true =>
        change k.total (observe k δ v₀ (branch k (p seen n) (a • r seen n) true)
          true 0 w) = _
        rw [branch_smul, htrue, smul_smul, show restart k = r true 0 from rfl, ih, coinWord,
          pow_zero, mul_one]
        ring
  refine ⟨δ, hδ, hδ₁, ?_, ?_⟩
  · intro seen n
    change 0 < p seen n ∧ p seen n ≤ 1 ∧ 0 ≤ r seen n ∧
      0 ≤ branch k (p seen n) (r seen n) false ∧ 0 ≤ branch k (p seen n) (r seen n) true ∧
      branch k (p seen n) (r seen n) false + branch k (p seen n) (r seen n) true =
        k.advance (r seen n)
    refine ⟨div_pos (hnum n) (hhit seen n), ?_, hr seen n, ?_, ?_, ?_⟩
    · exact (div_le_iff₀ (hhit seen n)).2 (by simpa using hbound seen n)
    · rw [hfalse]
      exact hr seen (n + 1)
    · rw [htrue, restart, ← map_smul]
      exact k.advance_nonneg _ (k.smul_nonneg_atom _ (hnum n).le)
    · simp only [branch, ← map_add, sub_add_cancel]
  · intro w
    have hstart : r false 0 = v₀ := by simp [r, raw, base]
    simpa only [one_smul, hstart, pow_zero, mul_one, one_mul] using hword w 1 false 0

end Kernel

private theorem geometric_weight_sum (δ : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, δ * (1 - δ) ^ (n - (j + 1))) = 1 - (1 - δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, zero_add, Nat.add_sub_cancel]
    rw [ih, pow_succ]
    ring

private theorem available_eq (δ : ℝ) (u d : ℕ → ℝ) (n : ℕ) :
    available δ u d n = (1 - δ) ^ n * d n -
      ∑ j ∈ Finset.range n, δ * (1 - δ) ^ (n - (j + 1)) * (u j - d n) := by
  simp only [available, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, geometric_weight_sum]
  ring

/- The loss relative to `(1 - δ)^n * d n` has a summable geometric bound after
division by `(1 - δ)^n`, uniformly for small `δ`. -/
private theorem uniform_available (u : ℕ → ℝ) {m B ρ : ℝ} (hm : 0 < m)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ d : ℕ → ℝ,
      (∀ n, m ≤ d n) →
      (∀ n j : ℕ, j < n → u j - d n ≤ B * ρ ^ (j + 1)) →
      ∀ n, δ * (1 - δ) ^ n ≤ available δ u d n := by
  let q₀ := (1 + ρ) / 2
  have hq₀ : 0 < q₀ := by dsimp [q₀]; linarith
  have hρq₀ : ρ < q₀ := by dsimp [q₀]; linarith
  have hq₀₁ : q₀ < 1 := by dsimp [q₀]; linarith
  let r := ρ / q₀
  have hr : 0 ≤ r := div_nonneg hρ hq₀.le
  have hr₁ : r < 1 := (div_lt_iff₀ hq₀).2 (by simpa using hρq₀)
  let C := (1 - r)⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (sub_nonneg.mpr hr₁.le)
  have hscale : 0 < 1 + B * C :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hB hC)
  let δ := min (1 - q₀) (m / (1 + B * C))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hq₀₁) (div_pos hm hscale)
  have hδq : δ ≤ 1 - q₀ := min_le_left _ _
  let q := 1 - δ
  have hq : q₀ ≤ q := by dsimp only [q]; linarith
  have hqpos : 0 < q := hq₀.trans_le hq
  have hδ₁ : δ < 1 := sub_pos.mp hqpos
  have hδm : δ * (1 + B * C) ≤ m := (le_div_iff₀ hscale).1 (min_le_right _ _)
  have hρqr : ρ ≤ q * r := by
    calc
      ρ = q₀ * r := by
        dsimp only [r]
        rw [mul_comm, div_mul_cancel₀ _ hq₀.ne']
      _ ≤ q * r := mul_le_mul_of_nonneg_right hq hr
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro d hd hdu n
  have hgeom : (∑ j ∈ Finset.range n, r ^ (j + 1)) ≤ C := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, r ^ j :=
        Finset.sum_le_sum fun j _ => pow_le_pow_of_le_one hr hr₁.le (Nat.le_succ j)
      _ ≤ ∑' j : ℕ, r ^ j :=
        (summable_geometric_of_lt_one hr hr₁).sum_le_tsum _ (fun j _ => pow_nonneg hr j)
      _ = C := tsum_geometric_of_lt_one hr hr₁
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      δ * q ^ (n - (j + 1)) * (u j - d n) ≤ (δ * B * q ^ n) * r ^ (j + 1) := by
    have hpow : q ^ (n - (j + 1)) * ρ ^ (j + 1) ≤ q ^ n * r ^ (j + 1) := by
      calc
        _ ≤ q ^ (n - (j + 1)) * (q * r) ^ (j + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρqr _) (pow_nonneg hqpos.le _)
        _ = _ := by
          rw [mul_pow, ← mul_assoc, ← pow_add,
            Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.mem_range.mp hj))]
    calc
      _ ≤ δ * q ^ (n - (j + 1)) * (B * ρ ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left (hdu n j (Finset.mem_range.mp hj))
          (mul_nonneg hδ.le (pow_nonneg hqpos.le _))
      _ = δ * B * (q ^ (n - (j + 1)) * ρ ^ (j + 1)) := by ring
      _ ≤ δ * B * (q ^ n * r ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hδ.le hB)
      _ = _ := by ring
  have hsum : (∑ j ∈ Finset.range n, δ * q ^ (n - (j + 1)) * (u j - d n)) ≤
      δ * B * q ^ n * C := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, (δ * B * q ^ n) * r ^ (j + 1) :=
        Finset.sum_le_sum hterm
      _ = (δ * B * q ^ n) * ∑ j ∈ Finset.range n, r ^ (j + 1) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeom
        (mul_nonneg (mul_nonneg hδ.le hB) (pow_nonneg hqpos.le _))
  have hδd : δ ≤ d n - δ * B * C := by linarith only [hδm, hd n]
  calc
    δ * (1 - δ) ^ n = q ^ n * δ := mul_comm _ _
    _ ≤ q ^ n * (d n - δ * B * C) := mul_le_mul_of_nonneg_left hδd (pow_nonneg hqpos.le _)
    _ = q ^ n * d n - δ * B * q ^ n * C := by ring
    _ ≤ available δ u d n := by
      rw [available_eq]
      exact sub_le_sub_left hsum _

private theorem countdown_thinning (gap : ℕ → ℝ) (hg : Summable gap)
    (hn : ∀ i, 0 ≤ gap i) (hs : (∑' i, gap i) = 1) (hu : 0 < gap 0)
    (hTail : Summable (gapTail gap)) :
    let k := countdownKernel gap hg hn hs
    HasExponentialReturn k (density gap) → BernoulliThinning k (equilibrium gap hTail) := by
  let k := countdownKernel gap hg hn hs
  let v := equilibrium gap hTail
  let c := density gap
  let u := hits k (restart k)
  change HasExponentialReturn k c → BernoulliThinning k v
  intro hexp
  have heq : 0 < c ∧ 0 ≤ v ∧ k.total v = 1 ∧ k.advance v = v ∧ k.hit v = c :=
    equilibrium_facts gap hg hn hs hTail
  obtain ⟨hc, hv, htot, hstationary, hhit⟩ := heq
  have hvhit (n : ℕ) : hits k v n = c := by
    rw [hits, Function.iterate_fixed hstationary, hhit]
  obtain ⟨K, ρ, hK, hρ, hρ₁, hb'⟩ := hexp
  have hb (n : ℕ) : |u n - c| ≤ K * ρ ^ (n + 1) := hb' n
  have hup : ∀ n, 0 < u n := restart_hits_pos gap hg hn hs hu
  obtain ⟨m, hm, hmc, hmu⟩ := uniform_hit_lower_bound hc hup hρ hρ₁ hb
  have hB : 0 ≤ 2 * K := mul_nonneg (by norm_num) hK
  obtain ⟨δ, hδ, hδ₁, havailable⟩ := uniform_available u hm hB hρ hρ₁
  refine thinning_of_lower_bound k v hv htot δ hδ hδ₁ ?_
  intro seen n
  rw [hit_raw]
  change δ * (1 - δ) ^ n ≤ available δ u (hits k (base k v seen)) n
  cases seen with
  | false =>
    have hbase : hits k (base k v false) = fun _ => c := by
      simpa [base] using (funext hvhit : hits k v = fun _ => c)
    rw [hbase]
    apply havailable _ (fun _ => hmc) (fun _ j _ => ?_) n
    have h := mul_nonneg hK (pow_nonneg hρ (j + 1))
    linarith only [le_abs_self (u j - c), hb j, h]
  | true =>
    change δ * (1 - δ) ^ n ≤ available δ u u n
    apply havailable u hmu (fun i j hji => ?_) n
    have hp : ρ ^ (i + 1) ≤ ρ ^ (j + 1) :=
      pow_le_pow_of_le_one hρ hρ₁.le (Nat.succ_le_succ hji.le)
    have hKn := mul_le_mul_of_nonneg_left hp hK
    linarith only [le_abs_self (u j - c), neg_abs_le (u i - c), hb j, hb i, hKn]

end MO65931Proof

theorem OMA.solution : type_of% @OMA.S_mo_65931.main :=
  ⟨MO65931Proof.countdown_thinning, MO65931Proof.runs_normalization,
    MO65931Proof.isolated_obstruction⟩
