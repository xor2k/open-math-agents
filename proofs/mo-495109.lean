import OMAStatements.S_mo_495109

/-!
# One-sided fluctuations on an odometer

Repeat each periodic word and replace one initial block by minus signs. At stage `k`
its period is `Pₖ` and its mean is `1 / (k + 1)`. The limit observable has mean zero.
For a time window between successive cutoffs, the word at the corresponding stage
has a uniformly large positive sum. The Haar measure of windows meeting any later
replacement interval tends to zero.
-/

namespace OMA.Mo495109

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal Classical Function

noncomputable section

/-- The periods grow by a fourth power at each stage. The initial interval replaced
by minus signs occupies the reciprocal square of the new radix. -/
private def period : ℕ → ℕ
  | 0 => 1
  | k + 1 => period k * (k + 2)^4

private def width (k : ℕ) : ℕ := period k * (k + 2)^2

private lemma period_pos (k : ℕ) : 0 < period k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos ih (by positivity)

private lemma period_dvd (k : ℕ) : period k ∣ period (k + 1) :=
  dvd_mul_right _ _

private lemma width_le (k : ℕ) : width k ≤ period (k + 1) := by
  change period k * (k + 2)^2 ≤ period k * (k + 2)^4
  apply Nat.mul_le_mul_left
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
  exact Nat.le_mul_of_pos_right _ (by positivity)

private def word : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, r => if r % period (k + 1) < width k then -1 else word k r

private lemma word_sign (k r : ℕ) : word k r = 1 ∨ word k r = -1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [word]
    split
    · exact Or.inr rfl
    · exact ih

private lemma word_le (k r : ℕ) : word (k + 1) r ≤ word k r := by
  rw [word]
  split
  · rcases word_sign k r with h | h <;> norm_num [h]
  · rfl

private lemma word_periodic (k : ℕ) : Function.Periodic (word k) (period k) := by
  induction k with
  | zero => intro r; rfl
  | succ k ih =>
    intro r
    obtain ⟨q, hq⟩ := period_dvd k
    have h := ih.nat_mul q r
    have hr : word k (r + period (k + 1)) = word k r := by
      change word k (r + q * period k) = word k r at h
      rw [hq, mul_comm (period k) q]
      exact h
    simp only [word, Nat.add_mod_right, hr]

private lemma word_mod (k r : ℕ) : word k (r % period k) = word k r :=
  (word_periodic k).map_mod_nat r

private def block (w : ℕ → ℝ) (b n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, w (b + i)

private lemma block_add (w : ℕ → ℝ) (b n m : ℕ) :
    block w b (n + m) = block w b n + block w (b + n) m := by
  simp [block, Finset.sum_range_add, Nat.add_assoc]

private lemma block_period {w : ℕ → ℝ} {p : ℕ} (hw : Function.Periodic w p) (b : ℕ) :
    block w b p = block w 0 p := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have h₁ := block_add w b 1 p
    have h₂ := block_add w b p 1
    rw [Nat.add_comm 1 p, h₂] at h₁
    simp [block, hw b] at h₁
    unfold block at ih ⊢
    linarith

private lemma block_period_mul {w : ℕ → ℝ} {p : ℕ} (hw : Function.Periodic w p)
    (b q : ℕ) : block w b (p * q) = (q : ℝ) * block w 0 p := by
  induction q with
  | zero => simp [block]
  | succ q ih =>
    rw [Nat.mul_succ, block_add, ih, block_period hw (b + p * q), Nat.cast_succ]
    ring

private lemma block_lower {w : ℕ → ℝ} (hw : ∀ r, -1 ≤ w r) (b n : ℕ) :
    -(n : ℝ) ≤ block w b n := by
  unfold block
  simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => hw (b + i))

private lemma block_word_period (k : ℕ) :
    block (word k) 0 (period k) = (period k : ℝ) / (k + 1) := by
  induction k with
  | zero => norm_num [block, period, word]
  | succ k ih =>
    have hw := width_le k
    let q := (k + 2)^4 - (k + 2)^2
    have hq : period (k + 1) - width k = period k * q := by
      rw [period, width, Nat.mul_sub]
    have hp : (period (k + 1) : ℝ) = (period k : ℝ) * ((k : ℝ) + 2)^4 := by
      simp [period]
    have hL : (width k : ℝ) = (period k : ℝ) * ((k : ℝ) + 2)^2 := by
      simp [width]
    have hq' : (q : ℝ) = ((k : ℝ) + 2)^4 - ((k : ℝ) + 2)^2 := by
      dsimp [q]
      rw [Nat.cast_sub (by
        have h : (k + 2)^2 ≤ (k + 2)^4 := by
          rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
          exact Nat.le_mul_of_pos_right _ (by positivity)
        exact h)]
      push_cast
      rfl
    have hfirst : block (word (k + 1)) 0 (width k) = -(width k : ℝ) := by
      unfold block
      rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℝ))]
      · simp
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [zero_add, word, Nat.mod_eq_of_lt (hi'.trans_le hw), if_pos hi']
    have hlast : block (word (k + 1)) (width k) (period (k + 1) - width k) =
        block (word k) (width k) (period (k + 1) - width k) := by
      unfold block
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [word, Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
    change block (word (k + 1)) 0 (period (k + 1)) = (period (k + 1) : ℝ) / (↑(k + 1 : ℕ) + 1)
    calc
      _ = -(width k : ℝ) + (q : ℝ) * block (word k) 0 (period k) := by
        conv_lhs => rw [← Nat.add_sub_of_le hw, block_add, zero_add, hfirst, hlast, hq,
          block_period_mul (word_periodic k)]
      _ = _ := by
        rw [ih, hL, hp, hq']
        push_cast
        have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
        have h₂ : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
        field_simp
        ring

private lemma word_lower (k r : ℕ) : -1 ≤ word k r := by
  rcases word_sign k r with h | h <;> norm_num [h]

private lemma block_div_mod {w : ℕ → ℝ} {p : ℕ} (hw : Function.Periodic w p)
    (b n : ℕ) : block w b n =
      (↑(n / p) : ℝ) * block w 0 p + block w (b + p * (n / p)) (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, block_add, block_period_mul hw]

private lemma natCast_div_add_mod (n p : ℕ) :
    (p : ℝ) * (↑(n / p) : ℝ) + (↑(n % p) : ℝ) = n := by
  exact_mod_cast Nat.div_add_mod n p

private lemma block_word_coarse (k b n : ℕ) :
    (n : ℝ) / (k + 1) - 2 * period k ≤ block (word k) b n := by
  have hr : (↑(n % period k) : ℝ) ≤ period k := by
    exact_mod_cast (Nat.mod_lt n (period_pos k)).le
  have hb := block_lower (word_lower k) (b + period k * (n / period k)) (n % period k)
  have hk : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hd : (↑(n % period k) : ℝ) / (k + 1) ≤ ↑(n % period k) :=
    div_le_self (by positivity) hk
  rw [block_div_mod (word_periodic k), block_word_period, ← mul_div_assoc,
    mul_comm (↑(n / period k) : ℝ) (period k : ℝ)]
  conv_lhs => rw [← natCast_div_add_mod n (period k), add_div]
  linarith

private lemma period_cast (k : ℕ) :
    (period (k + 1) : ℝ) = (period k : ℝ) * ((k : ℝ) + 2)^4 := by simp [period]

private lemma width_cast (k : ℕ) :
    (width k : ℝ) = (period k : ℝ) * ((k : ℝ) + 2)^2 := by simp [width]

private lemma block_word_loss (k b r : ℕ) (hr : r ≤ period (k + 1)) :
    block (word k) b r - block (word (k + 1)) b r ≤ 2 * width k := by
  have hfull : block (word k) b (period (k + 1)) = (period (k + 1) : ℝ) / (k + 1) := by
    obtain ⟨q, hq⟩ := period_dvd k
    rw [hq, block_period_mul (word_periodic k), block_word_period]
    push_cast
    ring
  have hlast : block (word (k + 1)) b (period (k + 1)) = (period (k + 1) : ℝ) / (k + 2) := by
    rw [block_period (word_periodic (k + 1)), block_word_period]
    push_cast
    ring
  have hsum :
      block (word k) b r - block (word (k + 1)) b r ≤
        block (word k) b (period (k + 1)) - block (word (k + 1)) b (period (k + 1)) := by
    unfold block
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
      (fun i _ _ => sub_nonneg.mpr (word_le k (b + i)))
  have hratio : ((k : ℝ) + 2) / (k + 1) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    _ ≤ _ := hsum
    _ = (width k : ℝ) * (((k : ℝ) + 2) / (k + 1)) := by
      rw [hfull, hlast, period_cast, width_cast]
      have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ 2 * width k := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)

/-- The incomplete period can lose at most the total mass removed at that stage. -/
private lemma block_word_sharp (k b n : ℕ) :
    (n : ℝ) / (k + 2) - 4 * width k ≤ block (word (k + 1)) b n := by
  let p := period (k + 1)
  let r := n % p
  let c := b + p * (n / p)
  have h₁ : (r : ℝ) / (k + 1) - 2 * period k ≤ block (word k) c r := block_word_coarse k c r
  have h₂ := block_word_loss k c r (Nat.mod_lt n (period_pos (k + 1))).le
  have h₃ : (r : ℝ) / (k + 2) ≤ (r : ℝ) / (k + 1) := by
    gcongr
    linarith
  have hpw : (period k : ℝ) ≤ width k := by
    rw [width_cast]
    have h : (1 : ℝ) ≤ ((k : ℝ) + 2)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    conv_lhs => rw [← mul_one (period k : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [block_div_mod (word_periodic (k + 1)), block_word_period]
  change _ ≤ (↑(n / p) : ℝ) * ((p : ℝ) / (↑(k + 1 : ℕ) + 1)) + block (word (k + 1)) c r
  have hcast : (↑(k + 1 : ℕ) : ℝ) + 1 = k + 2 := by push_cast; ring
  rw [hcast, ← mul_div_assoc, mul_comm (↑(n / p) : ℝ) (p : ℝ)]
  conv_lhs => rw [← natCast_div_add_mod n p, add_div]
  linarith

/-- The compact group generated by the diagonal element in the product of the
finite cyclic groups. -/
private abbrev Ambient := (k : ℕ) → ZMod (period k)

private def diagonal : Ambient := fun _ => 1

private abbrev odometer := (AddSubgroup.zmultiples diagonal).topologicalClosure

private abbrev Ω := ↥odometer

private instance (k : ℕ) : NeZero (period k) := ⟨(period_pos k).ne'⟩

private instance : SecondCountableTopology Ω := by
  let _ : SecondCountableTopology Ambient :=
    inferInstanceAs (SecondCountableTopology ((k : ℕ) → ZMod (period k)))
  exact Subtype.secondCountableTopology (odometer : Set Ambient)

private instance : CompactSpace Ω :=
  isCompact_iff_compactSpace.mp
    (AddSubgroup.isClosed_topologicalClosure (AddSubgroup.zmultiples diagonal)).isCompact

local instance odometerMeasurableSpace : MeasurableSpace Ω := borel Ω
local instance : BorelSpace Ω := ⟨rfl⟩

private def generator : Ω :=
  ⟨diagonal, AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)⟩

private lemma dense_generator : DenseRange (fun z : ℤ => z • generator) := by
  intro x
  rw [closure_subtype]
  have heq : Subtype.val '' range (fun z : ℤ => z • generator) =
      (AddSubgroup.zmultiples diagonal : Set Ambient) := by
    ext y
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    simp [generator]
  rw [heq, ← AddSubgroup.topologicalClosure_coe]
  exact x.property

private abbrev μ : Measure Ω := Measure.addHaarMeasure (⊤ : PositiveCompacts Ω)

private instance probability_μ : IsProbabilityMeasure μ :=
  ⟨by simpa only [PositiveCompacts.coe_top] using
    (Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts Ω)))⟩

private def shift (x : Ω) : Ω := generator + x

private lemma ergodic_shift : Ergodic shift μ :=
  ergodic_add_left_of_denseRange_zsmul dense_generator μ

private def coord (k : ℕ) (x : Ω) : ZMod (period k) := x.val k

private lemma continuous_coord (k : ℕ) : Continuous (coord k) :=
  (continuous_apply k).comp continuous_subtype_val

private def residue (k : ℕ) (x : Ω) : ℕ := (coord k x).val

private lemma residue_lt (k : ℕ) (x : Ω) : residue k x < period k := ZMod.val_lt _

private lemma continuous_residue (k : ℕ) : Continuous (residue k) :=
  (continuous_of_discreteTopology : Continuous (ZMod.val : ZMod (period k) → ℕ)).comp
    (continuous_coord k)

private lemma coord_zsmul (k : ℕ) (z : ℤ) : coord k (z • generator) = z := by
  change z • (1 : ZMod (period k)) = _
  simp

private lemma coord_nsmul (k : ℕ) (n : ℕ) : coord k (n • generator) = n := by
  change n • (1 : ZMod (period k)) = _
  simp

private lemma residue_compat (k : ℕ) (x : Ω) :
    residue (k + 1) x % period k = residue k x := by
  let h := ZMod.castHom (period_dvd k) (ZMod (period k))
  have hc : Continuous (fun x => h (coord (k + 1) x)) :=
    (continuous_of_discreteTopology : Continuous h).comp (continuous_coord (k + 1))
  have he : (fun x => h (coord (k + 1) x)) = coord k := by
    apply dense_generator.equalizer hc (continuous_coord k)
    funext z
    simp only [Function.comp_apply, coord_zsmul, map_intCast]
  have hx : h (coord (k + 1) x) = coord k x := congr_fun he x
  rw [← ZMod.natCast_zmod_val (coord (k + 1) x), map_natCast] at hx
  simpa only [ZMod.val_natCast, residue] using congr_arg ZMod.val hx

private lemma shift_iterate (i : ℕ) (x : Ω) : shift^[i] x = i • generator + x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, shift, succ_nsmul]
    abel

private lemma residue_iterate (k i : ℕ) (x : Ω) :
    residue k (shift^[i] x) = (residue k x + i) % period k := by
  rw [shift_iterate]
  change (coord k (i • generator) + coord k x).val = _
  rw [coord_nsmul, add_comm, ← ZMod.natCast_zmod_val (coord k x), ← Nat.cast_add,
    ZMod.val_natCast]
  rfl

private def approx (k : ℕ) (x : Ω) : ℝ := word k (residue k x)

private def rare (k : ℕ) : Set Ω := {x | residue (k + 1) x < width k}

private lemma rare_measurable (k : ℕ) : MeasurableSet (rare k) :=
  (continuous_residue (k + 1)).measurable (measurableSet_Iio : MeasurableSet (Iio (width k)))

private lemma approx_succ (k : ℕ) (x : Ω) :
    approx (k + 1) x = if x ∈ rare k then -1 else approx k x := by
  have h := word_mod k (residue (k + 1) x)
  rw [residue_compat] at h
  by_cases hx : x ∈ rare k
  · have hx' : residue (k + 1) x < width k := hx
    simp [approx, word, Nat.mod_eq_of_lt (residue_lt _ _), hx, hx']
  · have hx' : ¬ residue (k + 1) x < width k := hx
    simp [approx, word, Nat.mod_eq_of_lt (residue_lt _ _), hx, hx', ← h]

private lemma measurable_approx (k : ℕ) : Measurable (approx k) :=
  ((continuous_of_discreteTopology : Continuous (word k)).comp (continuous_residue k)).measurable

private lemma approx_orbit (k b n : ℕ) (x : Ω) :
    (∑ i ∈ Finset.range n, approx k (shift^[b + i] x)) = block (word k) (residue k x + b) n := by
  simp [approx, block, residue_iterate, word_mod, Nat.add_assoc]

/-- A point carries a minus sign as soon as it belongs to a replaced interval. -/
private def observable (x : Ω) : ℝ :=
  if x ∈ ⋃ k, rare k then -1 else 1

private lemma measurable_observable : Measurable observable :=
  Measurable.ite (MeasurableSet.iUnion rare_measurable) measurable_const measurable_const

private lemma observable_sign (x : Ω) : observable x = 1 ∨ observable x = -1 := by
  unfold observable
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma approx_prefix (k : ℕ) (x : Ω) :
    approx k x = if ∃ j < k, x ∈ rare j then -1 else 1 := by
  induction k with
  | zero => simp [approx, word]
  | succ k ih =>
    rw [approx_succ, ih]
    by_cases hk : x ∈ rare k
    · rw [if_pos hk, if_pos ⟨k, Nat.lt_succ_self k, hk⟩]
    · rw [if_neg hk]
      congr 1
      apply propext
      constructor
      · rintro ⟨j, hj, hx⟩
        exact ⟨j, by omega, hx⟩
      · rintro ⟨j, hj, hx⟩
        refine ⟨j, ?_, hx⟩
        have : j ≠ k := fun e => hk (e ▸ hx)
        omega

private lemma approx_agrees (k : ℕ) (x : Ω) (h : ∀ j, k ≤ j → x ∉ rare j) :
    approx k x = observable x := by
  rw [approx_prefix, observable, mem_iUnion]
  congr 1
  apply propext
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, lt_of_not_ge (fun hjk => h j hjk hj), hj⟩

private lemma approx_tendsto (x : Ω) :
    Tendsto (fun k => approx k x) atTop (𝓝 (observable x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ ⋃ k, rare k
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    refine eventually_atTop.2 ⟨j + 1, fun k hk => ?_⟩
    have he : ∃ t < k, x ∈ rare t := ⟨j, by omega, hj⟩
    simp [approx_prefix, observable, hx, he]
  · exact Eventually.of_forall fun k =>
      (approx_agrees k x fun j _ hj => hx (mem_iUnion.mpr ⟨j, hj⟩)).symm

private lemma approx_norm (k : ℕ) (x : Ω) : ‖approx k x‖ = 1 := by
  rcases word_sign k (residue k x) with h | h <;> simp [approx, h]

private lemma integral_approx (k : ℕ) : ∫ x, approx k x ∂μ = 1 / (k + 1) := by
  have hi : Integrable (approx k) μ :=
    (integrable_const (1 : ℝ)).mono' (measurable_approx k).aestronglyMeasurable
      (Eventually.of_forall fun x => (approx_norm k x).le)
  have h₁ : ∀ i : ℕ, Integrable (fun x => approx k (shift^[i] x)) μ := by
    intro i
    simpa only [shift_iterate] using hi.comp_add_left (i • generator)
  have h₂ : ∀ x : Ω, (∑ i ∈ Finset.range (period k), approx k (shift^[i] x)) =
      (period k : ℝ) / (k + 1) := by
    intro x
    simpa [block_period (word_periodic k), block_word_period] using approx_orbit k 0 (period k) x
  have h₃ : (∫ x, ∑ i ∈ Finset.range (period k), approx k (shift^[i] x) ∂μ) =
      (period k : ℝ) * (∫ x, approx k x ∂μ) := by
    rw [integral_finsetSum _ (fun i _ => h₁ i)]
    simp only [shift_iterate, integral_add_left_eq_self, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [integral_congr_ae (Eventually.of_forall h₂), integral_const] at h₃
  simp only [probReal_univ, one_smul] at h₃
  have hpos : (period k : ℝ) ≠ 0 := by exact_mod_cast (period_pos k).ne'
  apply mul_left_cancel₀ hpos
  rw [← h₃, div_eq_mul_inv, one_div]

private lemma integral_observable : ∫ x, observable x ∂μ = 0 := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (fun k => (measurable_approx k).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun x => (approx_norm k x).le)
    (Eventually.of_forall approx_tendsto)
  simp only [integral_approx] at h
  exact tendsto_nhds_unique h tendsto_one_div_add_atTop_nhds_zero_nat

private def cut (k : ℕ) : ℕ := 16 * period k * (k + 2)^3

private lemma cut_cast (k : ℕ) :
    (cut k : ℝ) = 16 * (period k : ℝ) * ((k : ℝ) + 2)^3 := by
  simp [cut]

private lemma cut_ge (k : ℕ) : k ≤ cut k := by
  have h : k + 2 ≤ (k + 2)^3 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h' : (k + 2)^3 ≤ cut k := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (period_pos k))
  omega

private lemma exists_scale (m n : ℕ) (hm : cut m ≤ n) :
    ∃ k, m ≤ k ∧ cut k ≤ n ∧ n < cut (k + 1) := by
  let k := Nat.findGreatest (fun j => cut j ≤ n) n
  have hm' : m ≤ n := (cut_ge m).trans hm
  refine ⟨k, Nat.le_findGreatest (P := fun j => cut j ≤ n) hm' hm,
    Nat.findGreatest_spec (P := fun j => cut j ≤ n) hm' hm, ?_⟩
  by_cases h : k + 1 ≤ n
  · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => cut j ≤ n)
      (Nat.lt_succ_self k) h)
  · exact lt_of_lt_of_le (Nat.lt_of_not_ge h) (cut_ge (k + 1))

private lemma sqrt_lt_block (k b n : ℕ) (hn : cut k ≤ n) :
    Real.sqrt n < block (word (k + 1)) b n := by
  have hk : (0 : ℝ) < k + 2 := by positivity
  have hp : (1 : ℝ) ≤ period k := by exact_mod_cast (period_pos k)
  have hn' : 16 * (period k : ℝ) * ((k : ℝ) + 2)^3 ≤ n := by
    rw [← cut_cast]
    exact_mod_cast hn
  have hw : 8 * (width k : ℝ) ≤ (n : ℝ) / (k + 2) := by
    rw [width_cast, le_div_iff₀ hk]
    nlinarith [show 0 ≤ (period k : ℝ) * ((k : ℝ) + 2)^3 by positivity]
  have hsq : 4 * ((k : ℝ) + 2)^2 < n := by
    have h₁ : 2 ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h₂ : (k : ℝ) + 2 ≤ (period k : ℝ) * ((k : ℝ) + 2) := by
      simpa using mul_le_mul_of_nonneg_right hp hk.le
    have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) (sq_nonneg ((k : ℝ) + 2))
    nlinarith [show 0 < ((k : ℝ) + 2)^2 by positivity]
  have hs : 2 * ((k : ℝ) + 2) < Real.sqrt n := by
    apply (Real.lt_sqrt (by positivity)).2
    nlinarith
  have hr : Real.sqrt n < (n : ℝ) / (2 * (k + 2)) := by
    apply (lt_div_iff₀ (by positivity)).2
    have hspos : 0 < Real.sqrt (n : ℝ) := (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 2)).trans hs
    calc
      Real.sqrt n * (2 * (k + 2)) < Real.sqrt n * Real.sqrt n :=
        mul_lt_mul_of_pos_left hs hspos
      _ = n := by rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hh := block_word_sharp k b n
  rw [div_mul_eq_div_div_swap] at hr
  linarith

private def fiber (k : ℕ) (r : ZMod (period k)) : Set Ω := {x | coord k x = r}

private lemma measurable_fiber (k : ℕ) (r : ZMod (period k)) : MeasurableSet (fiber k r) := by
  have h : IsOpen ({r} : Set (ZMod (period k))) := isOpen_discrete _
  exact (h.preimage (continuous_coord k)).measurableSet

/-- The residue at each period is uniform under Haar probability measure. -/
private lemma measure_fiber (k : ℕ) (r : ZMod (period k)) :
    μ (fiber k r) = 1 / (period k : ℝ≥0∞) := by
  have hc : ∀ s : ZMod (period k), μ (fiber k s) = μ (fiber k 0) := by
    intro s
    let a : Ω := s.val • generator
    have ha : coord k a = s := (coord_nsmul k s.val).trans (ZMod.natCast_zmod_val s)
    have he : (fun x => a + x) ⁻¹' fiber k s = fiber k 0 := by
      ext x
      change coord k a + coord k x = s ↔ coord k x = 0
      rw [ha]
      simp
    rw [← he, (measurePreserving_add_left μ a).measure_preimage (measurable_fiber k s).nullMeasurableSet]
  have hd : Pairwise (Disjoint on fiber k) := by
    intro a b hab
    refine Set.disjoint_left.2 fun x (ha : coord k x = a) (hb : coord k x = b) => ?_
    exact hab (ha.symm.trans hb)
  have hU : (⋃ s, fiber k s) = univ := by
    ext x
    simp [fiber]
  have hsum : (period k : ℝ≥0∞) * μ (fiber k 0) = 1 := by
    have h := measure_iUnion (μ := μ) hd (measurable_fiber k)
    rw [hU, measure_univ, tsum_fintype] at h
    simpa [hc, ZMod.card, nsmul_eq_mul] using h.symm
  rw [hc, ENNReal.eq_div_iff (by exact_mod_cast (period_pos k).ne') (by simp)]
  exact hsum

/-- The starting residues of an orbit segment that hits a replaced interval
lie either in that interval or within `n` positions of the end of the period. -/
private def hits (j n : ℕ) : Set Ω := {x | ∃ i ≤ n, shift^[i] x ∈ rare j}

private lemma measure_hits (j n : ℕ) :
    μ (hits j n) ≤ ENNReal.ofReal (((width j : ℝ) + n) / period (j + 1)) := by
  let p := period (j + 1)
  let A := ⋃ r ∈ Finset.range (width j), fiber (j + 1) (r : ZMod p)
  let B := ⋃ r ∈ Finset.range n, fiber (j + 1) ((p - (r + 1) : ℕ) : ZMod p)
  have hsub : hits j n ⊆ A ∪ B := by
    intro x hx
    obtain ⟨i, hi, hhit⟩ := hx
    change residue (j + 1) (shift^[i] x) < width j at hhit
    rw [residue_iterate] at hhit
    let r := residue (j + 1) x
    have hr : r < p := residue_lt _ _
    change (r + i) % p < width j at hhit
    by_cases h : r + i < p
    · rw [Nat.mod_eq_of_lt h] at hhit
      have hlt : r < width j := by omega
      refine Or.inl (mem_iUnion.2 ⟨r, mem_iUnion.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩)
      exact (ZMod.natCast_zmod_val (coord (j + 1) x)).symm
    · refine Or.inr (mem_iUnion.2 ⟨p - r - 1, mem_iUnion.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩)
      change coord (j + 1) x = ((p - (p - r - 1 + 1) : ℕ) : ZMod p)
      rw [show p - (p - r - 1 + 1) = r by omega]
      exact (ZMod.natCast_zmod_val (coord (j + 1) x)).symm
  have hA : μ A ≤ (width j : ℝ≥0∞) * (1 / (p : ℝ≥0∞)) := by
    simpa [A, p, measure_fiber, nsmul_eq_mul] using
      (measure_biUnion_finset_le (μ := μ) (Finset.range (width j))
        (fun r => fiber (j + 1) (r : ZMod p)))
  have hB : μ B ≤ (n : ℝ≥0∞) * (1 / (p : ℝ≥0∞)) := by
    simpa [B, p, measure_fiber, nsmul_eq_mul] using
      (measure_biUnion_finset_le (μ := μ) (Finset.range n)
        (fun r => fiber (j + 1) ((p - (r + 1) : ℕ) : ZMod p)))
  calc
    μ (hits j n) ≤ μ A + μ B := (measure_mono hsub).trans (measure_union_le A B)
    _ ≤ _ := add_le_add hA hB
    _ = _ := by
      rw [← add_mul, ENNReal.ofReal_div_of_pos (by exact_mod_cast period_pos (j + 1)),
        ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      simp [p, div_eq_mul_inv]

private def budget (n j : ℕ) : ℝ := 1 / (j + 1) + 2 * n / period (j + 1)

private lemma budget_nonneg (n j : ℕ) : 0 ≤ budget n j := by unfold budget; positivity

private lemma hit_fraction_le (j n : ℕ) :
    ((width j : ℝ) + n) / period (j + 1) ≤ budget n j - budget n (j + 1) := by
  have hj₁ : (0 : ℝ) < j + 1 := by positivity
  have hj₂ : (0 : ℝ) < j + 2 := by positivity
  have hp : (0 : ℝ) < period (j + 1) := by exact_mod_cast period_pos (j + 1)
  have hp' : (0 : ℝ) < period j := by exact_mod_cast period_pos j
  have hsmall : (width j : ℝ) / period (j + 1) ≤ 1 / (j + 1) - 1 / (j + 2) := by
    rw [width_cast, period_cast]
    have he : (period j : ℝ) * ((j : ℝ) + 2)^2 / ((period j : ℝ) * ((j : ℝ) + 2)^4) =
        1 / ((j : ℝ) + 2)^2 := by
      field_simp [hp'.ne', hj₂.ne']
    rw [he, div_sub_div _ _ hj₁.ne' hj₂.ne']
    simp only [one_mul, mul_one]
    rw [show (j : ℝ) + 2 - (j + 1) = 1 by ring]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) hj₂.le
  have hdouble : 2 * (period (j + 1) : ℝ) ≤ period (j + 1 + 1) := by
    rw [period_cast (j + 1), mul_comm (2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have h : (2 : ℝ) ≤ (j + 1 : ℕ) + 2 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    calc
      (2 : ℝ) ≤ (2 : ℝ)^4 := by norm_num
      _ ≤ _ := by gcongr
  have hn : 2 * (n : ℝ) / period (j + 1 + 1) ≤ (n : ℝ) / period (j + 1) := by
    calc
      _ ≤ 2 * (n : ℝ) / (2 * period (j + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdouble
      _ = _ := by ring
  unfold budget
  have he : (↑(j + 1 : ℕ) : ℝ) + 1 = j + 2 := by push_cast; ring
  rw [he, add_div, mul_div_assoc (2 : ℝ)]
  linarith only [hsmall, hn]

private lemma measure_tail (k n : ℕ) :
    μ (⋃ t : ℕ, hits (k + t) n) ≤ ENNReal.ofReal (budget n k) := by
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_of_sum_range_le fun N => ?_)
  calc
    _ ≤ ∑ t ∈ Finset.range N, ENNReal.ofReal (budget n (k + t) - budget n (k + (t + 1))) := by
      apply Finset.sum_le_sum
      intro t _
      exact (measure_hits _ _).trans
        (ENNReal.ofReal_le_ofReal (by simpa [Nat.add_assoc] using hit_fraction_le (k + t) n))
    _ = ENNReal.ofReal (budget n k - budget n (k + N)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · rw [Finset.sum_range_sub' (fun t => budget n (k + t)), Nat.add_zero]
      · intro t _
        exact (by positivity : 0 ≤ ((width (k + t) : ℝ) + n) / period (k + t + 1)).trans
          (by simpa [Nat.add_assoc] using hit_fraction_le (k + t) n)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (sub_le_self _ (budget_nonneg n (k + N)))

private lemma budget_at_scale (k n : ℕ) (h : n < cut (k + 1)) :
    budget n (k + 1) ≤ 33 / ((k : ℝ) + 2) := by
  have hn : (n : ℝ) ≤ 16 * (period (k + 1) : ℝ) * ((k : ℝ) + 3)^3 := by
    have h' : (n : ℝ) ≤ (cut (k + 1) : ℝ) := by exact_mod_cast h.le
    calc
      _ ≤ (cut (k + 1) : ℝ) := h'
      _ = _ := by rw [cut_cast]; push_cast; ring
  have hp : (0 : ℝ) < period (k + 1) := by exact_mod_cast period_pos (k + 1)
  have h₁ : (0 : ℝ) < k + 2 := by positivity
  have h₂ : (0 : ℝ) < k + 3 := by positivity
  have hl : 2 * (n : ℝ) / period (k + 1 + 1) ≤ 32 / ((k : ℝ) + 3) := by
    rw [period_cast]
    push_cast
    have he : (k : ℝ) + 1 + 2 = k + 3 := by ring
    rw [he, div_le_div_iff₀ (by positivity) h₂]
    nlinarith [mul_le_mul_of_nonneg_right hn h₂.le]
  have hl' : 32 / ((k : ℝ) + 3) ≤ 32 / (k + 2) := by
    gcongr
    linarith
  unfold budget
  push_cast
  have he : (k : ℝ) + 1 + 1 = k + 2 := by ring
  rw [he]
  linarith [show (33 : ℝ) / (k + 2) = 1 / (k + 2) + 32 / (k + 2) by ring]

private def good (n : ℕ) : Set Ω :=
  {x | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, observable (shift^[i] x)}

private lemma measurable_good (n : ℕ) : MeasurableSet (good n) := by
  have hm := ergodic_shift.toMeasurePreserving.measurable
  exact measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun i _ => measurable_observable.comp (hm.iterate i))

private lemma bad_subset_tail (k n : ℕ) (h : cut k ≤ n) :
    (good n)ᶜ ⊆ ⋃ t : ℕ, hits (k + 1 + t) n := by
  intro x hx
  by_contra ht
  have he (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
      observable (shift^[i] x) = approx (k + 1) (shift^[i] x) := by
    symm
    apply approx_agrees
    intro j hj hhit
    have hle : i ≤ n := (Finset.mem_Icc.mp hi).2
    exact ht (mem_iUnion.mpr ⟨j - (k + 1), by
      rw [Nat.add_sub_of_le hj]
      exact ⟨i, hle, hhit⟩⟩)
  apply hx
  change Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, observable (shift^[i] x)
  rw [Finset.sum_congr rfl he, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, approx_orbit]
  exact sqrt_lt_block k _ n h

private lemma tendsto_good : Tendsto (fun n => μ (good n)) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun _ => ?_⟩
  · have ha' : a.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt ha) ENNReal.one_ne_top).2 ha
    have hlim : Tendsto (fun m : ℕ => 33 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (33 : ℝ)
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 _ (sub_pos.mpr ha'))
    refine eventually_atTop.2 ⟨cut m, fun n hn => ?_⟩
    obtain ⟨k, hk, hkn, hnk⟩ := exists_scale m n hn
    have hbound : μ (good n)ᶜ ≤ ENNReal.ofReal (33 / ((k : ℝ) + 2)) :=
      (measure_mono (bad_subset_tail k n hkn)).trans <|
        (measure_tail (k + 1) n).trans (ENNReal.ofReal_le_ofReal (budget_at_scale k n hnk))
    have hreal : μ.real (good n)ᶜ ≤ 33 / ((k : ℝ) + 2) := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
    have hcompl := measureReal_add_measureReal_compl (μ := μ) (measurable_good n)
    rw [probReal_univ] at hcompl
    have hh : 33 / ((k : ℝ) + 2) < 1 - a.toReal := by
      simpa [Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using
        hm (k + 1) (hk.trans (Nat.le_succ k))
    apply (ENNReal.toReal_lt_toReal (ne_top_of_lt ha) (measure_ne_top μ _)).1
    change a.toReal < μ.real (good n)
    linarith
  · exact (measure_mono (subset_univ _)).trans_lt (by rwa [measure_univ])

end

end OMA.Mo495109

open Filter OMA.Mo495109 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495109.main) := by
  intro h
  exact @h Ω odometerMeasurableSpace μ probability_μ shift observable ergodic_shift measurable_observable
    (Eventually.of_forall observable_sign) integral_observable tendsto_good
