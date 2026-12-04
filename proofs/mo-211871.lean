import OMAStatements.S_mo_211871

open OMA.S_mo_211871
open MeasureTheory Filter Topology

namespace OMA.Mo211871

noncomputable abbrev counting : Measure Bool := Measure.count

noncomputable abbrev Space := Lp ℝ 1 counting

noncomputable def ofFun (u : Bool → ℝ) : Space :=
  MemLp.toLp u (memLp_one_iff_integrable.mpr Integrable.of_finite)

lemma ofFun_apply (u : Bool → ℝ) (b : Bool) : ofFun u b = u b := by
  exact Measure.ae_count_iff.mp (MemLp.coeFn_toLp _) b

noncomputable def swap : Space →ₗ[ℝ] Space where
  toFun f := ofFun (fun b => f (!b))
  map_add' f g := by
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro b
    change ofFun (fun t => (f + g) (!t)) b =
      (ofFun (fun t => f (!t)) + ofFun (fun t => g (!t))) b
    rw [ofFun_apply, Measure.ae_count_iff.mp (Lp.coeFn_add _ _) b]
    rw [Measure.ae_count_iff.mp (Lp.coeFn_add f g) (!b)]
    simp only [Pi.add_apply, ofFun_apply]
  map_smul' c f := by
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro b
    change ofFun (fun t => (c • f) (!t)) b =
      (c • ofFun (fun t => f (!t))) b
    rw [ofFun_apply, Measure.ae_count_iff.mp (Lp.coeFn_smul c _) b]
    rw [Measure.ae_count_iff.mp (Lp.coeFn_smul c f) (!b)]
    simp only [Pi.smul_apply, ofFun_apply]

lemma swap_apply (f : Space) (b : Bool) : swap f b = f (!b) :=
  ofFun_apply _ _

lemma nonneg_iff (f : Space) : 0 ≤ f ↔ ∀ b, 0 ≤ f b := by
  rw [← Lp.coeFn_le]
  change (∀ᵐ b ∂counting, (0 : Space) b ≤ f b) ↔ _
  rw [Measure.ae_count_iff]
  have hz := Measure.ae_count_iff.mp (Lp.coeFn_zero ℝ 1 counting)
  constructor
  · intro h b
    simpa only [Pi.zero_apply, hz b] using h b
  · intro h b
    simpa only [Pi.zero_apply, hz b] using h b

lemma norm_eq (f : Space) : ‖f‖ = ‖f true‖ + ‖f false‖ := by
  rw [L1.norm_eq_integral_norm, integral_count, Fintype.sum_bool]

lemma swap_norm (f : Space) : ‖swap f‖ = ‖f‖ := by
  simp only [norm_eq, swap_apply, Bool.not_true, Bool.not_false]
  exact add_comm _ _

noncomputable def density : Space := ofFun (fun _ => 1 / 2)

noncomputable def mass : Space := ofFun (fun b => if b then 1 else 0)

lemma density_apply (b : Bool) : density b = 1 / 2 := ofFun_apply _ _

lemma mass_apply (b : Bool) : mass b = if b then 1 else 0 := ofFun_apply _ _

lemma swap_density : swap density = density := by
  apply Lp.ext
  apply Measure.ae_count_iff.mpr
  intro b
  rw [swap_apply, density_apply, density_apply]

lemma swap_ergodic (h : Lp ℝ ⊤ counting)
    (hh : ∀ f : Space, ∫ b, swap f b * h b ∂counting = ∫ b, f b * h b ∂counting) :
    ∃ c : ℝ, h =ᵐ[counting] fun _ => c := by
  have he := hh mass
  simp only [integral_count, Fintype.sum_bool, swap_apply, mass_apply, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, if_false, if_true, zero_mul, one_mul, zero_add,
    add_zero] at he
  refine ⟨h true, Measure.ae_count_iff.mpr ?_⟩
  intro b
  cases b
  · exact he
  · rfl

lemma distance_constant (n : ℕ) : ‖(swap ^ n) mass - density‖ = ‖mass - density‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change ‖swap ((swap ^ n) mass) - density‖ = _
    rw [← swap_density, ← map_sub, swap_norm, swap_density]
    exact ih

end OMA.Mo211871

open OMA.Mo211871

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211871.main) := by
  intro h
  have ht := h Bool counting swap
    (fun f hf => (nonneg_iff _).mpr (fun b => by
      rw [swap_apply]
      exact (nonneg_iff _).mp hf (!b)))
    (fun f _ => swap_norm f)
    swap_ergodic
    density
    ((nonneg_iff _).mpr (fun b => by rw [density_apply]; norm_num))
    (by rw [norm_eq, density_apply, density_apply]; norm_num)
    swap_density
    mass
    ((nonneg_iff _).mpr (fun b => by cases b <;> simp [mass_apply]))
    (by rw [norm_eq, mass_apply, mass_apply]; norm_num)
  simp only [distance_constant] at ht
  have hz := tendsto_const_nhds_iff.mp ht
  have he := norm_eq_zero.mp hz
  have hab := sub_eq_zero.mp he
  have htrue := congrArg (fun u : Space => u true) hab
  change mass true = density true at htrue
  rw [mass_apply, density_apply] at htrue
  norm_num at htrue
