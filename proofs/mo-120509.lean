import OMAStatements.S_mo_120509
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Proof_mo_120509

open MeasureTheory Set
open scoped ENNReal

private noncomputable def mass (n : ℕ) : ℝ := (1 / 2) / 2 / 2 ^ n

private noncomputable def density (i : Bool × ℕ) : ℝ :=
  Real.exp (if i.1 then (2 : ℝ) ^ i.2 else -((2 : ℝ) ^ i.2))

private noncomputable def width (i : Bool × ℕ) : ℝ := mass i.2 / density i

private lemma mass_pos (n : ℕ) : 0 < mass n := by
  unfold mass
  positivity

private lemma density_pos (i : Bool × ℕ) : 0 < density i := Real.exp_pos _

private lemma width_pos (i : Bool × ℕ) : 0 < width i :=
  div_pos (mass_pos _) (density_pos _)

private noncomputable def edge (b : Bool) : ℕ → ℝ
  | 0 => 0
  | n + 1 => edge b n + width (b, n)

private lemma edge_mono (b : Bool) : Monotone (edge b) :=
  monotone_nat_of_le_succ fun n => le_add_of_nonneg_right (width_pos (b, n)).le

private lemma edge_nonneg (b : Bool) (n : ℕ) : 0 ≤ edge b n :=
  edge_mono b (Nat.zero_le n)

/-- The diffuse intervals lie to the left of zero and the concentrated intervals to its right. -/
private def cell : Bool × ℕ → Set ℝ
  | (false, n) => Ico (-edge false (n + 1)) (-edge false n)
  | (true, n) => Ico (edge true n) (edge true (n + 1))

private lemma cell_measurable (i : Bool × ℕ) : MeasurableSet (cell i) := by
  rcases i with ⟨b, n⟩
  cases b <;> exact measurableSet_Ico

private lemma cell_volume (i : Bool × ℕ) : volume (cell i) = ENNReal.ofReal (width i) := by
  rcases i with ⟨b, n⟩
  cases b <;> simp only [cell, Real.volume_Ico, edge] <;> congr 1 <;> ring

private lemma cell_disjoint : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
  rintro ⟨b, m⟩ ⟨c, n⟩ hne
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  cases b <;> cases c <;> change _ ≤ x ∧ x < _ at hx hy
  · have hmn : m ≠ n := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hmn with h | h
    · have hle := edge_mono false (Nat.succ_le_of_lt h)
      linarith [hx.1, hy.2]
    · have hle := edge_mono false (Nat.succ_le_of_lt h)
      linarith [hx.2, hy.1]
  · linarith [hx.2, hy.1, edge_nonneg false m, edge_nonneg true n]
  · linarith [hx.1, hy.2, edge_nonneg true m, edge_nonneg false n]
  · have hmn : m ≠ n := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hmn with h | h
    · exact (hx.2.trans_le ((edge_mono true (Nat.succ_le_of_lt h)).trans hy.1)).false
    · exact (hy.2.trans_le ((edge_mono true (Nat.succ_le_of_lt h)).trans hx.1)).false

private noncomputable def wave (x : ℝ) : ℝ :=
  Real.sqrt (∑' i, (cell i).indicator (fun _ => density i) x)

private lemma wave_measurable : Measurable wave := by
  exact Real.continuous_sqrt.measurable.comp
    (Measurable.tsum fun i => measurable_const.indicator (cell_measurable i))

private lemma wave_sq_on {i : Bool × ℕ} {x : ℝ} (hx : x ∈ cell i) :
    wave x ^ 2 = density i := by
  unfold wave
  rw [tsum_eq_single i, indicator_of_mem hx, Real.sq_sqrt (density_pos i).le]
  intro j hj
  exact indicator_of_notMem
    (fun hxj => Set.disjoint_left.mp (cell_disjoint hj) hxj hx) _

private lemma wave_off {x : ℝ} (hx : x ∉ ⋃ i, cell i) : wave x = 0 := by
  have hz (i : Bool × ℕ) : x ∉ cell i := fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)
  simp [wave, hz]

private lemma integral_wave (F : ℝ → ℝ) (hF : F 0 = 0) :
    (∫⁻ x : ℝ, ENNReal.ofReal (F (wave x ^ 2))) =
      ∑' i, ENNReal.ofReal (F (density i) * width i) := by
  have hs : Function.support (fun x => ENNReal.ofReal (F (wave x ^ 2))) ⊆ ⋃ i, cell i := by
    apply Function.support_subset_iff'.mpr
    intro x hx
    simp [wave_off hx, hF]
  rw [← setLIntegral_eq_of_support_subset (μ := volume) hs,
    lintegral_iUnion cell_measurable cell_disjoint]
  refine tsum_congr fun i => ?_
  rw [setLIntegral_congr_fun (cell_measurable i)
      (g := fun _ => ENNReal.ofReal (F (density i))) (fun x hx => by rw [wave_sq_on hx]),
    setLIntegral_const, cell_volume, ENNReal.ofReal_mul' (width_pos i).le]

private lemma density_mul_width (i : Bool × ℕ) : density i * width i = mass i.2 := by
  rw [width, mul_div_cancel₀ _ (density_pos i).ne']

private lemma integral_mass : (∫⁻ x : ℝ, ENNReal.ofReal (wave x ^ 2)) = 1 := by
  calc
    _ = ∑' i : Bool × ℕ, ENNReal.ofReal (mass i.2) := by
      simpa only [id_eq, density_mul_width] using integral_wave id rfl
    _ = 1 := by
      have hsum : (∑' n : ℕ, ENNReal.ofReal (mass n)) = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (mass_pos n).le)
          (summable_geometric_two' (1 / 2))]
        exact congrArg ENNReal.ofReal (tsum_geometric_two' (1 / 2))
      rw [ENNReal.tsum_prod', tsum_fintype, Fintype.sum_bool, hsum]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

private lemma entropy_cell (b : Bool) (n : ℕ) :
    (if b then density (b, n) * Real.log (density (b, n))
      else -(density (b, n) * Real.log (density (b, n)))) * width (b, n) = 1 / 4 := by
  have hlog : Real.log (density (b, n)) =
      if b then (2 : ℝ) ^ n else -((2 : ℝ) ^ n) := Real.log_exp _
  rw [hlog]
  have hmul := density_mul_width (b, n)
  have hmass : mass n * (2 : ℝ) ^ n = 1 / 4 := by
    rw [mass, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
    norm_num
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, mul_neg, neg_neg] <;>
    rw [mul_right_comm, hmul, hmass]

private lemma integral_entropy (b : Bool) :
    (∫⁻ x : ℝ, ENNReal.ofReal
      (if b then wave x ^ 2 * Real.log (wave x ^ 2)
        else -(wave x ^ 2 * Real.log (wave x ^ 2)))) = ∞ := by
  rw [integral_wave (fun t => if b then t * Real.log t else -(t * Real.log t)) (by simp)]
  rw [ENNReal.tsum_prod']
  apply top_unique
  calc
    ∞ = ∑' n : ℕ, ENNReal.ofReal (1 / 4) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)).symm
    _ = ∑' n : ℕ, ENNReal.ofReal
        ((if b then density (b, n) * Real.log (density (b, n))
          else -(density (b, n) * Real.log (density (b, n)))) * width (b, n)) :=
      tsum_congr fun n => congrArg ENNReal.ofReal (entropy_cell b n).symm
    _ ≤ _ := ENNReal.le_tsum b

end OMA.Proof_mo_120509

open OMA.Proof_mo_120509 in
theorem OMA.solution : type_of% @OMA.S_mo_120509.main := by
  refine ⟨wave, wave_measurable, fun x => Real.sqrt_nonneg _, integral_mass, ?_, ?_⟩
  · simpa only [Bool.false_eq_true, if_false] using integral_entropy false
  · simpa only [if_true] using integral_entropy true
