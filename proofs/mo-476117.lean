import OMAStatements.S_mo_476117

open Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA.Helper
open OMA.S_mo_476117

def U (c s : ℝ) : Block := !![(s : ℂ), -(c : ℂ); -(c : ℂ), -(s : ℂ)]

lemma normU (c s : ℝ) (h : c^2 + s^2 = 1) : ‖U c s‖ = 1 := by
  have h' : (c:ℂ)^2 + (s:ℂ)^2 = 1 := by exact_mod_cast h
  have hu : U c s ∈ unitary Block := by
    have hs : star (U c s) = U c s := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.star_apply]
    rw [Unitary.mem_iff, hs]
    have : U c s * U c s = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination | linear_combination h'
    exact ⟨this, this⟩
  exact CStarRing.norm_of_mem_unitary hu

lemma rotH (c s : ℝ) : (rotation c s)ᴴ = !![(c : ℂ), (s : ℂ); -(s : ℂ), (c : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotation, Matrix.conjTranspose_apply]

lemma phase_eq (z : ℂ) : phase z = !![1, 0; 0, z] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phase, projector]

lemma phaseGap_eq (c s : ℝ) (z : ℂ) (h : c^2 + s^2 = 1) :
    phaseGap c s z = ((z-1) * (s:ℂ)) • U c s := by
  have h' : (c:ℂ)^2 + (s:ℂ)^2 = 1 := by exact_mod_cast h
  rw [phaseGap, rotH, phase_eq, rotation]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U] <;>
    first | linear_combination | linear_combination h' | linear_combination z * h'

lemma projGap_eq (c s : ℝ) (h : c^2 + s^2 = 1) :
    projectionGap c s = (s:ℂ) • U c s := by
  have h' : (c:ℂ)^2 + (s:ℂ)^2 = 1 := by exact_mod_cast h
  rw [projectionGap, rotH, projector, rotation]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U] <;>
    first | linear_combination | linear_combination h'

lemma normPhaseGap (c s : ℝ) (z : ℂ) (h : c^2 + s^2 = 1) : ‖phaseGap c s z‖ = |s| * ‖z-1‖ := by
  rw [phaseGap_eq c s z h, norm_smul, normU c s h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  ring

lemma cs (n : ℕ) : cosine n ^ 2 + sine n ^ 2 = 1 := by
  have h0 : 0 ≤ sine n := by unfold sine; positivity
  have h1 : sine n ≤ 1 := by
    unfold sine; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [cosine, Real.sq_sqrt (by nlinarith)]; ring

lemma evo (n : ℕ) (t : ℝ) : ‖evolutionGap n t‖ =
    (1 / (n+1 : ℝ)) * ‖2 * Real.sin (((n+1 : ℝ)^2 * t) / 2)‖ := by
  rw [evolutionGap, normPhaseGap _ _ _ (cs n), Complex.norm_exp_I_mul_ofReal_sub_one, sine,
    abs_of_nonneg (by positivity)]

lemma evo_le (n : ℕ) (t : ℝ) : ‖evolutionGap n t‖ ≤ Real.sqrt (2*|t|) := by
  rw [evo]
  set m : ℝ := (n+1 : ℝ) with hm
  have mpos : 0 < m := by positivity
  set e := ‖2 * Real.sin ((m^2 * t) / 2)‖ with he
  have e0 : 0 ≤ e := norm_nonneg _
  have e2 : e ≤ 2 := by
    rw [he, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := Real.abs_sin_le_one ((m^2 * t) / 2)
    norm_num; linarith
  have e3 : e ≤ m^2 * |t| := by
    have := @Real.norm_exp_I_mul_ofReal_sub_one_le (m^2 * t)
    rw [Complex.norm_exp_I_mul_ofReal_sub_one] at this
    rw [he]; refine this.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have : (1/m * e)^2 = e * e / m^2 := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg t]

lemma evo_pi (n : ℕ) : ‖evolutionGap n (Real.pi / (n+1 : ℝ)^2)‖ = 2 / (n+1 : ℝ) := by
  have mpos : 0 < (n+1 : ℝ) := by positivity
  rw [evo]
  have : (n+1 : ℝ)^2 * (Real.pi / (n+1 : ℝ)^2) / 2 = Real.pi / 2 := by field_simp
  rw [this, Real.sin_pi_div_two]; norm_num; field_simp

end OMA.Helper

open OMA.Helper OMA.S_mo_476117 in
theorem OMA.solution : type_of% @OMA.S_mo_476117.main := by
  refine ⟨fun c s z h => normPhaseGap c s z h, evo_le, ?_, ?_, ?_⟩
  · intro n
    have mpos : 0 < (n+1 : ℝ) := by positivity
    refine ⟨?_, evo_pi n⟩
    rw [generatorGap, norm_smul, projGap_eq _ _ (cs n), norm_smul, normU _ _ (cs n),
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sine,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    field_simp
  · intro t
    exact ciSup_le (fun n => evo_le n t)
  · intro C η hC hη
    obtain ⟨n, hn⟩ := exists_nat_gt (C * Real.pi / 2 + Real.pi / η)
    have mpos : 0 < (n+1 : ℝ) := by positivity
    have hm1 : 1 ≤ (n+1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h1 : C * Real.pi / 2 < (n+1 : ℝ) := by
      have : 0 ≤ Real.pi / η := by positivity
      linarith
    have h2 : Real.pi / η < (n+1 : ℝ) := by
      have : 0 ≤ C * Real.pi / 2 := by positivity
      linarith
    refine ⟨Real.pi / (n+1 : ℝ)^2, by positivity, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hη] at h2
      nlinarith [mul_le_mul_of_nonneg_left hm1 (le_of_lt (mul_pos hη mpos))]
    · have hb : BddAbove (Set.range fun k : ℕ => ‖evolutionGap k (Real.pi / (n+1 : ℝ)^2)‖) :=
        ⟨_, by rintro _ ⟨k, rfl⟩; exact evo_le k _⟩
      refine lt_of_lt_of_le ?_ (le_ciSup hb n)
      rw [evo_pi n, mul_div_assoc', div_lt_div_iff₀ (by positivity) mpos]
      have := Real.pi_pos
      nlinarith
