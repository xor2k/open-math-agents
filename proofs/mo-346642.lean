import OMAStatements.S_mo_346642

open OMA.S_mo_346642
open Set Real

namespace OMA.P_mo_346642

lemma generic_dense {X : Type} [TopologicalSpace X] [BaireSpace X]
    {S : Set X} (h : IsGenericSet S) : Dense S := by
  obtain ⟨U, hU, hsub⟩ := h
  exact (dense_iInter_of_isOpen_nat (fun n => (hU n).1) (fun n => (hU n).2)).mono hsub

lemma peak (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hR : 0 < R) :
    sphereF n R (R ^ 2 / (2 * (n : ℝ))) = sphereEntropy n ∧
    (∀ t : ℝ, 0 < t → sphereF n R t ≤ sphereEntropy n) ∧
    (∀ t : ℝ, 0 < t → (sphereF n R t = sphereEntropy n ↔ t = R ^ 2 / (2 * (n : ℝ)))) ∧
    (∀ t : ℝ, 0 < t → t ≠ R ^ 2 / (2 * (n : ℝ)) → sphereF n R t < sphereEntropy n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let a : ℝ := (n : ℝ) / 2
  let C : ℝ := 2 * sqrt π / Gamma (((n : ℝ) + 1) / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (by positivity) (Gamma_pos_of_pos (by positivity))
  let T : ℝ := R ^ 2 / (2 * (n : ℝ))
  have ht_eq (t : ℝ) (ht : 0 < t) : R ^ 2 / (4 * t) = a ↔ t = T := by
    rw [div_eq_iff (by positivity : 4 * t ≠ 0)]
    dsimp [a, T]
    rw [eq_div_iff (by positivity : 2 * (n : ℝ) ≠ 0)]
    constructor <;> intro h <;> nlinarith only [h]
  have hE : sphereEntropy n = C * exp (log a * a + -a) := by
    have hbase : (n : ℝ) / (2 * exp 1) = a / exp 1 := by dsimp [a]; ring
    unfold sphereEntropy
    change C * ((n : ℝ) / (2 * exp 1)) ^ a = _
    rw [hbase, rpow_def_of_pos (by positivity : 0 < a / exp 1),
      log_div ha.ne' (exp_pos _).ne', log_exp]
    congr 2
    ring
  have hF (t : ℝ) (ht : 0 < t) :
      sphereF n R t = C * exp (log (R ^ 2 / (4 * t)) * a + -(R ^ 2 / (4 * t))) := by
    change C * (R ^ 2 / (4 * t)) ^ a * _ = _
    rw [rpow_def_of_pos (by positivity : 0 < R ^ 2 / (4 * t)), mul_assoc, exp_add]
  have hT : sphereF n R T = sphereEntropy n := by
    have ht : 0 < T := by dsimp [T]; positivity
    rw [hF T ht, (ht_eq T ht).mpr rfl, hE]
  have hlt (t : ℝ) (ht : 0 < t) (hne : t ≠ T) : sphereF n R t < sphereEntropy n := by
    rw [hF t ht, hE]
    apply mul_lt_mul_of_pos_left _ hC
    apply exp_lt_exp.mpr
    let x : ℝ := R ^ 2 / (4 * t)
    have hx : 0 < x := by dsimp [x]; positivity
    have hxa : x ≠ a := fun h => hne ((ht_eq t ht).mp h)
    have hr : x / a ≠ 1 := by
      intro h
      exact hxa (by simpa using (div_eq_iff ha.ne').mp h)
    have h := mul_lt_mul_of_pos_right (log_lt_sub_one_of_pos (div_pos hx ha) hr) ha
    simp only [log_div hx.ne' ha.ne', sub_mul, div_mul_cancel₀ x ha.ne', one_mul] at h
    exact (show log x * a + -x < log a * a + -a by linarith only [h])
  exact ⟨hT, fun t ht => (eq_or_ne t T).elim (fun h => h ▸ hT.le) (fun h => (hlt t ht h).le),
    fun t ht => ⟨fun h => by by_contra hne; exact (hlt t ht hne).ne h, fun h => h ▸ hT⟩, hlt⟩

lemma sqrt_scale {b : ℝ} : 2 * sqrt π * sqrt b = sqrt (4 * π * b) := by
  rw [sqrt_mul (by positivity : 0 ≤ 4 * π), sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

lemma low_dims :
    sphereEntropy 1 = sqrt (2 * π / exp 1) ∧ sphereEntropy 2 = 4 / exp 1 ∧
    sphereEntropy 3 = sqrt (27 * π / (2 * exp 1 ^ 3)) ∧
    1 < sphereEntropy 3 ∧ sphereEntropy 3 < sphereEntropy 2 ∧ sphereEntropy 2 < sphereEntropy 1 := by
  have he := exp_pos 1
  have hp := pi_pos
  have h1 : sphereEntropy 1 = sqrt (2 * π / exp 1) := by
    unfold sphereEntropy
    simp only [Nat.cast_one]
    rw [show ((1 + 1) / 2 : ℝ) = 1 by norm_num, Gamma_one, div_one, ← sqrt_eq_rpow, sqrt_scale]
    congr 1
    ring
  have h2 : sphereEntropy 2 = 4 / exp 1 := by
    have hG : Gamma (3 / 2) = (1 / 2) * sqrt π := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    unfold sphereEntropy
    norm_num [hG]
    field_simp [show sqrt π ≠ 0 by positivity]
    <;> ring
  have h3 : sphereEntropy 3 = sqrt (27 * π / (2 * exp 1 ^ 3)) := by
    have hG : Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one, one_mul]
    change 2 * sqrt π / Gamma ((3 + 1) / 2) * (3 / (2 * exp 1)) ^ (3 / 2 : ℝ) = _
    rw [show ((3 + 1) / 2 : ℝ) = 2 by norm_num, hG, div_one]
    rw [show (3 / 2 : ℝ) = (↑(3 : ℕ) : ℝ) * (1 / 2) by norm_num,
      rpow_mul (by positivity), rpow_natCast, ← sqrt_eq_rpow, sqrt_scale]
    congr 1
    ring
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · rw [h3, lt_sqrt (by norm_num : (0 : ℝ) ≤ 1), lt_div_iff₀ (by positivity)]
    have hc : exp 1 ^ 3 < (3 : ℝ) ^ 3 := by gcongr; exact exp_one_lt_three
    nlinarith only [hc, pi_gt_d2]
  · rw [h3, h2, sqrt_lt' (by positivity)]
    have hb : 27 * π < 32 * exp 1 := by linarith only [pi_lt_d2, exp_one_gt_d9]
    field_simp
    nlinarith only [hb]
  · rw [h1, h2, lt_sqrt (by positivity)]
    have hb : 8 < π * exp 1 := by
      calc
        (8 : ℝ) < 3.14 * 2.7 := by norm_num
        _ < π * exp 1 := by gcongr <;> linarith only [pi_gt_d2, exp_one_gt_d9]
    field_simp
    nlinarith only [hb]

end OMA.P_mo_346642

open OMA.P_mo_346642

theorem OMA.solution : type_of% @OMA.S_mo_346642.main := by
  refine ⟨?_, ⟨peak, low_dims⟩, ?_⟩
  · intro X _ _
    refine ⟨fun _ => generic_dense, ?_, ?_, ?_, ?_⟩
    · rintro S T ⟨U, hU, h⟩ hST
      exact ⟨U, hU, h.trans hST⟩
    · intro A hA
      choose U hU hsub using hA
      let e := (Denumerable.eqv (ℕ × ℕ)).symm
      refine ⟨fun k => U (e k).1 (e k).2, fun k => hU _ _, ?_⟩
      intro x hx
      simp only [mem_iInter] at hx ⊢
      intro n
      apply hsub n
      exact mem_iInter.mpr fun j => by simpa using hx (e.symm (n, j))
    · intro f c hf h
      have ho : IsOpen {x | f x < c} := isOpen_lt hf continuous_const
      have hd : Dense {x | f x < c} := by
        intro x
        apply mem_closure_iff_nhds.mpr
        intro U hU
        by_cases hx : f x < c
        · exact ⟨x, mem_of_mem_nhds hU, hx⟩
        · obtain ⟨y, hy, hy'⟩ := h x (le_of_not_gt hx) U hU
          exact ⟨y, hy, hy'⟩
      exact ⟨ho, hd, ⟨fun _ => {x | f x < c}, fun _ => ⟨ho, hd⟩, fun _ hx => mem_iInter.mp hx 0⟩⟩
    · intro f c hf h
      have hg : IsGenericSet {x | ∀ n, f x ≠ c n} := by
        refine ⟨fun n => {x | f x ≠ c n}, ?_, fun _ hx n => mem_iInter.mp hx n⟩
        intro n
        refine ⟨isOpen_ne_fun hf continuous_const, fun x => mem_closure_iff_nhds.mpr ?_⟩
        intro U hU
        by_cases hx : f x = c n
        · obtain ⟨y, hy, hy'⟩ := h n x hx U hU
          exact ⟨y, hy, hy'⟩
        · exact ⟨x, mem_of_mem_nhds hU, hx⟩
      exact ⟨hg, generic_dense hg⟩
  · intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h0 : shrinkerEigenvalue n 0 = -1 := by simp [shrinkerEigenvalue]
    have h1 : shrinkerEigenvalue n 1 = -(1 / 2 : ℝ) := by
      unfold shrinkerEigenvalue
      push_cast
      field_simp
      <;> ring
    have h2 : shrinkerEigenvalue n 2 = 1 / (n : ℝ) := by
      unfold shrinkerEigenvalue
      push_cast
      field_simp
      <;> ring
    have hge (k : ℕ) (hk : 2 ≤ k) : 1 / (n : ℝ) ≤ shrinkerEigenvalue n k := by
      rw [← h2]
      simp only [shrinkerEigenvalue, Nat.cast_ofNat]
      apply sub_le_sub_right
      apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * (n : ℝ))).mpr
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      gcongr <;> linarith
    refine ⟨h0, h1, h2, hge, fun k => ⟨?_, ?_⟩⟩
    · intro hk
      by_contra h
      exact (not_lt_of_ge ((show 0 ≤ 1 / (n : ℝ) by positivity).trans (hge k (by omega)))) hk
    · rintro (rfl | rfl) <;> norm_num [h0, h1]
