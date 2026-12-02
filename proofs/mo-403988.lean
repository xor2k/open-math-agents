import OMAStatements.S_mo_403988
import Mathlib

namespace OMA
namespace SLCoarseQuotient

open Matrix.SpecialLinearGroup

noncomputable section

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
private abbrev G := Matrix.SpecialLinearGroup (Fin 3) ℤ

private def height (A : Mat) : ℤ :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).sup' Finset.univ_nonempty
    (fun p => |A p.1 p.2|)

private lemma entry_le_height (A : Mat) (i j : Fin 3) : |A i j| ≤ height A :=
  Finset.le_sup' (fun p : Fin 3 × Fin 3 => |A p.1 p.2|) (Finset.mem_univ (i, j))

private lemma height_le {A : Mat} {b : ℤ} (h : ∀ i j, |A i j| ≤ b) :
    height A ≤ b :=
  Finset.sup'_le Finset.univ_nonempty _ (fun p _ => h p.1 p.2)

private lemma height_attained (A : Mat) : ∃ i j, height A = |A i j| := by
  obtain ⟨⟨i, j⟩, _, h⟩ :=
    (Finset.univ : Finset (Fin 3 × Fin 3)).exists_mem_eq_sup' Finset.univ_nonempty
      (fun p => |A p.1 p.2|)
  exact ⟨i, j, h⟩

private lemma one_le_height (x : G) : 1 ≤ height x := by
  obtain ⟨j, hj⟩ : ∃ j, x 0 j ≠ 0 := by
    by_contra! h
    exact x.row_ne_zero 0 (funext h)
  have := abs_pos.mpr hj
  exact le_trans (by omega : (1 : ℤ) ≤ |x 0 j|) (entry_le_height x 0 j)

private lemma height_transpose (A : Mat) : height A.transpose = height A := by
  apply le_antisymm <;> apply height_le
  · intro i j
    exact entry_le_height A j i
  · intro i j
    exact entry_le_height A.transpose j i

private lemma height_mul_cols {A B : Mat} {b : ℤ}
    (h : ∀ j, (∑ k, |B k j|) ≤ b) : height (A * B) ≤ height A * b := by
  have ha := (abs_nonneg (A 0 0)).trans (entry_le_height A 0 0)
  apply height_le
  intro i j
  rw [Matrix.mul_apply]
  calc
    |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, height A * |B k j| := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (entry_le_height A i k) (abs_nonneg _)
    _ = height A * ∑ k, |B k j| := (Finset.mul_sum ..).symm
    _ ≤ height A * b := mul_le_mul_of_nonneg_left (h j) ha

private lemma height_mul (A B : Mat) : height (A * B) ≤ height A * (3 * height B) := by
  apply height_mul_cols
  intro j
  calc
    (∑ k, |B k j|) ≤ ∑ _ : Fin 3, height B :=
      Finset.sum_le_sum (fun k _ => entry_le_height B k j)
    _ = 3 * height B := by simp

private def logHeight (x : G) : ℝ := Real.log (height (x : Mat) : ℝ)

private def q (x : G) : ℝ := logHeight x - logHeight x⁻¹

private lemma height_pos (x : G) : 0 < (height (x : Mat) : ℝ) :=
  by exact_mod_cast (show 0 < height x from lt_of_lt_of_le zero_lt_one (one_le_height x))

private lemma logHeight_upper {x z : G} {c : ℤ} (hc : 0 < c)
    (h : height z ≤ height x * c) :
    logHeight z ≤ logHeight x + Real.log (c : ℝ) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  unfold logHeight
  rw [← Real.log_mul (height_pos x).ne' hc'.ne']
  exact Real.log_le_log (height_pos z) (by exact_mod_cast h)

private lemma logHeight_lower {x z : G} {c : ℤ} (hc : 0 < c)
    (h : height x * c ≤ height z) :
    logHeight x + Real.log (c : ℝ) ≤ logHeight z := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  unfold logHeight
  rw [← Real.log_mul (height_pos x).ne' hc'.ne']
  exact Real.log_le_log (mul_pos (height_pos x) hc') (by exact_mod_cast h)

private def logBound (g : G) : ℝ := Real.log (3 * (height (g : Mat) : ℝ))

private lemma logHeight_mul_le (x g : G) : logHeight (x * g) ≤ logHeight x + logBound g := by
  have hp : (0 : ℤ) < 3 * height g := by
    have := one_le_height g
    positivity
  simpa [logBound] using logHeight_upper (x := x) (z := x * g) hp (height_mul x g)

private lemma logHeight_mul_le_left (x g : G) :
    logHeight (g * x) ≤ logHeight x + logBound g := by
  have hp : (0 : ℤ) < 3 * height g := by
    have := one_le_height g
    positivity
  have h : height (↑(g * x) : Mat) ≤ height x * (3 * height g) := by
    simpa [mul_left_comm, mul_comm, mul_assoc] using height_mul (g : Mat) x
  simpa [logBound] using logHeight_upper (x := x) (z := g * x) hp h

private lemma q_mul_bound (x g : G) :
    |q (x * g) - q x| ≤ max (2 * logBound g) (2 * logBound g⁻¹) := by
  have h₁ := logHeight_mul_le x g
  have h₂ := logHeight_mul_le (x * g) g⁻¹
  rw [mul_inv_cancel_right] at h₂
  have h₃ := logHeight_mul_le_left x⁻¹ g⁻¹
  rw [← mul_inv_rev] at h₃
  have h₄ := logHeight_mul_le_left (x * g)⁻¹ g
  rw [mul_inv_rev, mul_inv_cancel_left, ← mul_inv_rev] at h₄
  rw [q, q, abs_le]
  constructor
  · linarith [le_max_right (2 * logBound g) (2 * logBound g⁻¹)]
  · linarith [le_max_left (2 * logBound g) (2 * logBound g⁻¹)]

private lemma transpose_mul (x g : G) : (x * g).transpose = g.transpose * x.transpose :=
  Subtype.ext (Matrix.transpose_mul (x : Mat) (g : Mat))

private lemma transpose_inv (x : G) : x⁻¹.transpose = x.transpose⁻¹ :=
  Subtype.ext (Matrix.adjugate_transpose (x : Mat))

private def dual (x : G) : G := x⁻¹.transpose

private lemma dual_mul (x g : G) : dual (x * g) = dual x * dual g := by
  simp only [dual, mul_inv_rev, transpose_mul]

private lemma dual_dual (x : G) : dual (dual x) = x := by
  simp only [dual, ← transpose_inv, inv_inv]
  rfl

private lemma q_dual (x : G) : q (dual x) = -q x := by
  simp only [q, dual, ← transpose_inv, inv_inv, logHeight, coe_transpose, height_transpose]
  ring

private def rotation (k : Fin 3) : G :=
  ⟨fun i j => if j = i + k then 1 else 0, by fin_cases k <;> decide⟩

private lemma rotation_left (k : Fin 3) (A : Mat) (i j : Fin 3) :
    ((rotation k : Mat) * A) i j = A (i + k) j := by
  rw [Matrix.mul_apply]
  change (∑ l : Fin 3, (if l = i + k then (1 : ℤ) else 0) * A l j) = _
  simp [ite_mul]

private lemma rotation_right (k : Fin 3) (A : Mat) (i j : Fin 3) :
    (A * ((rotation k).transpose : Mat)) i j = A i (j + k) := by
  rw [Matrix.mul_apply]
  change (∑ l : Fin 3, A i l * (if l = j + k then (1 : ℤ) else 0)) = _
  simp [mul_ite]

private lemma rotation_transpose_inv (k : Fin 3) : (rotation k).transpose⁻¹ = rotation k := by
  apply (eq_inv_of_mul_eq_one_right ?_).symm
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change (((rotation k).transpose : Mat) * (rotation k : Mat)) i j = (1 : Mat) i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

private def parameter (s : Bool) : ℤ := if s then 3 else -3

private def shear (s : Bool) : G :=
  ⟨!![1, 3, 0; 0, 1, parameter s; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

private lemma height_mul_shear (A : Mat) (s : Bool) :
    height (A * (shear s : Mat)) ≤ height A * 4 := by
  apply height_mul_cols
  intro j
  cases s <;> fin_cases j <;> decide

private lemma shear_inv_left (s : Bool) (A : Mat) (j : Fin 3) :
    ((↑((shear s)⁻¹) : Mat) * A) 0 j =
      A 0 j - 3 * A 1 j + (3 * parameter s) * A 2 j := by
  change (Matrix.adjugate !![1, 3, 0; 0, 1, parameter s; 0, 0, 1] * A) 0 j = _
  simp [Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg, neg_mul]

private lemma choose_sign (u v : ℤ) : ∃ s : Bool, 9 * |v| ≤ |u + 3 * parameter s * v| := by
  by_contra! h
  have hp := h true
  have hn := h false
  norm_num [parameter, abs_lt] at hp hn
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at hp hn
    omega
  · rw [abs_of_nonpos hv] at hp hn
    omega

private def step (k : Fin 3) (s : Bool) : G := (rotation k).transpose * shear s

-- The shear grows matrix entries by at most four, while a suitable choice of
-- rotation and sign makes its inverse amplify a largest entry by at least nine.
private lemma step_down (x : G) : ∃ k s, q (x * step k s) + Real.log 2 ≤ q x := by
  obtain ⟨i, j, hij⟩ := height_attained (x⁻¹ : G)
  let k := i - 2
  have hk : 2 + k = i := by
    fin_cases i <;> decide
  let A : Mat := (rotation k : Mat) * (x⁻¹ : G)
  have hA : A 2 j = x⁻¹ i j := by
    change ((rotation k : Mat) * (x⁻¹ : G)) 2 j = _
    rw [rotation_left, hk]
  obtain ⟨s, hs⟩ := choose_sign (A 0 j - 3 * A 1 j) (A 2 j)
  refine ⟨k, s, ?_⟩
  have hu : height (↑(x * step k s) : Mat) ≤ height x * 4 := by
    rw [step, ← mul_assoc, coe_mul]
    apply (height_mul_shear _ _).trans
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply height_le
    intro a b
    rw [coe_mul, rotation_right]
    exact entry_le_height x a (b + k)
  have hl : height (x⁻¹ : G) * 8 ≤ height (↑((x * step k s)⁻¹) : Mat) := by
    rw [step, mul_inv_rev, mul_inv_rev, rotation_transpose_inv, mul_assoc, coe_mul]
    change height (x⁻¹ : G) * 8 ≤ height ((↑((shear s)⁻¹) : Mat) * A)
    have h := entry_le_height ((↑((shear s)⁻¹) : Mat) * A) 0 j
    rw [shear_inv_left, hA] at h
    rw [hA, ← hij] at hs
    have := one_le_height (x⁻¹)
    linarith
  have h₁ := logHeight_upper (x := x) (z := x * step k s) (c := 4) (by decide) hu
  have h₂ := logHeight_lower (x := x⁻¹) (z := (x * step k s)⁻¹) (c := 8) (by decide) hl
  have hlog : Real.log 8 = Real.log 4 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  push_cast at h₁ h₂
  unfold q
  linarith

private lemma step_up (x : G) : ∃ k s, q x + Real.log 2 ≤ q (x * dual (step k s)) := by
  obtain ⟨k, s, h⟩ := step_down (dual x)
  refine ⟨k, s, ?_⟩
  have he : dual (x * dual (step k s)) = dual x * step k s := by
    rw [dual_mul, dual_dual]
  rw [← he, q_dual, q_dual] at h
  linarith

-- Follow increasing steps until the target is crossed. The overshoot is
-- bounded by the largest single step.
private lemma cross_target {X : Type*} [MetricSpace X] (f : X → ℝ)
    {a B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (next : ∀ x, ∃ z, dist x z ≤ D ∧ f x + a ≤ f z ∧ f z ≤ f x + B)
    (n : ℕ) (x : X) (y : ℝ) (hlo : f x ≤ y) (hhi : y ≤ f x + (n : ℝ) * a) :
    ∃ z, dist x z ≤ (n : ℝ) * D ∧ |y - f z| ≤ B := by
  induction n generalizing x with
  | zero =>
    have he : y = f x := by simpa using le_antisymm (by simpa using hhi) hlo
    exact ⟨x, by simp, by simpa [he] using hB⟩
  | succ n ih =>
    obtain ⟨z, hdist, hinc, hupper⟩ := next x
    rw [Nat.cast_succ, add_mul, one_mul] at hhi ⊢
    by_cases h : y ≤ f z
    · refine ⟨z, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
      · have : 0 ≤ (n : ℝ) * D := mul_nonneg (Nat.cast_nonneg _) hD
        linarith
      · linarith
      · linarith
    · obtain ⟨w, hw, hwclose⟩ := ih z (le_of_not_ge h) (by linarith)
      refine ⟨w, (dist_triangle x z w).trans ?_, hwclose⟩
      linarith

end
end SLCoarseQuotient
end OMA

open OMA.SLCoarseQuotient in
theorem OMA.solution : type_of% @OMA.S_mo_403988.main := by
  intro d hleft hfinite
  let _ : MetricSpace G := d
  have dist_mul (x g : G) : dist x (x * g) = dist (1 : G) g := by
    simpa only [mul_one] using hleft x 1 g
  have control (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x z : G, dist x z ≤ R → |q z - q x| ≤ C := by
    let bound (g : G) := max (2 * logBound g) (2 * logBound g⁻¹)
    obtain ⟨C, hC⟩ := ((hfinite R).image bound).bddAbove
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro x z hxz
    have hg : dist (1 : G) (x⁻¹ * z) ≤ R := by
      rw [← dist_mul x, mul_inv_cancel_left]
      exact hxz
    have hbound : bound (x⁻¹ * z) ≤ C := hC ⟨x⁻¹ * z, hg, rfl⟩
    have hq := q_mul_bound x (x⁻¹ * z)
    rw [mul_inv_cancel_left] at hq
    exact hq.trans (hbound.trans (le_max_left _ _))
  let moves : Set G := Set.range (fun p : Fin 3 × Bool => step p.1 p.2) ∪
    Set.range (fun p : Fin 3 × Bool => dual (step p.1 p.2))
  have hmoves : moves.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨D₀, hD₀⟩ := (hmoves.image (fun g => dist (1 : G) g)).bddAbove
  let D := max D₀ 0
  have hD : 0 ≤ D := le_max_right _ _
  have move_dist (x : G) {g : G} (hg : g ∈ moves) : dist x (x * g) ≤ D := by
    rw [dist_mul]
    exact (hD₀ ⟨g, hg, rfl⟩).trans (le_max_left _ _)
  obtain ⟨B, hB, hcontrol⟩ := control D
  have up (x : G) : ∃ z, dist x z ≤ D ∧ q x + Real.log 2 ≤ q z ∧ q z ≤ q x + B := by
    obtain ⟨k, s, hk⟩ := step_up x
    let z := x * dual (step k s)
    have hd : dist x z ≤ D := move_dist x (Or.inr ⟨(k, s), rfl⟩)
    have hb := (abs_le.mp (hcontrol x z hd)).2
    exact ⟨z, hd, hk, by linarith⟩
  have down (x : G) : ∃ z, dist x z ≤ D ∧
      -q x + Real.log 2 ≤ -q z ∧ -q z ≤ -q x + B := by
    obtain ⟨k, s, hk⟩ := step_down x
    let z := x * step k s
    have hd : dist x z ≤ D := move_dist x (Or.inl ⟨(k, s), rfl⟩)
    have hb := (abs_le.mp (hcontrol x z hd)).1
    have hstep : q z + Real.log 2 ≤ q x := hk
    exact ⟨z, hd, by linarith, by linarith⟩
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨q, B + 1, by linarith, ?_⟩
  intro R hR
  obtain ⟨n, hn⟩ := exists_nat_gt (R / Real.log 2)
  have hnR : R < (n : ℝ) * Real.log 2 := (div_lt_iff₀ ha).mp hn
  obtain ⟨C, hC, hctrl⟩ := control R
  let S := max C ((n : ℝ) * D) + 1
  have hCS : C < S := by
    dsimp [S]
    linarith [le_max_left C ((n : ℝ) * D)]
  have hnS : (n : ℝ) * D < S := by
    dsimp [S]
    linarith [le_max_right C ((n : ℝ) * D)]
  refine ⟨S, hC.trans_lt hCS, fun x => ⟨?_, ?_⟩⟩
  · intro z hz
    exact (hctrl x z hz.le).trans_lt hCS
  · intro y hy
    have hclose := abs_lt.mp hy
    have htarget : ∃ z, dist x z ≤ (n : ℝ) * D ∧ |y - q z| ≤ B := by
      by_cases h : q x ≤ y
      · exact cross_target q hB hD up n x y h (by linarith)
      · obtain ⟨z, hd, hz⟩ :=
          cross_target (fun x => -q x) hB hD down n x (-y) (by linarith) (by linarith)
        change |-y - -q z| ≤ B at hz
        rw [show -y - -q z = -(y - q z) by ring, abs_neg] at hz
        exact ⟨z, hd, hz⟩
    obtain ⟨z, hz, hzclose⟩ := htarget
    exact ⟨z, hz.trans_lt hnS, hzclose.trans_lt (by linarith)⟩
