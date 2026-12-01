import OMAStatements.S_mo_210693
import Mathlib.Analysis.Convex.Mul

open OMA.S_mo_210693

/-- The one-player game with payoff `-x ^ 4` has unbounded iterates at every positive fixed step size. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210693.main) := by
  intro hmain
  let d : Fin 1 → ℕ := fun _ => 1
  let S : (i : Fin 1) → Set (Strategy d i) := fun _ => Set.univ
  let u : Fin 1 → Profile d → ℝ := fun _ x => -(x 0 0) ^ 4
  let g : Profile d → Profile d := fun x _ _ => -(4 * (x 0 0) ^ 3)
  have profile_ext {x y : Profile d} (h : x 0 0 = y 0 0) : x = y := by
    funext i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hj : j = 0 := Subsingleton.elim _ _
    simpa only [hj] using h
  have hconc : ∀ x i, ConcaveOn ℝ (S i) (fun t => u i (Function.update x i t)) := by
    intro x i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    -- Concavity under a linear projection, adapted from `OMA.P217396.conv` in proofs/mo-217396.lean.
    have scalar : ConcaveOn ℝ Set.univ (fun r : ℝ => -r ^ 4) :=
      (Even.convexOn_pow (𝕜 := ℝ) (n := 4) (by decide)).neg
    simpa [S, u, Function.comp_def] using
      scalar.comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
  have hderiv : ∀ x i j, HasDerivAt (fun t : ℝ => u i (Function.update x i
      (Function.update (x i) j t))) (g x i j) (x i j) := by
    intro x i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa [u, g] using! (hasDerivAt_pow 4 (x 0 0)).neg
  have hstrict (x y : Profile d) (hne : x ≠ y) :
      ∑ i : Fin 1, (1 : ℝ) * (∑ j : Fin (d i), (x i j - y i j) *
        (g x i j - g y i j)) < 0 := by
    have hne' : x 0 0 ≠ y 0 0 := fun hp => hne (profile_ext hp)
    have hc : StrictMono (fun r : ℝ => 4 * r ^ 3) :=
      (Odd.strictMono_pow (n := 3) (by decide)).const_mul (by norm_num)
    simp only [d, Fin.sum_univ_one, one_mul, g]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr (neg_lt_neg (hc hlt)))
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (sub_neg.mpr (neg_lt_neg (hc hgt)))
  have he : Nash S u 0 := by
    refine ⟨fun _ => Set.mem_univ _, ?_⟩
    intro i t _
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [u]
    positivity
  have huniq : ∀ x, Nash S u x → x = 0 := by
    intro x hx
    have hx' : (0 : ℝ) ≤ -(x 0 0) ^ 4 := by
      simpa [u] using hx.2 0 0 (Set.mem_univ _)
    apply profile_ext
    change x 0 0 = 0
    by_contra hn
    exact (not_le_of_gt (pow_pos (sq_pos_of_ne_zero hn) 2))
      (by nlinarith only [hx'])
  obtain ⟨h, hh, hbound⟩ := hmain 1 d S u g (fun _ => 1) 0
    (fun _ => zero_lt_one) hconc hderiv (fun x y _ _ => hstrict x y) he huniq
  let r : ℝ := 1 + h⁻¹
  let a : ℕ → ℝ := Nat.rec r (fun _ t => t + h * (-(4 * t ^ 3)))
  let x : ℕ → Profile d := fun k _ _ => a k
  obtain ⟨C, N, hC⟩ := hbound h hh le_rfl x (fun _ _ => Set.mem_univ _)
    (fun _ _ _ => rfl)
  have hr : 1 ≤ r := le_add_of_nonneg_right (inv_nonneg.mpr hh.le)
  have hhr : 1 ≤ h * r := by
    rw [show h * r = h + 1 by simp [r, mul_add, hh.ne']]
    linarith
  have hgrow (t : ℝ) (ht : r ≤ |t|) : |t| + 1 ≤ |t + h * (-(4 * t ^ 3))| := by
    have hta := hr.trans ht
    have hht : 1 ≤ h * |t| := hhr.trans (mul_le_mul_of_nonneg_left ht hh.le)
    have hsq : 1 ≤ h * t ^ 2 := by
      rw [← sq_abs t, pow_two, ← mul_assoc]
      exact one_le_mul_of_one_le_of_one_le hht hta
    have hfac : 2 ≤ 4 * h * t ^ 2 - 1 := by nlinarith only [hsq]
    have hnonneg : 0 ≤ 4 * h * t ^ 2 - 1 := by linarith only [hfac]
    rw [show t + h * (-(4 * t ^ 3)) = t * (-(4 * h * t ^ 2 - 1)) by ring,
      abs_mul, abs_neg, abs_of_nonneg hnonneg]
    calc
      |t| + 1 ≤ |t| * 2 := by linarith only [hta]
      _ ≤ |t| * (4 * h * t ^ 2 - 1) := mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
  have ha (k : ℕ) : r + (k : ℝ) ≤ |a k| := by
    induction k with
    | zero =>
      change r + ((0 : ℕ) : ℝ) ≤ |r|
      simpa only [Nat.cast_zero, add_zero] using le_abs_self r
    | succ k ih =>
      have hka : r ≤ |a k| := (le_add_of_nonneg_right (Nat.cast_nonneg k)).trans ih
      change r + ((k + 1 : ℕ) : ℝ) ≤ |a k + h * (-(4 * (a k) ^ 3))|
      rw [Nat.cast_succ, ← add_assoc]
      exact (add_le_add ih (le_refl (1 : ℝ))).trans (hgrow (a k) hka)
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let k := max m N
  have hcoord : |a k| ≤ ‖x k - (0 : Profile d)‖ := by
    simpa [x, Real.norm_eq_abs] using
      (norm_le_pi_norm ((x k - (0 : Profile d)) 0) 0).trans
        (norm_le_pi_norm (x k - (0 : Profile d)) 0)
  have hk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left m N)
  have hka : (k : ℝ) ≤ |a k| := by linarith only [ha k, hr]
  apply hm.not_ge
  calc
    (m : ℝ) ≤ (k : ℝ) := hk
    _ ≤ |a k| := hka
    _ ≤ ‖x k - (0 : Profile d)‖ := hcoord
    _ ≤ C := hC k (le_max_right m N)
