import OMAStatements.S_mo_243588

namespace OMA.P_mo_243588

open OMA.S_mo_243588

private theorem value_quartic (a : Form 4) (x y : ℝ) :
    value a x y = a 4 * x ^ 4 + a 3 * x ^ 3 * y + a 2 * x ^ 2 * y ^ 2 +
      a 1 * x * y ^ 3 + a 0 * y ^ 4 := by
  have h3 : (2 : Fin 4).succ = (3 : Fin 5) := by decide
  have h4 : (2 : Fin 3).succ.succ = (4 : Fin 5) := by decide
  norm_num [value, Fin.sum_univ_succ, h3, h4]
  ring

private theorem eq_of_quartic_value_eq {a b : Form 4}
    (h : ∀ x y, value a x y = value b x y) : a = b := by
  have h0 := h 0 1
  have h4 := h 1 0
  have hpos := h 1 1
  have hneg := h (-1) 1
  have htwo := h 2 1
  norm_num [value_quartic] at h0 h4 hpos hneg htwo
  have h2 : a 2 = b 2 := by linear_combination (hpos + hneg) / 2 - h4 - h0
  have h3 : a 3 = b 3 := by
    linear_combination (htwo - 16 * h4 - 4 * h2 - hpos + hneg - h0) / 6
  have h1 : a 1 = b 1 := by linear_combination (hpos - hneg) / 2 - h3
  funext i
  fin_cases i <;> assumption

private def invariants (a : Form 4) : ℝ × ℝ := (I a, J a)

private def shear (a : Form 4) (t : ℝ) : Form 4 :=
  ![a 0 + t * a 1 + t ^ 2 * a 2 + t ^ 3 * a 3 + t ^ 4 * a 4,
    a 1 + 2 * t * a 2 + 3 * t ^ 2 * a 3 + 4 * t ^ 3 * a 4,
    a 2 + 3 * t * a 3 + 6 * t ^ 2 * a 4, a 3 + 4 * t * a 4, a 4]

private theorem shear_value (a : Form 4) (t x y : ℝ) :
    value (shear a t) x y = value a (x + t * y) y := by
  simp [value_quartic, shear]
  ring

private theorem shear_invariants (a : Form 4) (t : ℝ) :
    invariants (shear a t) = invariants a := by
  apply Prod.ext <;> simp [invariants, I, J, shear] <;> ring

private def swap (a : Form 4) : Form 4 := ![a 4, a 3, a 2, a 1, a 0]

private theorem swap_value (a : Form 4) (x y : ℝ) :
    value (swap a) x y = value a y x := by
  simp [value_quartic, swap]
  ring

private theorem swap_invariants (a : Form 4) :
    invariants (swap a) = invariants a := by
  apply Prod.ext <;> simp [invariants, I, J, swap] <;> ring

private def lowerShear (a : Form 4) (t : ℝ) : Form 4 := swap (shear (swap a) t)

private theorem lowerShear_value (a : Form 4) (t x y : ℝ) :
    value (lowerShear a t) x y = value a x (y + t * x) := by
  simp only [lowerShear, swap_value, shear_value]

private theorem lowerShear_invariants (a : Form 4) (t : ℝ) :
    invariants (lowerShear a t) = invariants a := by
  simp only [lowerShear, swap_invariants, shear_invariants]

private def diagonal (a : Form 4) (u v : ℝ) : Form 4 :=
  ![a 0 * v ^ 4, a 1 * u * v ^ 3, a 2 * u ^ 2 * v ^ 2, a 3 * u ^ 3 * v, a 4 * u ^ 4]

private theorem diagonal_value (a : Form 4) (u v x y : ℝ) :
    value (diagonal a u v) x y = value a (u * x) (v * y) := by
  simp [value_quartic, diagonal]
  ring

private theorem diagonal_invariants (a : Form 4) (u v : ℝ)
    (h : u * v = 1 ∨ u * v = -1) :
    invariants (diagonal a u v) = invariants a := by
  have hI : I (diagonal a u v) = (u * v) ^ 4 * I a := by
    simp [I, diagonal]
    ring
  have hJ : J (diagonal a u v) = (u * v) ^ 6 * J a := by
    simp [J, diagonal]
    ring
  rcases h with h | h <;> norm_num [invariants, hI, hJ, h]

-- A substitution with nonzero upper-left entry factors into two shears and a diagonal.
private theorem substitution_invariants_of_ne_zero {a b : Form 4} {p q r s : ℝ}
    (hp : p ≠ 0) (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1)
    (hval : ∀ x y, value b x y = value a (p * x + q * y) (r * x + s * y)) :
    invariants b = invariants a := by
  let v := (p * s - q * r) / p
  have hv : p * v = 1 ∨ p * v = -1 := by
    have heq : p * v = p * s - q * r := by
      dsimp [v]
      field_simp
    rwa [heq]
  have hfirst (x y : ℝ) : p * (x + (q / p) * y) = p * x + q * y := by
    field_simp
  have hsecond (x y : ℝ) : v * y + (r / p) * (p * x + q * y) = r * x + s * y := by
    dsimp [v]
    field_simp
    ring
  have hb : b = shear (diagonal (lowerShear a (r / p)) p v) (q / p) := by
    apply eq_of_quartic_value_eq
    intro x y
    rw [shear_value, diagonal_value, lowerShear_value, hfirst, hsecond, hval]
  rw [hb, shear_invariants, diagonal_invariants _ _ _ hv, lowerShear_invariants]

private theorem related_invariants {a b : Form 4} (h : Related a b) :
    invariants b = invariants a := by
  obtain ⟨p, q, r, s, hdet, hval⟩ := h
  by_cases hp : p = 0
  · have hr : r ≠ 0 := by
      intro hr
      rcases hdet with hdet | hdet <;> norm_num [hp, hr] at hdet
    have hdet' : r * q - s * p = 1 ∨ r * q - s * p = -1 := by
      rcases hdet with hdet | hdet
      · right
        linear_combination -hdet
      · left
        linear_combination -hdet
    have hval' (x y : ℝ) :
        value b x y = value (swap a) (r * x + s * y) (p * x + q * y) := by
      rw [swap_value, hval]
    exact (substitution_invariants_of_ne_zero hr hdet' hval').trans (swap_invariants a)
  · exact substitution_invariants_of_ne_zero hp hdet hval

private theorem quartic_system : system quartic (fun i => if i then 3 else 2) := by
  constructor
  · intro i a b hab
    have h := related_invariants hab
    cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun z : ℝ × ℝ => z.2 / 2) h
  · intro i t a
    cases i
    · change I (fun j => t * a j) = t ^ 2 * I a
      unfold I
      ring
    · change J (fun j => t * a j) / 2 = t ^ 3 * (J a / 2)
      unfold J
      ring

private theorem quartic_height (a : Form 4) :
    height quartic (fun i => if i then 2 else 3) a = max (|I a| ^ 3) (J a ^ 2 / 4) := by
  unfold height
  rw [Finset.sup'_congr Finset.univ_nonempty Fintype.univ_bool (fun _ _ => rfl),
    Finset.sup'_insert (Finset.singleton_nonempty false), Finset.sup'_singleton]
  change max (|J a / 2| ^ 2) (|I a| ^ 3) = max (|I a| ^ 3) (J a ^ 2 / 4)
  rw [max_comm, sq_abs]
  congr 1
  ring

end OMA.P_mo_243588

open OMA.S_mo_243588 OMA.P_mo_243588 in
theorem OMA.solution : type_of% @OMA.S_mo_243588.main := by
  refine ⟨?_, quartic_system, quartic_height⟩
  intro n ι _ _ f d e D hsystem hweights _
  obtain ⟨hinv, hhom⟩ := hsystem
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    unfold height
    simp_rw [hinv _ _ _ hab]
  · intro t a
    have hterm (i : ι) : |f i (fun j => t * a j)| ^ e i =
        |t| ^ D * |f i a| ^ e i := by
      rw [hhom, abs_mul, abs_pow, mul_pow, ← pow_mul, (hweights i).2.2]
    have hm : Monotone (fun u : ℝ => |t| ^ D * u) :=
      fun _ _ h => mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg t) _)
    unfold height
    simp_rw [hterm]
    exact (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty _ hm.map_sup).symm
  · intro a T hT
    simp only [height, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
    apply forall_congr'
    intro i
    rw [← (hweights i).2.2, pow_mul]
    exact pow_le_pow_iff_left₀ (abs_nonneg _) (pow_nonneg hT _)
      (Nat.ne_of_gt (hweights i).2.1)
