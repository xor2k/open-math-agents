import OMAStatements.S_mo_309424
open OMA.S_mo_309424

theorem OMA.solution : type_of% @OMA.S_mo_309424.main := by
  intro I J _ _ p hp ht r c q S chi embed
  classical
  have hr (i : I) : 0 ≤ r i := Finset.sum_nonneg fun j _ => hp i j
  have hc (j : J) : 0 ≤ c j := Finset.sum_nonneg fun i _ => hp i j
  have hct : ∑ j, c j = 1 := ht
  have hrt : ∑ i, r i = 1 := by
    change ∑ i, ∑ j, p i j = 1
    rw [Finset.sum_comm]
    exact ht
  have hterm (a : S) : 0 ≤ (p a.val.1 a.val.2 - q a.val)^2 / q a.val :=
    div_nonneg (sq_nonneg _) a.property.le
  have hind : chi = 0 ↔ ∀ i j, p i j = r i * c j := by
    constructor
    · intro hz i j
      by_cases hq : 0 < q (i, j)
      · let a : S := ⟨(i, j), hq⟩
        have hle : (p a.val.1 a.val.2 - q a.val)^2 / q a.val ≤ chi :=
          Finset.single_le_sum (fun b _ => hterm b) (Finset.mem_univ a)
        rw [hz] at hle
        have hzero := le_antisymm hle (hterm a)
        have hsq := (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hq)
        change (p i j - r i * c j)^2 = 0 at hsq
        rw [pow_two] at hsq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)
      · change ¬ 0 < r i * c j at hq
        have hprod : r i * c j = 0 :=
          le_antisymm (le_of_not_gt hq) (mul_nonneg (hr i) (hc j))
        rw [hprod]
        have hpr : p i j ≤ r i :=
          Finset.single_le_sum (fun b _ => hp i b) (Finset.mem_univ j)
        have hpc : p i j ≤ c j :=
          Finset.single_le_sum (fun b _ => hp b j) (Finset.mem_univ i)
        rcases mul_eq_zero.mp hprod with hi | hj
        · exact le_antisymm (hpr.trans_eq hi) (hp i j)
        · exact le_antisymm (hpc.trans_eq hj) (hp i j)
    · intro h
      change ∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val = 0
      apply Finset.sum_eq_zero
      intro a _
      have ha : p a.val.1 a.val.2 = q a.val := h a.val.1 a.val.2
      rw [ha, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
  refine ⟨?_, hind, hind.trans ?_, ?_⟩
  · rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    change ∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val =
      ∑ a : S, ‖Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val) -
        Real.sqrt (q a.val) * 1‖ ^ 2
    apply Finset.sum_congr rfl
    intro a _
    rw [Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow, Real.sq_sqrt a.property.le]
    field_simp [a.property.ne'] <;> ring
  · constructor
    · intro h
      exact ⟨r, hr, hrt, fun i j => (h i j).trans (mul_comm _ _)⟩
    · rintro ⟨v, _, _, hv⟩ i j
      have hri : r i = v i := calc
        r i = ∑ j, c j * v i := Finset.sum_congr rfl fun k _ => hv i k
        _ = v i := by rw [← Finset.sum_mul, hct, one_mul]
      rw [hri, hv, mul_comm]
  · intro l u hl hu hb
    change (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2) / u ≤
        (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val) ∧
      (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val) ≤
        (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2) / l
    constructor
    · rw [Finset.sum_div]
      exact Finset.sum_le_sum fun a _ =>
        div_le_div_of_nonneg_left (sq_nonneg _) a.property (hb a).2
    · rw [Finset.sum_div]
      exact Finset.sum_le_sum fun a _ =>
        div_le_div_of_nonneg_left (sq_nonneg _) hl (hb a).1
