import OMAStatements.S_mo_244255

open MeasureTheory Filter Topology
open OMA.S_mo_244255

namespace OMA.MomentProof

private theorem transCoeff (φ : ℝ → ℝ) (j k : ℤ) :
    transposeTable (coeff φ) j k =
      ∫ x : ℝ, φ x * φ (x - j) * deriv φ (x - k) := by
  unfold transposeTable coeff
  congr 1
  funext x
  ring

private theorem productIntegral {φ : ℝ → ℝ} (h : Regular φ) (j k : ℤ) :
    output (coeff φ) (coeff φ) j k = first φ j k := by
  let f : ℝ → ℝ := fun x => φ x * φ (x - j) * φ (x - k)
  let A : ℝ → ℝ := fun x => deriv φ x * φ (x - j) * φ (x - k)
  let B : ℝ → ℝ := fun x => φ x * deriv φ (x - j) * φ (x - k)
  let C : ℝ → ℝ := fun x => φ x * φ (x - j) * deriv φ (x - k)
  have hC : C = (fun x : ℝ => φ x * deriv φ (x - k) * φ (x - j)) := by
    funext x
    dsimp [C]
    ring
  have hc : Integrable C := hC ▸ (h.2 k j).2.1
  have ha : Integrable A := (h.2 j k).1
  have hb : Integrable B := (h.2 j k).2.1
  have hd (x : ℝ) : HasDerivAt f ((A + B + C) x) x := by
    have hs (i : ℤ) :
        HasDerivAt (fun y : ℝ => φ (y - i)) (deriv φ (x - i)) x := by
      have ht : HasDerivAt (fun y : ℝ => y - i) 1 x :=
        (hasDerivAt_id x).sub_const (i : ℝ)
      simpa only [Function.comp_def, mul_one] using (h.1 (x - i)).hasDerivAt.comp x ht
    have he : (A + B + C) x =
        (deriv φ x * φ (x - j) + φ x * deriv φ (x - j)) * φ (x - k) +
          (φ x * φ (x - j)) * deriv φ (x - k) := by
      simp only [Pi.add_apply, A, B, C]
      ring
    rw [he]
    have hp := ((h.1 x).hasDerivAt.mul (hs j)).mul (hs k)
    change HasDerivAt f _ x at hp
    convert hp using 1 <;> simp only [Pi.mul_apply] <;> ring
  have hi := (ha.add hb).add hc
  have hz : (∫ x, (A + B + C) x) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hd hi
      (h.2 j k).2.2.1 (h.2 j k).2.2.2
  rw [integral_add' (ha.add hb) hc, integral_add' ha hb] at hz
  change first φ j k + coeff φ j k + (∫ x, C x) = 0 at hz
  rw [← transCoeff φ j k] at hz
  change first φ j k + coeff φ j k + coeff φ k j = 0 at hz
  unfold output
  linarith

private theorem axis {φ : ℝ → ℝ} (h : Regular φ) (j : ℤ) :
    coeff φ 0 j = -(coeff φ j 0) / 2 := by
  have he : first φ j 0 = coeff φ 0 j := by
    unfold first coeff
    congr 1
    funext x
    simp
    ring
  have hp := productIntegral h j 0
  rw [he] at hp
  unfold output at hp
  linarith

private theorem zero_mem (r : ℕ) : (0 : ℤ) ∈ shifts r := by
  have hr : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  exact Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩

private theorem codedSum (r : ℕ) (g : ℤ → ℝ) :
    (∑ j ∈ shifts r, coded j * g j) = g 0 := by
  rw [Finset.sum_eq_single 0]
  · simp [coded]
  · intro j _ hj
    simp [coded, hj]
  · exact fun hn => (hn (zero_mem r)).elim

private theorem rowEq (r : ℕ) (B : Table) : row r coded B = B 0 0 :=
  codedSum r (fun j => B j 0)

private theorem normEq (r : ℕ) (w : ℤ → ℝ) (B : Table) :
    normRow r coded w B = ∑ j ∈ shifts r, w j * B j 0 := by
  unfold normRow
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc, ← Finset.mul_sum, codedSum]

private theorem transRefines {r : ℕ} {a : ℕ → ℝ} {B : Table}
    (hB : Refines r a B) : Refines r a (transposeTable B) := by
  have swap (j k : ℤ) : inside r j k → inside r k j := by
    rintro ⟨hj, hk, hab⟩
    exact ⟨hk, hj, by simpa only [abs_sub_comm k j] using hab⟩
  constructor
  · intro j k hjk
    exact hB.1 k j (fun h => hjk (swap k j h))
  · intro j k hjk
    unfold transposeTable
    rw [← hB.2 k j (swap j k hjk)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    rw [mul_right_comm (a i) (a u) (a v)]

private theorem linRefines {r : ℕ} {a : ℕ → ℝ} {B D : Table}
    (hB : Refines r a B) (hD : Refines r a D) (c d : ℝ) :
    Refines r a (fun j k => c * B j k + d * D j k) := by
  constructor
  · intro j k hjk
    simp [hB.1 j k hjk, hD.1 j k hjk]
  · intro j k hjk
    simp only [mul_add, mul_left_comm _ c, mul_left_comm _ d,
      Finset.sum_add_distrib, ← Finset.mul_sum, hB.2 j k hjk, hD.2 j k hjk]

private theorem alternatives {φ : ℝ → ℝ} (h : Regular φ)
    {r : ℕ} {a : ℕ → ℝ} {w : ℤ → ℝ} (hb : Solves r a w (coeff φ)) :
    ∃ U V : Table, Solves r a w U ∧ Solves r a w V ∧
        (∀ j, output U V j j = first φ j j) ∧
        ∃ j k, inside r j k ∧ j ≠ k ∧ output U V j k ≠ first φ j k := by
  let B := coeff φ
  let D := transposeTable B
  have hB : Refines r a B := hb.1
  have hD : Refines r a D := transRefines hB
  have h00 : B 0 0 = 0 := (rowEq r B).symm.trans hb.2.1
  have hsum : (∑ j ∈ shifts r, w j * B j 0) = 1 :=
    (normEq r w B).symm.trans hb.2.2
  have haxis (j : ℤ) : D j 0 = -(B j 0) / 2 := axis h j
  have hs (c d : ℝ) (hn : c - d / 2 = 1) :
      Solves r a w (fun j k => c * B j k + d * D j k) := by
    refine ⟨linRefines hB hD c d, ?_, ?_⟩
    · rw [rowEq]
      change c * B 0 0 + d * B 0 0 = 0
      simp [h00]
    · rw [normEq]
      change (∑ j ∈ shifts r, w j * (c * B j 0 + d * D j 0)) = 1
      simp_rw [haxis]
      calc
        _ = ∑ j ∈ shifts r, (c - d / 2) * (w j * B j 0) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 1 := by rw [← Finset.mul_sum, hsum, mul_one, hn]
  let U : Table := fun j k => (3 / 2) * B j k + 1 * D j k
  let V : Table := fun j k => (1 / 2) * B j k + (-1) * D j k
  have hex : ∃ j ∈ shifts r, B j 0 ≠ 0 := by
    by_contra! hh
    have hz : (∑ j ∈ shifts r, w j * B j 0) = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hh j hj, mul_zero])
    linarith
  obtain ⟨j, _, hj⟩ := hex
  have hin : inside r j 0 := by
    by_contra hn
    exact hj (hB.1 j 0 hn)
  refine ⟨U, V, hs (3 / 2) 1 (by norm_num), hs (1 / 2) (-1) (by norm_num), ?_, j, 0,
    hin, fun he => hj (he ▸ h00), ?_⟩
  · intro k
    rw [← productIntegral h k k]
    change -((3 / 2) * B k k + 1 * B k k) -
      ((1 / 2) * B k k + (-1) * B k k) = -B k k - B k k
    ring
  · rw [← productIntegral h j 0]
    change -((3 / 2) * B j 0 + 1 * B 0 j) -
      ((1 / 2) * B 0 j + (-1) * B j 0) ≠ -B j 0 - B 0 j
    have hj0 : B 0 j = -(B j 0) / 2 := axis h j
    intro he
    apply hj
    linarith

end OMA.MomentProof

open OMA.MomentProof

theorem OMA.solution : type_of% @OMA.S_mo_244255.main := by
  intro φ hφ
  have hm (i : ℤ) : momentZero φ i = 1 := by
    rw [momentZero, integral_sub_right_eq_self, hφ]
  refine ⟨?_, transCoeff φ, ?_⟩
  · intro i
    rw [hm]
    by_cases hi : i = 0 <;> simp [coded, hi]
  · intro r a w
    refine ⟨?_, ?_⟩
    · intro B
      exact ⟨rowEq r B, by simp [row, hm], normEq r w B, by simp [normRow, hm]⟩
    · intro h
      refine ⟨funext (fun j => funext (productIntegral h j)), ?_⟩
      by_cases hb : Solves r a w (coeff φ)
      · exact Or.inr (alternatives h hb)
      · exact Or.inl hb
