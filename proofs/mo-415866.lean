import OMAStatements.S_mo_415866

/-!
Arno's answer to MathOverflow 415866 suggests avoiding rational approximations
at successive scales. We keep separated intervals at each scale and use the
base expansion of their labels to obtain a Hölder map onto the unit interval.
-/

open Set OMA.S_mo_415866
open scoped ENNReal NNReal

namespace MO415866

noncomputable section

private def width (R : ℝ) (n : ℕ) : ℝ :=
  1 / (4 * (R ^ (n + 1)) ^ 2)

private lemma width_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < width R n := by
  unfold width
  positivity

private lemma width_mul_pow {R : ℝ} (hR : 0 < R) (n j : ℕ) :
    width R (n + j) * (R ^ j) ^ 2 = width R n := by
  unfold width
  rw [show n + j + 1 = n + 1 + j by omega, pow_add, mul_pow]
  field_simp [hR.ne']

private lemma width_le {R : ℝ} (hR : 1 < R) (n : ℕ) : width R (n + 1) ≤ width R n := by
  have hR₀ : 0 < R := zero_lt_one.trans hR
  rw [← width_mul_pow hR₀ n 1, pow_one]
  exact le_mul_of_one_le_right (width_pos hR₀ _).le (one_le_pow₀ hR.le)

private lemma radius_le {R : ℝ} (hR : 0 < R) {n q : ℕ} (hq : R ^ n ≤ (q : ℝ)) :
    (width R 1 / 4) / (q : ℝ) ^ 2 ≤ width R (n + 1) / 4 := by
  have hq₀ : (0 : ℝ) < q := (pow_pos hR _).trans_le hq
  apply (div_le_iff₀ (sq_pos_of_pos hq₀)).2
  calc
    width R 1 / 4 = (width R (n + 1) / 4) * (R ^ n) ^ 2 := by
      rw [Nat.add_comm n 1, div_mul_eq_mul_div, width_mul_pow hR]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2)
      (div_nonneg (width_pos hR _).le (by norm_num))

/-- Distinct fractions have a nonzero integer as their cross-multiplied difference. -/
private lemma fraction_gap {p p' : ℤ} {q q' : ℕ} (hq : (0 : ℝ) < q) (hq' : (0 : ℝ) < q')
    (h : (p : ℝ) / q ≠ (p' : ℝ) / q') :
    1 / ((q : ℝ) * q') ≤ |(p : ℝ) / q - (p' : ℝ) / q'| := by
  let d : ℤ := p * q' - p' * q
  have heq : (p : ℝ) / q - (p' : ℝ) / q' = (d : ℝ) / ((q : ℝ) * q') := by
    push_cast [d]
    field_simp [hq.ne', hq'.ne']
  have hd : d ≠ 0 := by
    intro hd
    apply h
    exact sub_eq_zero.mp (by simpa [hd] using heq)
  have hd₁ : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  rw [heq, abs_div, abs_of_pos (mul_pos hq hq')]
  exact div_le_div_of_nonneg_right hd₁ (mul_pos hq hq').le

private lemma band_gap {R : ℝ} {n : ℕ} {p p' : ℤ} {q q' : ℕ}
    (hq : (0 : ℝ) < q) (hq' : (0 : ℝ) < q')
    (hu : (q : ℝ) < R ^ (n + 1)) (hu' : (q' : ℝ) < R ^ (n + 1))
    (h : (p : ℝ) / q ≠ (p' : ℝ) / q') :
    4 * width R n ≤ |(p : ℝ) / q - (p' : ℝ) / q'| := by
  calc
    _ = 1 / (R ^ (n + 1)) ^ 2 := by unfold width; ring
    _ ≤ 1 / ((q : ℝ) * q') := by
      apply one_div_le_one_div_of_le (mul_pos hq hq')
      rw [sq]
      exact mul_le_mul hu.le hu'.le hq'.le ((hq.trans hu).le)
    _ ≤ _ := fraction_gap hq hq' h

private def candidate (a w : ℝ) {m : ℕ} (i : Fin (m + 1)) : ℝ :=
  a + 2 * (i.val : ℝ) * w

private lemma candidate_subset {a w W : ℝ} {m : ℕ} (hw : 0 < w)
    (h : (2 * (m : ℝ) + 1) * w ≤ W) (i : Fin (m + 1)) :
    Icc (candidate a w i) (candidate a w i + w) ⊆ Icc a (a + W) := by
  rintro x ⟨hl, hu⟩
  have hi : (i.val : ℝ) ≤ m := by exact_mod_cast (show i.val ≤ m by omega)
  have hmul := mul_le_mul_of_nonneg_right hi hw.le
  have hnon := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hw.le
  dsimp [candidate] at hl hu
  exact ⟨by linarith, by linarith⟩

private lemma candidate_gap {a w : ℝ} {m : ℕ} {i j : Fin (m + 1)} {x y : ℝ}
    (hw : 0 < w) (hij : i ≠ j)
    (hx : x ∈ Icc (candidate a w i) (candidate a w i + w))
    (hy : y ∈ Icc (candidate a w j) (candidate a w j + w)) :
    w ≤ |x - y| := by
  have ordered (i j : Fin (m + 1)) (x y : ℝ) (h : i < j)
      (hx : x ≤ candidate a w i + w) (hy : candidate a w j ≤ y) :
      w ≤ |x - y| := by
    have h' : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from h)
    have hmul := mul_le_mul_of_nonneg_right h' hw.le
    dsimp [candidate] at hx hy
    rw [abs_sub_comm]
    exact (show w ≤ y - x by linarith).trans (le_abs_self _)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered i j x y h hx.2 hy.1
  · rw [abs_sub_comm]
    exact ordered j i y x h hy.2 hx.1

private lemma omit_index {m : ℕ} {bad : Fin (m + 1) → Prop}
    (h : ∀ i j, bad i → bad j → i = j) :
    ∃ f : Fin m ↪ Fin (m + 1), ∀ i, ¬ bad (f i) := by
  classical
  by_cases hex : ∃ j, bad j
  · obtain ⟨j, hj⟩ := hex
    exact ⟨⟨j.succAbove, Fin.succAbove_right_injective⟩,
      fun i hi => j.succAbove_ne i (h _ _ hi hj)⟩
  · exact ⟨⟨Fin.castSucc, Fin.castSucc_injective m⟩, fun i hi => hex ⟨_, hi⟩⟩

private structure Children (R : ℝ) (m n : ℕ) (a : ℝ) where
  left : Fin m → ℝ
  nested : ∀ i, Icc (left i) (left i + width R (n + 1)) ⊆ Icc a (a + width R n)
  gap : ∀ {i j}, i ≠ j → ∀ {x y},
    x ∈ Icc (left i) (left i + width R (n + 1)) →
    y ∈ Icc (left j) (left j + width R (n + 1)) → width R (n + 1) ≤ |x - y|
  avoids : ∀ i x, x ∈ Icc (left i) (left i + width R (n + 1)) →
    ∀ (p : ℤ) (q : ℕ), R ^ n ≤ (q : ℝ) → (q : ℝ) < R ^ (n + 1) →
      width R (n + 1) / 4 < |x - (p : ℝ) / q|

/-- Among the spaced candidate children, at most one meets a forbidden neighborhood. -/
private lemma children_exist {R : ℝ} {m : ℕ} (hR : 1 < R) (hm : 2 * (m : ℝ) + 1 ≤ R ^ 2)
    (n : ℕ) (a : ℝ) : Nonempty (Children R m n a) := by
  let w := width R (n + 1)
  let W := width R n
  let I : Fin (m + 1) → Set ℝ := fun i => Icc (candidate a w i) (candidate a w i + w)
  let bad (i : Fin (m + 1)) : Prop :=
    ∃ x ∈ I i, ∃ (p : ℤ) (q : ℕ), R ^ n ≤ (q : ℝ) ∧ (q : ℝ) < R ^ (n + 1) ∧
      |x - (p : ℝ) / q| ≤ w / 4
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hw : 0 < w := width_pos hR₀ _
  have hwW : w ≤ W := width_le hR n
  have hsub (i : Fin (m + 1)) : I i ⊆ Icc a (a + W) := by
    apply candidate_subset hw _ i
    calc
      _ ≤ R ^ 2 * w := mul_le_mul_of_nonneg_right hm hw.le
      _ = W := by rw [mul_comm]; simpa [w, W] using width_mul_pow hR₀ n 1
  have hunique (i j : Fin (m + 1)) (hi : bad i) (hj : bad j) : i = j := by
    rcases hi with ⟨x, hx, p, q, hlo, hhi, habs⟩
    rcases hj with ⟨y, hy, p', q', hlo', hhi', habs'⟩
    have hxP := hsub i hx
    have hyP := hsub j hy
    have hq : (0 : ℝ) < q := (pow_pos hR₀ _).trans_le hlo
    have hq' : (0 : ℝ) < q' := (pow_pos hR₀ _).trans_le hlo'
    have hrat : (p : ℝ) / q = (p' : ℝ) / q' := by
      by_contra hne
      have hl := band_gap hq hq' hhi hhi' hne
      change 4 * W ≤ _ at hl
      have hclose : |(p : ℝ) / q - (p' : ℝ) / q'| ≤ W + w / 2 := by
        have hx' := abs_le.mp habs
        have hy' := abs_le.mp habs'
        exact abs_le.mpr ⟨by linarith [hxP.1, hyP.2, hx'.2, hy'.1],
          by linarith [hxP.2, hyP.1, hx'.1, hy'.2]⟩
      linarith
    by_contra hij
    have hgap := candidate_gap hw hij hx hy
    rw [hrat] at habs
    have hclose : |x - y| ≤ w / 2 := by
      have hx' := abs_le.mp habs
      have hy' := abs_le.mp habs'
      exact abs_le.mpr ⟨by linarith [hx'.1, hy'.2], by linarith [hx'.2, hy'.1]⟩
    linarith
  obtain ⟨f, hf⟩ := omit_index hunique
  refine ⟨⟨fun i => candidate a w (f i), fun i => hsub (f i), ?_, ?_⟩⟩
  · intro i j hij x y hx hy
    exact candidate_gap hw (f.injective.ne hij) hx hy
  · exact fun i x hx p q hlo hhi => lt_of_not_ge fun h => hf i ⟨x, hx, p, q, hlo, hhi, h⟩


private def children {R : ℝ} {m : ℕ} (hR : 1 < R) (hm : 2 * (m : ℝ) + 1 ≤ R ^ 2)
    (n : ℕ) (a : ℝ) : Children R m n a :=
  Classical.choice (children_exist hR hm n a)

section Branches

variable {R : ℝ} {m : ℕ} (hR : 1 < R) (hm : 2 * (m : ℝ) + 1 ≤ R ^ 2)

private def leftEndpoint (u : ℕ → Fin m) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (children hR hm n (leftEndpoint u n)).left (u n)

private def interval (u : ℕ → Fin m) (n : ℕ) : Set ℝ :=
  Icc (leftEndpoint hR hm u n) (leftEndpoint hR hm u n + width R n)

private lemma interval_succ_subset (u : ℕ → Fin m) (n : ℕ) :
    interval hR hm u (n + 1) ⊆ interval hR hm u n :=
  (children hR hm n (leftEndpoint hR hm u n)).nested (u n)

private def branchPoint (u : ℕ → Fin m) : ℝ :=
  ⨆ n, leftEndpoint hR hm u n

/-- The supremum of the left endpoints belongs to each interval of the branch. -/
private lemma branchPoint_mem (u : ℕ → Fin m) (n : ℕ) :
    branchPoint hR hm u ∈ interval hR hm u n := by
  have hnested : Antitone (interval hR hm u) :=
    antitone_nat_of_succ_le (interval_succ_subset hR hm u)
  have hleft (i : ℕ) : leftEndpoint hR hm u i ∈ interval hR hm u i :=
    left_mem_Icc.mpr (le_add_of_nonneg_right (width_pos (zero_lt_one.trans hR) i).le)
  have hbound : BddAbove (range (leftEndpoint hR hm u)) := by
    refine ⟨leftEndpoint hR hm u 0 + width R 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (hnested (Nat.zero_le i) (hleft i)).2
  change leftEndpoint hR hm u n ≤ branchPoint hR hm u ∧
    branchPoint hR hm u ≤ leftEndpoint hR hm u n + width R n
  refine ⟨le_ciSup hbound n, ciSup_le fun i => ?_⟩
  rcases le_total n i with h | h
  · exact (hnested h (hleft i)).2
  · exact (hnested h (hleft n)).1.trans (hleft n).2

private lemma branchPoint_badlyApproximable (u : ℕ → Fin m) :
    branchPoint hR hm u ∈ BadlyApproximable := by
  have hR₀ : 0 < R := zero_lt_one.trans hR
  refine ⟨width R 1 / 4, div_pos (width_pos hR₀ _) (by norm_num), ?_⟩
  intro p q hq
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hq₁ hR
  have hx := branchPoint_mem hR hm u (n + 1)
  exact (radius_le hR₀ hlo).trans_lt
    ((children hR hm n (leftEndpoint hR hm u n)).avoids (u n) _ hx p q hlo hhi)

private lemma leftEndpoint_eq_of_prefix {u v : ℕ → Fin m} {n : ℕ}
    (h : ∀ i < n, u i = v i) : leftEndpoint hR hm u n = leftEndpoint hR hm v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [leftEndpoint, leftEndpoint, ih (fun i hi => h i (by omega)), h n (by omega)]

private lemma first_split {u v : ℕ → Fin m} (h : u ≠ v) :
    ∃ n, (∀ i < n, u i = v i) ∧ width R (n + 1) ≤ |branchPoint hR hm u - branchPoint hR hm v| := by
  classical
  have hex : ∃ n, u n ≠ v n := by
    by_contra! hsame
    exact h (funext hsame)
  let n := Nat.find hex
  have hd : u n ≠ v n := Nat.find_spec hex
  have hpre : ∀ i < n, u i = v i := fun i hi => not_not.mp (Nat.find_min hex hi)
  have he := leftEndpoint_eq_of_prefix hR hm hpre
  have hx := branchPoint_mem hR hm u (n + 1)
  have hy := branchPoint_mem hR hm v (n + 1)
  simp only [interval, leftEndpoint] at hx hy
  rw [← he] at hy
  exact ⟨n, hpre, (children hR hm n _).gap hd hx hy⟩

private lemma branchPoint_injective : Function.Injective (branchPoint hR hm) := by
  intro u v he
  by_contra h
  obtain ⟨n, -, hn⟩ := first_split hR hm h
  rw [he, sub_self, abs_zero] at hn
  exact (width_pos (zero_lt_one.trans hR) _).not_ge hn

end Branches


private lemma width_rpow {R : ℝ} (hR : 0 < R) {r : ℝ} {m : ℕ}
    (hm : (R ^ 2) ^ r = (m : ℝ)) (n : ℕ) :
    ((m : ℝ) ^ n)⁻¹ = ((width R 1) ^ r)⁻¹ * (width R (n + 1)) ^ r := by
  have hm' : ((R ^ n) ^ 2) ^ r = (m : ℝ) ^ n := calc
    _ = ((R ^ 2) ^ n) ^ r := by rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    _ = _ := by
      rw [← Real.rpow_natCast_mul (sq_nonneg R), mul_comm (n : ℝ) r,
        Real.rpow_mul_natCast (sq_nonneg R), hm]
  have hw := width_mul_pow hR 1 n
  rw [Nat.add_comm 1 n] at hw
  have he : (width R (n + 1) * (R ^ n) ^ 2) ^ r = (width R 1) ^ r := congrArg (· ^ r) hw
  rw [Real.mul_rpow (width_pos hR _).le (sq_nonneg _), hm'] at he
  rw [← he, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos (width_pos hR _) r).ne', mul_one]

/-- At the first differing label, the two branch points are separated by a child width,
while the base-(m) digit values differ by at most (m^{-n}) after (n) common labels. -/
private lemma dimension_bound {R : ℝ} {m : ℕ} (hR : 1 < R) (hm : 1 < m)
    (hspace : 2 * (m : ℝ) + 1 ≤ R ^ 2) {r : ℝ≥0} (hr : 0 < r)
    (hpow : (R ^ 2) ^ (r : ℝ) = (m : ℝ)) :
    (r : ℝ≥0∞) ≤ dimH BadlyApproximable := by
  have hR₀ : 0 < R := zero_lt_one.trans hR
  let X := range (branchPoint hR hspace)
  have : Nonempty (ℕ → Fin m) := ⟨fun _ => ⟨0, zero_lt_one.trans hm⟩⟩
  let F : ℝ → ℝ := Real.ofDigits ∘ Function.invFun (branchPoint hR hspace)
  have hF (u : ℕ → Fin m) : F (branchPoint hR hspace u) = Real.ofDigits u :=
    congrArg Real.ofDigits (Function.leftInverse_invFun (branchPoint_injective hR hspace) u)
  let C : ℝ≥0 := ⟨((width R 1) ^ (r : ℝ))⁻¹,
    inv_nonneg.mpr (Real.rpow_nonneg (width_pos hR₀ _).le _)⟩
  have hHolder : HolderOnWith C r F X := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    by_cases huv : u = v
    · subst v
      simp
    obtain ⟨n, hpre, hgap⟩ := first_split hR hspace huv
    simp only [edist_dist, Real.dist_eq, hF]
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) r.coe_nonneg,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((m : ℝ) ^ n)⁻¹ := Real.abs_ofDigits_sub_ofDigits_le hpre
      _ = (C : ℝ) * (width R (n + 1)) ^ (r : ℝ) := width_rpow hR₀ hpow n
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (width_pos hR₀ _).le hgap r.coe_nonneg) C.coe_nonneg
  have hI : Icc (0 : ℝ) 1 ⊆ F '' X := by
    intro y hy
    obtain ⟨u, -, hu⟩ := Real.ofDigits_SurjOn hm hy
    exact ⟨branchPoint hR hspace u, mem_range_self u, (hF u).trans hu⟩
  have hunit : dimH (Icc (0 : ℝ) 1) = 1 := by
    rw [← segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)]
    exact Real.dimH_segment zero_ne_one
  have hdiv : 1 ≤ dimH X / (r : ℝ≥0∞) := by
    rw [← hunit]
    exact (dimH_mono hI).trans (hHolder.dimH_image_le hr)
  have hmul : (1 : ℝ≥0∞) * r ≤ dimH X :=
    (ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hr.ne'))
      (Or.inl ENNReal.coe_ne_top)).1 hdiv
  rw [one_mul] at hmul
  exact hmul.trans (dimH_mono (by rintro _ ⟨u, rfl⟩; exact branchPoint_badlyApproximable hR hspace u))

private def exponent (k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / ((k : ℝ≥0) + 1)

private lemma exponent_coe (k : ℕ) : (exponent k : ℝ) = (k : ℝ) / ((k : ℝ) + 1) := by
  simp [exponent]

private lemma exponent_le_dimH (k : ℕ) (hk : 0 < k) :
    (exponent k : ℝ≥0∞) ≤ dimH BadlyApproximable := by
  let R : ℝ := 2 ^ (k + 1)
  let m : ℕ := 4 ^ k
  have hR : 1 < R := one_lt_pow₀ (by norm_num) (by omega)
  have hm : 1 < m := one_lt_pow₀ (by norm_num) hk.ne'
  have hR₂ : R ^ 2 = (4 : ℝ) ^ (k + 1) := by
    dsimp [R]
    rw [← pow_mul, Nat.mul_comm (k + 1) 2, pow_mul]
    norm_num
  have hmR : (m : ℝ) = (4 : ℝ) ^ k := by simp [m]
  have hspace : 2 * (m : ℝ) + 1 ≤ R ^ 2 := by
    rw [hR₂, pow_succ, ← hmR]
    have hmR' : (1 : ℝ) ≤ m := by exact_mod_cast hm.le
    linarith
  have hr : 0 < exponent k := by unfold exponent; positivity
  have hpow : (R ^ 2) ^ (exponent k : ℝ) = (m : ℝ) := by
    rw [hR₂, ← Real.rpow_natCast_mul (by norm_num)]
    have he : ((k + 1 : ℕ) : ℝ) * (exponent k : ℝ) = (k : ℝ) := by
      rw [exponent_coe, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [he, Real.rpow_natCast, hmR]
  exact dimension_bound hR hm hspace hr hpow

end
end MO415866

theorem OMA.solution : type_of% @OMA.S_mo_415866.main := by
  have hupper : dimH BadlyApproximable ≤ 1 :=
    (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
  refine le_antisymm hupper ?_
  by_contra! h
  have hfinite : dimH BadlyApproximable ≠ ⊤ := (h.trans ENNReal.one_lt_top).ne
  let s := (dimH BadlyApproximable).toReal
  have hs : s < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal hfinite ENNReal.one_ne_top).2 h
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - s))
  have hkpos : 0 < k := by
    exact_mod_cast ((div_pos one_pos (sub_pos.mpr hs)).trans hk)
  have hlt : s < (MO415866.exponent k : ℝ) := by
    rw [MO415866.exponent_coe]
    apply (lt_div_iff₀ (by positivity)).2
    have := (div_lt_iff₀ (sub_pos.mpr hs)).1 hk
    linarith
  have hle := ENNReal.toReal_mono hfinite (MO415866.exponent_le_dimH k hkpos)
  rw [ENNReal.coe_toReal] at hle
  exact hlt.not_ge hle
