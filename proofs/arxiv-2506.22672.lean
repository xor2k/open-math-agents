import OMAStatements.S_arxiv_2506_22672

open scoped BigOperators InnerProductSpace
open OMA.S_arxiv_2506_22672

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem diagonal_nonneg (F : Flag (V := V)) (hg : GriffithsSemipositive F)
    {a b : V} (ha : a ∈ F.positive) (hb : b ∈ F.positive) :
    0 ≤ (F.curvature a a b b).re := by
  classical
  simpa [Pi.single_apply, apply_ite, mul_ite, ite_mul, ha, hb] using
    hg (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ))

private theorem difference_root (F : Flag (V := V)) (hq : QuasiKahler F)
    (hg : GriffithsSemipositive F) {a b : V} (ha : a ∈ F.positive) (hb : b ∈ F.positive)
    (hs : a + b ∈ F.roots) (hw : F.centralWeight (a + b) ≠ 0) : a - b ∈ F.roots := by
  by_contra hd
  have hma := F.metric_pos a (F.positive_roots a ha).1 (F.positive_roots a ha).2
  have hmb := F.metric_pos b (F.positive_roots b hb).1 (F.positive_roots b hb).2
  have hfactor : diagonalFactor F.positive F.metric a b < 1 := by
    unfold diagonalFactor
    split_ifs with hp
    · rw [hq a ha b hb hp]
      exact (div_lt_one (add_pos hma hmb)).2 (lt_add_of_pos_left _ hma)
    · exact zero_lt_one
  have hcurv := diagonal_nonneg F hg ha hb
  rw [F.curvature_eq a ha b hb hs hw hd] at hcurv
  exact (not_lt_of_ge hcurv) (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr hfactor) (F.bracket_pos a ha b hb hs hw)) hmb)

private theorem lengthSquared_neg (a : V) : lengthSquared (-a) = lengthSquared a := by
  simp [lengthSquared]

private theorem lengthSquared_sub (a b : V) :
    lengthSquared (a - b) = 2 * lengthSquared a + 2 * lengthSquared b - lengthSquared (a + b) := by
  simp only [lengthSquared, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]
  ring

private theorem long_difference_not_positive (F : Flag (V := V)) (hq : QuasiKahler F)
    (hg : GriffithsSemipositive F) {a b : V} (ha : a ∈ F.positive) (hb : b ∈ F.positive)
    (hla : lengthSquared a = F.shortLengthSquared) (hlb : lengthSquared b = F.shortLengthSquared)
    (hld : lengthSquared (a - b) = 3 * F.shortLengthSquared) : a - b ∉ F.positive := by
  intro hd
  have hs : (a - b) + b ∈ F.positive := by rwa [sub_add_cancel]
  have ⟨hr, hw⟩ := F.positive_roots _ hs
  have hbound := (F.root_bounds _ (difference_root F hq hg hd hb hr hw)).2
  rw [lengthSquared_sub, sub_add_cancel, hld, hlb, hla] at hbound
  linarith [F.short_pos]

private theorem weight_eq_of_long_difference (F : Flag (V := V)) (hq : QuasiKahler F)
    (hg : GriffithsSemipositive F) {a b : V} (ha : a ∈ F.positive) (hb : b ∈ F.positive)
    (hla : lengthSquared a = F.shortLengthSquared) (hlb : lengthSquared b = F.shortLengthSquared)
    (hd : a - b ∈ F.roots) (hld : lengthSquared (a - b) = 3 * F.shortLengthSquared) :
    F.centralWeight a = F.centralWeight b := by
  by_contra hw
  have hw' : F.centralWeight (a - b) ≠ 0 := by
    simpa only [map_sub, sub_ne_zero] using hw
  rcases F.orientation _ hd hw' with hp | hp
  · exact long_difference_not_positive F hq hg ha hb hla hlb hld hp
  · have hl : lengthSquared (b - a) = 3 * F.shortLengthSquared := by
      rwa [← neg_sub a b, lengthSquared_neg]
    exact long_difference_not_positive F hq hg hb ha hlb hla hl (by simpa only [neg_sub] using hp)

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22672.main := by
  intro V _ _ F hq hg a ha b hb hs hw
  by_contra hab
  let c := -(a + b)
  have hc : c ∈ F.positive := (F.orientation _ hs hw).resolve_left hab
  have habc : a + b = -c := by simp [c]
  have hbca : b + c = -a := by
    dsimp [c]
    abel
  have hcab : c + a = -b := by
    dsimp [c]
    abel
  have diff_root {x y z : V} (hx : x ∈ F.positive) (hy : y ∈ F.positive)
      (hz : z ∈ F.positive) (hsum : x + y = -z) : x - y ∈ F.roots := by
    obtain ⟨hr, hw⟩ := F.positive_roots _ hz
    exact difference_root F hq hg hx hy (hsum ▸ F.roots_neg _ hr)
      (by rw [hsum, map_neg, neg_ne_zero]; exact hw)
  have hdab := diff_root ha hb hc habc
  have hdbc := diff_root hb hc ha hbca
  have hdca := diff_root hc ha hb hcab
  have length_diff {x y z : V} (hsum : x + y = -z) :
      lengthSquared (x - y) = 2 * lengthSquared x + 2 * lengthSquared y - lengthSquared z := by
    rw [lengthSquared_sub, hsum, lengthSquared_neg]
  -- The three squared difference lengths sum to three times the sum of the squared root lengths.
  have hsum : lengthSquared a + lengthSquared b + lengthSquared c ≤ 3 * F.shortLengthSquared := by
    linarith only [length_diff habc, length_diff hbca, length_diff hcab,
      (F.root_bounds _ hdab).2, (F.root_bounds _ hdbc).2, (F.root_bounds _ hdca).2]
  have hla := (F.root_bounds _ (F.positive_roots _ ha).1).1
  have hlb := (F.root_bounds _ (F.positive_roots _ hb).1).1
  have hlc := (F.root_bounds _ (F.positive_roots _ hc).1).1
  have hsa : lengthSquared a = F.shortLengthSquared := by linarith only [hsum, hla, hlb, hlc]
  have hsb : lengthSquared b = F.shortLengthSquared := by linarith only [hsum, hla, hlb, hlc]
  have hsc : lengthSquared c = F.shortLengthSquared := by linarith only [hsum, hla, hlb, hlc]
  have hwab := weight_eq_of_long_difference F hq hg ha hb hsa hsb hdab (by
    rw [length_diff habc, hsa, hsb, hsc]
    ring)
  have hwbc := weight_eq_of_long_difference F hq hg hb hc hsb hsc hdbc (by
    rw [length_diff hbca, hsa, hsb, hsc]
    ring)
  have hweight := congrArg F.centralWeight habc
  rw [map_add, map_neg] at hweight
  exact (F.positive_roots _ ha).2 (by linarith only [hwab, hwbc, hweight])
