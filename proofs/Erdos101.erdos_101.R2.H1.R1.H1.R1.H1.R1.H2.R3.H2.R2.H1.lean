import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2
import Mathlib

/-! The ordered-codegree double count follows the argument in
`Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R4.H2.R3.H1`. -/

open SimpleGraph.TripartiteFromTriangles
open scoped BigOperators Classical

/-- Count ordered pairs of first vertices at each common second vertex and apply
Cauchy–Schwarz to the second-vertex degrees. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2.H1 := by
  intro δ hδ
  let c : ℝ := δ ^ 2 / 6000
  have hc : 0 < c := by positivity
  refine ⟨⌈1 / c⌉₊ + 1, ?_⟩
  intro S T hN hdisj hdense _
  let n : ℝ := S.card
  have hn_large : 1 / c < n := by
    have hceil := Nat.le_ceil (1 / c)
    have hN' : (⌈1 / c⌉₊ : ℝ) + 1 ≤ n := by
      dsimp [n]
      exact_mod_cast hN
    linarith
  have hn : 0 < n := lt_trans (by positivity) hn_large
  have hcn : 1 < c * n := by simpa [mul_comm] using (div_lt_iff₀ hc).mp hn_large

  let adjacent (x y : S) : Prop := ∃ w, (x, y, w) ∈ T
  let weight (x y : S) : ℝ := if adjacent x y then 1 else 0
  let degree (y : S) : ℝ := ∑ x ∈ S.attach, weight x y
  let common (x x' : S) := S.attach.filter (fun y => adjacent x y ∧ adjacent x' y)
  have hsize : (S.attach.card : ℝ) = n := by simp [n]

  let project (e : S × S × S) : S × S := (e.1, e.2.1)
  have hinj : (T : Set (S × S × S)).InjOn project := by
    rintro ⟨x, y, w⟩ he ⟨x', y', w'⟩ he' heq
    change (x, y) = (x', y') at heq
    cases heq
    rw [hdisj.inj₂ he he']
  have himage : T.image project =
      (S.attach ×ˢ S.attach).filter (fun p => adjacent p.1 p.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_attach,
      and_self, true_and, adjacent]
    constructor
    · rintro ⟨⟨a, b, w⟩, he, heq⟩
      change (a, b) = (x, y) at heq
      cases heq
      exact ⟨w, he⟩
    · rintro ⟨w, hw⟩
      exact ⟨(x, y, w), hw, rfl⟩
  have hdegrees : (T.card : ℝ) = ∑ y ∈ S.attach, degree y := by
    rw [← Finset.card_image_of_injOn hinj, himage, Finset.card_filter]
    push_cast
    rw [Finset.sum_product, Finset.sum_comm]
  have hcommon (x x' : S) :
      ((common x x').card : ℝ) = ∑ y ∈ S.attach, weight x y * weight x' y := by
    dsimp only [common]
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : adjacent x y <;> by_cases h' : adjacent x' y <;> simp [weight, h, h']
  have hcount :
      ∑ x ∈ S.attach, ∑ x' ∈ S.attach, ((common x x').card : ℝ) =
        ∑ y ∈ S.attach, degree y ^ 2 := by
    simp_rw [hcommon]
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
    simp only [degree, pow_two, Finset.sum_mul_sum]

  by_contra! h
  have hoff (x x' : S) (hne : x ≠ x') : ((common x x').card : ℝ) < c * n :=
    h x x' hne
  have hbound (x x' : S) :
      ((common x x').card : ℝ) ≤ (if x = x' then n else 0) + c * n := by
    by_cases heq : x = x'
    · have hle : ((common x x').card : ℝ) ≤ n := by
        rw [← hsize]
        exact_mod_cast Finset.card_filter_le _ _
      simpa [heq] using hle.trans (le_add_of_nonneg_right (by positivity : 0 ≤ c * n))
    · simpa [heq] using (hoff x x' heq).le
  have hupper : ∑ y ∈ S.attach, degree y ^ 2 ≤ n * (n + n * (c * n)) := by
    rw [← hcount]
    calc
      _ ≤ ∑ x ∈ S.attach, ∑ x' ∈ S.attach, ((if x = x' then n else 0) + c * n) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => hbound x x'
      _ = ∑ _x ∈ S.attach, (n + n * (c * n)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hx, Finset.sum_const,
          nsmul_eq_mul, hsize]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hsize]

  have hcs := sq_sum_le_card_mul_sum_sq (s := S.attach) (f := degree)
  rw [hsize, ← hdegrees] at hcs
  have hdense_sq : ((δ / 54) * n ^ 2) ^ 2 ≤ (T.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdense 2
  have htotal := hdense_sq.trans (hcs.trans (mul_le_mul_of_nonneg_left hupper hn.le))
  have hgap : 2 * c ≤ (δ / 54) ^ 2 := by
    dsimp [c]
    nlinarith [sq_nonneg δ]
  have hcancel : (δ / 54) ^ 2 * n ≤ 1 + c * n := by
    apply le_of_mul_le_mul_left _ (show 0 < n ^ 3 by positivity)
    nlinarith only [htotal]
  have hgap' := mul_le_mul_of_nonneg_right hgap hn.le
  linarith
