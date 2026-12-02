import OMAStatements.S_arxiv_1902_09203
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
For `g = -x³ + x²v - xv² + u`, the fast derivative is `-2x² - (x-v)²`,
so the origin is the sole fold. For a positive scalar `c`, the printed
test at this point gives `W(cg) = 6c² - 2c`. The fields `g` and `g/3` have
the same versal dimensions, while only `g` passes the printed test.
-/

open OMA.S_arxiv_1902_09203 OMA.S_arxiv_1902_09203.Classification
  OMA.S_arxiv_1902_09203.Jets Set
open scoped ContDiff

namespace OMA.ArXiv190209203

noncomputable section

private def fastDef (x : ℝ) : ℝ := x ^ 2 - 4
private def slowDef (y : Plane) : ℝ := y.1 ^ 2 + y.2 ^ 2 - 1

private lemma deriv_fastDef (x : ℝ) : deriv fastDef x = 2 * x := by
  change deriv (fun z : ℝ => z ^ 2 - 4) x = 2 * x
  rw [deriv_sub_const]
  simp (disch := fun_prop)

private lemma slowDef_bounds (y : Plane) (hy : slowDef y ≤ 0) :
    |y.1| ≤ 1 ∧ |y.2| ≤ 1 := by
  unfold slowDef at hy
  constructor <;> apply abs_le_of_sq_le_sq _ (by norm_num)
  · nlinarith [sq_nonneg y.2]
  · nlinarith [sq_nonneg y.1]

private def cylinder : Region where
  fastDef := fastDef
  slowDef := slowDef
  smoothFast := by unfold fastDef; fun_prop
  smoothSlow := by unfold slowDef; fun_prop
  compactFast := by
    refine (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).of_isClosed_subset
      (isClosed_le (by unfold fastDef; fun_prop) continuous_const) ?_
    intro x hx
    exact abs_le.mp (abs_le_of_sq_le_sq (by dsimp [fastDef] at hx; linarith)
      (by norm_num : (0 : ℝ) ≤ 2))
  compactSlow := by
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) |>.of_isClosed_subset
        (isClosed_le (by unfold slowDef; fun_prop) continuous_const) ?_
    intro y hy
    exact ⟨abs_le.mp (slowDef_bounds y hy).1, abs_le.mp (slowDef_bounds y hy).2⟩
  hasFastInterior := ⟨0, by norm_num [fastDef]⟩
  hasSlowInterior := ⟨0, by norm_num [slowDef]⟩
  regularFast := by
    intro x hx hn
    rw [deriv_fastDef] at hn
    have hx0 : x = 0 := by linarith
    norm_num [fastDef, hx0] at hx
  regularSlow := by
    intro y hy hn
    have hu : deriv (fun u : ℝ => slowDef (u, y.2)) y.1 = 2 * y.1 := by
      simp (disch := fun_prop) [slowDef]
    have hv : deriv (fun v : ℝ => slowDef (y.1, v)) y.2 = 2 * y.2 := by
      simp (disch := fun_prop) [slowDef]
    rw [hu, hv] at hn
    have hu0 : 2 * y.1 = 0 := congrArg Prod.fst hn
    have hv0 : 2 * y.2 = 0 := congrArg Prod.snd hn
    have h1 : y.1 = 0 := by linarith
    have h2 : y.2 = 0 := by linarith
    norm_num [slowDef, h1, h2] at hy

private def base (p : State) : ℝ := -p.1 ^ 3 + p.1 ^ 2 * p.2.2 - p.1 * p.2.2 ^ 2 + p.2.1
private def field (c : ℝ) : FastField := fun p => c * base p

private lemma dx_field (c : ℝ) (p : State) :
    dx (field c) p = c * (-3 * p.1 ^ 2 + 2 * p.1 * p.2.2 - p.2.2 ^ 2) := by
  simp (disch := fun_prop) [dx, field, base]

private lemma dxx_field (c : ℝ) (p : State) :
    dx (dx (field c)) p = c * (-6 * p.1 + 2 * p.2.2) := by
  change deriv (fun x => dx (field c) (x, p.2)) p.1 = _
  simp (disch := fun_prop) [dx_field, -mul_eq_mul_left_iff]
  ring

private lemma dxxx_field (c : ℝ) (p : State) : dx (dx (dx (field c))) p = -6 * c := by
  change deriv (fun x => dx (dx (field c)) (x, p.2)) p.1 = _
  simp (disch := fun_prop) [dxx_field]
  ring

private lemma du_field (c : ℝ) (p : State) : du (field c) p = c := by
  simp (disch := fun_prop) [du, field, base]

private lemma dv_field (c : ℝ) (p : State) :
    dv (field c) p = c * (p.1 ^ 2 - 2 * p.1 * p.2.2) := by
  simp (disch := fun_prop) [dv, field, base, -mul_eq_mul_left_iff]
  ring

private lemma du_dx_field (c : ℝ) (p : State) : du (dx (field c)) p = 0 := by
  change deriv (fun u => dx (field c) (p.1, u, p.2.2)) p.2.1 = _
  simp [dx_field]

private lemma dv_dx_field (c : ℝ) (p : State) :
    dv (dx (field c)) p = c * (2 * p.1 - 2 * p.2.2) := by
  change deriv (fun v => dx (field c) (p.1, p.2.1, v)) p.2.2 = _
  simp (disch := fun_prop) [dx_field]

private lemma dv_dv_dx_field (c : ℝ) (p : State) :
    dv (dv (dx (field c))) p = -2 * c := by
  change deriv (fun v => dv (dx (field c)) (p.1, p.2.1, v)) p.2.2 = _
  simp (disch := fun_prop) [dv_dx_field]
  ring

private lemma dv_dxx_field (c : ℝ) (p : State) : dv (dx (dx (field c))) p = 2 * c := by
  change deriv (fun v => dx (dx (field c)) (p.1, p.2.1, v)) p.2.2 = _
  simp (disch := fun_prop) [dxx_field]
  ring

private lemma fold_point {c : ℝ} (hc : 0 < c) {p : State} (hp : Fold (field c) p) : p = 0 := by
  rcases p with ⟨x, u, v⟩
  obtain ⟨hg, hd⟩ := hp
  rw [dx_field, mul_eq_zero] at hd
  have h := hd.resolve_left hc.ne'
  dsimp at h
  have hx : x = 0 := by
    have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg (x - v)]
    exact sq_eq_zero_iff.mp hx2
  have hv : v = 0 := by
    rw [hx] at h
    have hv2 : v ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hv2
  have hu : u = 0 := by simpa [field, base, hx, hv, hc.ne'] using hg
  simp [hx, hu, hv]

private lemma admissible_field {c : ℝ} (hc : 0 < c) : Admissible cylinder (field c) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold field base
    fun_prop
  · intro x hx y hy
    change fastDef x = 0 at hx
    have hx' : x = -2 ∨ x = 2 := by
      have h : (x + 2) * (x - 2) = 0 := by unfold fastDef at hx; nlinarith
      rcases mul_eq_zero.mp h with h | h <;> [left; right] <;> linarith
    change slowDef y ≤ 0 at hy
    obtain ⟨⟨hu₁, hu₂⟩, ⟨hv₁, hv₂⟩⟩ :=
      And.imp abs_le.mp abs_le.mp (slowDef_bounds y hy)
    change field c (x, y) * deriv fastDef x < 0
    rw [deriv_fastDef]
    rcases hx' with rfl | rfl
    · apply mul_neg_of_pos_of_neg _ (by norm_num)
      apply mul_pos hc
      simp only [base]
      nlinarith [sq_nonneg y.2]
    · apply mul_neg_of_neg_of_pos _ (by norm_num)
      apply mul_neg_of_pos_of_neg hc
      simp only [base]
      nlinarith [sq_nonneg y.2]
  · intro x _ y hy hg hd
    have hp : ((x, y) : State) = 0 := fold_point hc ⟨hg, hd⟩
    have hy0 : y = 0 := congrArg Prod.snd hp
    change slowDef y = 0 at hy
    norm_num [hy0, slowDef] at hy

private lemma cofold_point {c : ℝ} (hc : 0 < c) {y : Plane} {p : State}
    (hp : p ∈ cofold cylinder (field c) y) : p = 0 ∧ y = 0 := by
  have h := fold_point hc hp.2.2
  exact ⟨h, hp.2.1.symm.trans (congrArg Prod.snd h)⟩

private lemma zero_cofold (c : ℝ) : (0 : State) ∈ cofold cylinder (field c) 0 := by
  change (fastDef 0 ≤ 0 ∧ slowDef 0 ≤ 0) ∧ (0 : Plane) = 0 ∧ Fold (field c) 0
  norm_num [fastDef, slowDef, Fold, field, base, dx_field]

private lemma cofold_zero {c : ℝ} (hc : 0 < c) : cofold cylinder (field c) 0 = {0} := by
  ext p
  rw [mem_singleton_iff]
  exact ⟨fun hp => (cofold_point hc hp).1, fun h => h.symm ▸ zero_cofold c⟩

private lemma singleton_cofold_point {c : ℝ} (hc : 0 < c) {y : Plane} {p : State}
    (h : cofold cylinder (field c) y = {p}) : p = 0 ∧ y = 0 := by
  apply cofold_point hc (y := y)
  rw [h]
  simp

private lemma cofold_subsingleton {c : ℝ} (hc : 0 < c) (y : Plane) :
    (cofold cylinder (field c) y).Subsingleton :=
  fun _ hp _ hq => (cofold_point hc hp).1.trans (cofold_point hc hq).1.symm

private lemma cusp_at_zero (c : ℝ) :
    dx (dx (field c)) (0 : State) = 0 ∧
      dot (perp (gradY (field c) 0)) (gradY (dx (field c)) 0) = 0 := by
  norm_num [dxx_field, dot, perp, gradY, du_dx_field, dv_dx_field]

/-- The two terms in the printed test have different degrees under positive rescaling. -/
private lemma W_field {c : ℝ} (hc : 0 < c) : publishedW (field c) 0 = 6 * c ^ 2 - 2 * c := by
  have hsqrt : Real.sqrt (c * c) = c := by rw [← pow_two, Real.sqrt_sq hc.le]
  have ht : unitPerp (field c) 0 = (0, 1) := by
    simp [unitPerp, perp, gradY, du_field, dv_field, dot, hsqrt, hc.ne']
  simp [publishedW, ht, dxxx_field, slowHessAlong, dv_dv_dx_field, dot, gradY, dv_dxx_field]
  ring

private lemma classify_row {c : ℝ} (hc : 0 < c) (hW : 0 ≤ publishedW (field c) 0)
    {y : Plane} {k : Label} : sourceRow cylinder (field c) y k ↔
      y = 0 ∧ k = .cuspTangency .stableLips ∧ 0 < publishedW (field c) 0 := by
  constructor
  · intro h
    cases k with
    | foldTangency k =>
      obtain ⟨p, _, hz, _, _⟩ := h
      exact (hc.ne' (by simpa [gradY, du_field] using congrArg Prod.fst hz)).elim
    | cuspTangency k =>
      obtain ⟨p, hp, _, _, _, hs⟩ := h
      obtain ⟨rfl, rfl⟩ := singleton_cofold_point hc hp
      cases k <;> simp only [cuspSigns, dxxx_field] at hs
      · exact ⟨rfl, rfl, hs.1⟩
      · exfalso; linarith [hs.2]
      · exact (not_lt_of_ge hW hs.1).elim
      · exact (not_lt_of_ge hW hs.1).elim
    | swallowtail =>
      obtain ⟨p, _, _, hz, _⟩ := h
      rw [dxxx_field] at hz
      exfalso
      linarith
    | foldFold k =>
      obtain ⟨p, q, ⟨hne, heq⟩, _⟩ := h
      exact (hne (cofold_subsingleton hc y (by rw [heq]; simp) (by rw [heq]; simp))).elim
    | cuspFold k =>
      obtain ⟨p, q, ⟨hne, heq⟩, _⟩ := h
      exact (hne (cofold_subsingleton hc y (by rw [heq]; simp) (by rw [heq]; simp))).elim
    | tripleFold k =>
      obtain ⟨p, q, r, ⟨hne, _, _, heq⟩, _⟩ := h
      exact (hne (cofold_subsingleton hc y (by rw [heq]; simp) (by rw [heq]; simp))).elim
  · rintro ⟨rfl, rfl, hpos⟩
    refine ⟨0, cofold_zero hc, (cusp_at_zero c).1, (cusp_at_zero c).2, hpos.ne', hpos, ?_⟩
    rw [dxxx_field]
    linarith

private lemma listed_field_one : ExactlyOneListed cylinder (field 1) := by
  have hc : (0 : ℝ) < 1 := by norm_num
  have hW : 0 < publishedW (field 1) 0 := by norm_num [W_field hc]
  constructor
  · refine ⟨(0, .cuspTangency .stableLips), (classify_row hc hW.le).2 ⟨rfl, rfl, hW⟩, ?_⟩
    rintro ⟨y, k⟩ hk
    obtain ⟨rfl, rfl, _⟩ := (classify_row hc hW.le).1 hk
    rfl
  · refine ⟨0, ⟨0, zero_cofold 1, Or.inr (Or.inl (cusp_at_zero 1))⟩, ?_⟩
    rintro y ⟨p, hp, _⟩
    exact (cofold_point hc hp).2

private lemma not_listed_field_third : ¬ ExactlyOneListed cylinder (field (1 / 3)) := by
  have hc : (0 : ℝ) < 1 / 3 := by norm_num
  have hW : publishedW (field (1 / 3)) 0 = 0 := by norm_num [W_field hc]
  rintro ⟨⟨⟨y, k⟩, hk, _⟩, _⟩
  have hpos := ((classify_row hc hW.ge).1 hk).2.2
  rw [hW] at hpos
  exact (lt_irrefl 0) hpos

private lemma hasVersal_scale (d : Region) (g : FastField) {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    HasVersal d g k → HasVersal d (fun p => a * g p) k := by
  rintro ⟨F, hF, hversal⟩
  refine ⟨fun z => a * F z, ⟨contDiffOn_const.mul hF.1, ?_⟩, ?_⟩
  · intro p hp
    exact congrArg (a * ·) (hF.2 p hp)
  · intro r H hH
    let H₀ : Family r := fun z => a⁻¹ * H z
    have hH₀ : IsUnfolding d g H₀ := by
      refine ⟨contDiffOn_const.mul hH.1, ?_⟩
      intro p hp
      simp [H₀, hH.2 p hp, ha]
    obtain ⟨data, hdata⟩ := hversal r H₀ hH₀
    refine ⟨data, ?_⟩
    intro t ht p hp
    calc
      H (p,t) = a * H₀ (p,t) := by simp [H₀, ha]
      _ = a * (data.S (p,t) * F ((data.X (p,t), data.Y (p.2,t)), data.L t)) := by
        rw [hdata t ht p hp]
      _ = _ := by ring

private lemma hasVersal_field_third (k : ℕ) :
    HasVersal cylinder (field (1 / 3)) k ↔ HasVersal cylinder (field 1) k := by
  constructor
  · intro h
    have heq : (fun p => (3 : ℝ) * field (1 / 3) p) = field 1 := by
      funext p
      simp [field]
    rw [← heq]
    exact hasVersal_scale cylinder (field (1 / 3)) (a := 3) (by norm_num) k h
  · intro h
    have heq : (fun p => (1 / 3 : ℝ) * field 1 p) = field (1 / 3) := by
      funext p
      simp [field]
    rw [← heq]
    exact hasVersal_scale cylinder (field 1) (a := 1 / 3) (by norm_num) k h

end
end OMA.ArXiv190209203

open OMA.ArXiv190209203 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1902_09203.main) := by
  intro h
  have h₁ := (h cylinder (field 1) (admissible_field (by norm_num))).1
  have h₃ := (h cylinder (field (1 / 3)) (admissible_field (by norm_num))).1
  have hc := h₁.mpr listed_field_one
  exact not_listed_field_third (h₃.mp
    ⟨(hasVersal_field_third 1).2 hc.1, fun hv => hc.2 ((hasVersal_field_third 0).1 hv)⟩)
