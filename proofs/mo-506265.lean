import OMAStatements.S_mo_506265

namespace OMA.Mo506265

open OMA.S_mo_506265
open WeierstrassCurve.Affine

private lemma eqn (x y : ℚ) : model.Equation x y ↔ y ^ 2 = x ^ 3 - 320198697 := by
  rw [equation_iff]
  simp [model, sub_eq_add_neg]

private lemma change_eq (x y : ℚ) : original x y ↔ model.Equation (toX x) (toY y) := by
  rw [eqn]
  unfold original toX toY
  constructor
  · intro h
    linear_combination (3249 ^ 2 / 4 : ℚ) * h
  · intro h
    linear_combination (4 / 3249 ^ 2 : ℚ) * h

private def fromX (x : ℚ) := ((x - 1083) / 171 - 2094194294170672539119) /
  3782234599225650235415
private def fromY (y : ℚ) := 2 * y / 3249

private lemma leftX (x : ℚ) : fromX (toX x) = x := by unfold fromX toX; ring
private lemma rightX (x : ℚ) : toX (fromX x) = x := by unfold fromX toX; ring
private lemma leftY (y : ℚ) : fromY (toY y) = y := by unfold fromY toY; ring
private lemma rightY (y : ℚ) : toY (fromY y) = y := by unfold fromY toY; ring

private lemma bij : Function.Bijective (fun p : ℚ × ℚ => (toX p.1, toY p.2)) := by
  refine ⟨?_, ?_⟩
  · intro p q h
    exact Prod.ext (by simpa only [leftX] using congrArg (fun r : ℚ × ℚ => fromX r.1) h)
      (by simpa only [leftY] using congrArg (fun r : ℚ × ℚ => fromY r.2) h)
  · intro p
    exact ⟨(fromX p.1, fromY p.2), Prod.ext (rightX _) (rightY _)⟩

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma v2 : padicValRat 2 2 = 1 := by
  simpa using (padicValRat.self (p := 2) (by decide))

private lemma vOdd (n : ℤ) (h : ¬ (2 : ℤ) ∣ n) : padicValRat 2 (n : ℚ) = 0 := by
  rw [padicValRat.of_int]
  have hv : padicValInt 2 n = 0 :=
    padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr (by simpa using h)))
  simp [hv]

private lemma vsub {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : padicValRat 2 a < padicValRat 2 b) :
    padicValRat 2 (a - b) = padicValRat 2 a := by
  have hn : a - b ≠ 0 :=
    sub_ne_zero.mpr (fun e => hlt.ne (congrArg (padicValRat 2) e))
  rw [sub_eq_add_neg] at hn ⊢
  rw [padicValRat.add_eq_min hn ha (neg_ne_zero.mpr hb)
    (by simpa only [padicValRat.neg] using hlt.ne),
    padicValRat.neg, min_eq_left hlt.le]

private def value : model.Point → ℤ
  | .zero => 0
  | .some x _ _ => padicValRat 2 x

private lemma double_value (P : model.Point) (hp : value P < 0) :
    value (P + P) = value P - 2 := by
  cases P with
  | zero => simp [value] at hp
  | some x y h =>
    change padicValRat 2 x < 0 at hp
    have hx : x ≠ 0 := by
      intro hx
      simp [hx] at hp
    have hc : padicValRat 2 320198697 = 0 := by
      exact vOdd 320198697 (by decide)
    have hcube : padicValRat 2 (x ^ 3) = 3 * padicValRat 2 x := by
      rw [padicValRat.pow]
      rfl
    have he := (eqn x y).mp h.1
    have hd : padicValRat 2 (x ^ 3 - 320198697) = 3 * padicValRat 2 x := by
      rw [vsub (pow_ne_zero _ hx) (by norm_num) (by rw [hcube, hc]; omega), hcube]
    have hy : y ≠ 0 := by
      intro hy
      rw [← he, hy] at hd
      simp at hd
      omega
    have hvy : 2 * padicValRat 2 y = 3 * padicValRat 2 x := by
      rw [← hd, ← he, padicValRat.pow]
      rfl
    have hneg : y ≠ model.negY x y := by
      simp [WeierstrassCurve.Affine.negY, model]
      intro e
      apply hy
      linarith
    have hs : model.slope x x y y = 3 * x ^ 2 / (2 * y) := by
      rw [slope_of_Y_ne rfl hneg]
      simp [model, WeierstrassCurve.Affine.negY]
      ring
    let l : ℚ := 3 * x ^ 2 / (2 * y)
    have hl : l ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))
      (mul_ne_zero (by norm_num) hy)
    have hvl : padicValRat 2 l = 2 * padicValRat 2 x - (1 + padicValRat 2 y) := by
      dsimp [l]
      rw [padicValRat.div (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))
        (mul_ne_zero (by norm_num) hy),
        padicValRat.mul (by norm_num) (pow_ne_zero _ hx), padicValRat.pow,
        padicValRat.mul (by norm_num) hy, v2, show padicValRat 2 3 = 0 from vOdd 3 (by decide)]
      simp
    have hvl2 : padicValRat 2 (l ^ 2) = padicValRat 2 x - 2 := by
      rw [padicValRat.pow, hvl]
      omega
    have hv2x : padicValRat 2 (2 * x) = 1 + padicValRat 2 x := by
      rw [padicValRat.mul (by norm_num) hx, v2]
    have ha : model.addX x x (model.slope x x y y) = l ^ 2 - 2 * x := by
      rw [hs]
      simp [WeierstrassCurve.Affine.addX, model, l]
      ring
    rw [Point.add_some (fun hh => hneg hh.2 : ¬ (x = x ∧ y = model.negY x y))]
    change padicValRat 2 (model.addX x x (model.slope x x y y)) = padicValRat 2 x - 2
    rw [ha, vsub (pow_ne_zero _ hl) (mul_ne_zero (by norm_num) hx)
      (by rw [hvl2, hv2x]; omega), hvl2]

private lemma infinite_order (P : model.Point) (hP : value P < 0) :
    addOrderOf P = 0 := by
  have hv (n : ℕ) : value ((2 ^ n) • P) = value P - 2 * (n : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_nsmul, two_nsmul, double_value _ (by rw [ih]; omega), ih]
      omega
  by_contra hn
  let f (n : ℕ) : Fin (addOrderOf P) :=
    ⟨2 ^ n % addOrderOf P, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
  apply not_injective_infinite_finite f
  intro m n e
  have he := congrArg (fun k : Fin (addOrderOf P) => value (k.val • P)) e
  change value ((2 ^ m % addOrderOf P) • P) = value ((2 ^ n % addOrderOf P) • P) at he
  rw [mod_addOrderOf_nsmul, mod_addOrderOf_nsmul, hv, hv] at he
  omega

private def px : ℚ :=
  (3162458334569358187062331231325853888109777 / 929618492764013282565618277248407056401) / 4

private def py : ℚ :=
  3894228350436067038312065162575538689415800674650195219149913735 /
    226749907582434318777788131068516134019406869449488799306808

private lemma point_eq : model.Equation px py := by
  rw [eqn]
  norm_num [px, py]

private lemma point_ns : model.Nonsingular px py := by
  rw [nonsingular_iff]
  exact ⟨point_eq, Or.inr (by norm_num [model, py])⟩

private lemma point_value : padicValRat 2 px = -2 := by
  have v4 : padicValRat 2 4 = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, v2]
    norm_num
  unfold px
  rw [padicValRat.div (by norm_num) (by norm_num), padicValRat.div (by norm_num) (by norm_num), v4]
  rw [show padicValRat 2 3162458334569358187062331231325853888109777 = 0 from
    vOdd 3162458334569358187062331231325853888109777 (by decide),
    show padicValRat 2 929618492764013282565618277248407056401 = 0 from
      vOdd 929618492764013282565618277248407056401 (by decide)]
  norm_num

end OMA.Mo506265

open OMA.S_mo_506265 OMA.Mo506265 in
theorem OMA.solution : type_of% @OMA.S_mo_506265.main := by
  refine ⟨change_eq, bij, fromX px, fromY py, ?_, ?_⟩
  · apply (change_eq _ _).mpr
    simpa only [rightX, rightY] using point_eq
  · rw [rightX, rightY]
    exact ⟨point_ns, infinite_order _ (by change padicValRat 2 px < 0; rw [point_value]; decide)⟩
