import OMAStatements.S_mo_359735
import Mathlib
open OMA.S_mo_359735
open MeasureTheory Set

private lemma filled_quadratic (e : Oval) (x y : ℝ)
    (hL : 0 < e.major) (hK : 0 < e.major^2-e.hx^2-e.hy^2) :
    filled e (x,y) ↔
      e.major^2*((x-e.mx)^2+(y-e.my)^2+(e.hx^2+e.hy^2)/4) -
        ((x-e.mx)*e.hx+(y-e.my)*e.hy)^2 ≤ e.major^4/4 := by
  let X := x-e.mx
  let Y := y-e.my
  let L := e.major
  let u := e.hx
  let v := e.hy
  let R := X^2+Y^2
  let S := R+(u^2+v^2)/4
  let T := X*u+Y*v
  let p := Real.sqrt ((X+u/2)^2+(Y+v/2)^2)
  let q := Real.sqrt ((X-u/2)^2+(Y-v/2)^2)
  change p+q ≤ L ↔ L^2*S-T^2 ≤ L^4/4
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hp2 : p^2 = S+T := by
    dsimp [p]
    rw [Real.sq_sqrt (by positivity)]
    dsimp [S, R, T]
    ring
  have hq2 : q^2 = S-T := by
    dsimp [q]
    rw [Real.sq_sqrt (by positivity)]
    dsimp [S, R, T]
    ring
  have hpq : (p*q)^2 = S^2-T^2 := by
    rw [mul_pow, hp2, hq2]
    ring
  have hpp : 0 ≤ p*q := mul_nonneg hp hq
  have hs : (p+q)^2 = 2*S+2*(p*q) := by
    nlinarith only [hp2, hq2]
  change 0 < L at hL
  change 0 < L^2-u^2-v^2 at hK
  constructor
  · intro h
    have h1 := (sq_le_sq₀ (add_nonneg hp hq) hL.le).2 h
    have h2 : p*q ≤ L^2/2-S := by linarith only [h1, hs]
    have h3 := (sq_le_sq₀ hpp (hpp.trans h2)).2 h2
    nlinarith only [h3, hpq]
  · intro h
    have hc : T^2 ≤ (u^2+v^2)*R := by
      dsimp [T, R]
      nlinarith only [sq_nonneg (X*v-Y*u)]
    have hr : (L^2-u^2-v^2)*(R-L^2/4) ≤ 0 := by
      dsimp [S] at h
      nlinarith only [h, hc]
    have hr' : R-L^2/4 ≤ 0 := nonpos_of_mul_nonpos_right hr hK
    have h1 : 0 ≤ L^2/2-S := by
      dsimp [S]
      linarith only [hr', hK]
    have h2 : (p*q)^2 ≤ (L^2/2-S)^2 := by
      nlinarith only [h, hpq]
    have h3 := (sq_le_sq₀ hpp h1).1 h2
    apply (sq_le_sq₀ (add_nonneg hp hq) hL.le).1
    linarith only [hs, h3]

private lemma filled_bounds (e : Oval) (x y : ℝ)
    (hL : 0 < e.major) (hK : 0 < e.major^2-e.hx^2-e.hy^2) :
    filled e (x,y) ↔ (bounds e x).1 ≤ y ∧ y ≤ (bounds e x).2 := by
  let X := x-e.mx
  let Y := y-e.my
  let A := e.major^2-e.hy^2
  let D := e.major^2*(e.major^2-e.hx^2-e.hy^2)*(A/4-X^2)
  let Z := A*Y-e.hx*e.hy*X
  let Q := e.major^2*(X^2+Y^2+(e.hx^2+e.hy^2)/4) -
    (X*e.hx+Y*e.hy)^2-e.major^4/4
  have hA : 0 < A := by
    dsimp [A]
    linarith only [hK, sq_nonneg e.hx]
  have hid : Z^2-D = A*Q := by
    dsimp [Z, D, A, Q]
    ring
  have hquad : filled e (x,y) ↔ Z^2 ≤ D := by
    rw [filled_quadratic e x y hL hK]
    have hQ : Q ≤ 0 ↔ Z^2 ≤ D := by
      calc
        Q ≤ 0 ↔ A*Q ≤ 0 :=
          ⟨mul_nonpos_of_nonneg_of_nonpos hA.le,
            fun h => nonpos_of_mul_nonpos_right h hA⟩
        _ ↔ Z^2 ≤ D := by rw [← hid, sub_nonpos]
    exact sub_nonpos.symm.trans hQ
  let lo := e.my+(e.hx*e.hy*X-Real.sqrt D)/A
  let hi := e.my+(e.hx*e.hy*X+Real.sqrt D)/A
  change filled e (x,y) ↔
    (if D < 0 then ((1 : ℝ), (0 : ℝ)) else (lo, hi)).1 ≤ y ∧
    y ≤ (if D < 0 then ((1 : ℝ), (0 : ℝ)) else (lo, hi)).2
  rw [hquad]
  by_cases hn : D < 0
  · rw [if_pos hn]
    exact ⟨fun h => False.elim ((not_le_of_gt hn) ((sq_nonneg Z).trans h)),
      fun h => False.elim ((by norm_num : ¬ (1 : ℝ) ≤ 0) (h.1.trans h.2))⟩
  · rw [if_neg hn]
    have hs : (Real.sqrt D)^2 = D := Real.sq_sqrt (le_of_not_gt hn)
    calc
      Z^2 ≤ D ↔ |Z| ≤ Real.sqrt D := by
        rw [← sq_le_sq₀ (abs_nonneg Z) (Real.sqrt_nonneg D), sq_abs, hs]
      _ ↔ lo ≤ y ∧ y ≤ hi := by
        rw [abs_le]
        change -Real.sqrt D ≤ Z ∧ Z ≤ Real.sqrt D ↔ lo ≤ y ∧ y ≤ hi
        have hlo : lo ≤ y ↔ (e.hx*e.hy*X-Real.sqrt D)/A ≤ Y := by
          dsimp [lo, Y]
          constructor <;> intro h <;> linarith only [h]
        have hhi : y ≤ hi ↔ Y ≤ (e.hx*e.hy*X+Real.sqrt D)/A := by
          dsimp [hi, Y]
          constructor <;> intro h <;> linarith only [h]
        rw [hlo, hhi, div_le_iff₀ hA, le_div_iff₀ hA]
        dsimp [Z, Y]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith only [h₁, h₂]

private lemma focal_lengths (a b c : ℝ) (hc : 0 < c)
    (hab : c < a+b) (hbc : a < b+c) (hca : b < c+a) :
    (apexX a b c-c)^2+(apexY a b c)^2 = a^2 ∧
    (apexX a b c)^2+(apexY a b c)^2 = b^2 := by
  let u := apexX a b c
  have hc' : 0 < 2*c := by positivity
  have hu : u*(2*c) = b^2+c^2-a^2 := by
    exact (eq_div_iff hc'.ne').mp rfl
  have h₁ : 0 < (a+b-c)*(a+c-b) := mul_pos (by linarith) (by linarith)
  have h₂ : 0 < (b+c-a)*(b+c+a) := mul_pos (by linarith) (by linarith)
  have hminus : 0 < (b-u)*(2*c) := by nlinarith only [hu, h₁]
  have hplus : 0 < (b+u)*(2*c) := by nlinarith only [hu, h₂]
  have hr : 0 ≤ b^2-u^2 := by
    have hh := mul_pos (pos_of_mul_pos_left hminus hc'.le)
      (pos_of_mul_pos_left hplus hc'.le)
    nlinarith only [hh]
  have hv : (apexY a b c)^2 = b^2-u^2 := Real.sq_sqrt hr
  change (u-c)^2+(apexY a b c)^2 = a^2 ∧ u^2+(apexY a b c)^2 = b^2
  constructor <;> nlinarith only [hu, hv]

theorem OMA.solution : type_of% @OMA.S_mo_359735.main := by
  intro a b c ha hb hc hab hbc hca
  let e := abOval a b c
  let f := bcOval a b c
  let g := caOval a b c
  have he : 0 < e.major := add_pos ha hb
  have hf : 0 < f.major := add_pos hb hc
  have hg : 0 < g.major := add_pos hc ha
  obtain ⟨hBC, hCA⟩ := focal_lengths a b c hc hab hbc hca
  have ke : 0 < e.major^2-e.hx^2-e.hy^2 := by
    have h : c^2 < (a+b)^2 := (sq_lt_sq₀ hc.le he.le).2 hab
    dsimp [e, abOval, oval]
    nlinarith only [h]
  have kf : 0 < f.major^2-f.hx^2-f.hy^2 := by
    have h : a^2 < (b+c)^2 := (sq_lt_sq₀ ha.le hf.le).2 hbc
    dsimp [f, bcOval, oval]
    nlinarith only [h, hBC]
  have kg : 0 < g.major^2-g.hx^2-g.hy^2 := by
    have h : b^2 < (c+a)^2 := (sq_lt_sq₀ hb.le hg.le).2 hca
    dsimp [g, caOval, oval]
    nlinarith only [h, hCA]
  change (volume.prod volume) (common e f g) = ∫⁻ x : ℝ, width e f g x
  rw [Measure.prod_apply]
  · congr 1
    funext x
    have hsection : Prod.mk x ⁻¹' common e f g =
        Icc (max (bounds e x).1 (max (bounds f x).1 (bounds g x).1))
          (min (bounds e x).2 (min (bounds f x).2 (bounds g x).2)) := by
      ext y
      simp only [mem_preimage, common, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff,
        filled_bounds e x y he ke, filled_bounds f x y hf kf, filled_bounds g x y hg kg]
      tauto
    rw [hsection, Real.volume_Icc]
    rfl
  · have aux (o : Oval) : MeasurableSet {p | filled o p} := by
      unfold filled
      exact (isClosed_le (by fun_prop) continuous_const).measurableSet
    exact (aux e).inter ((aux f).inter (aux g))
