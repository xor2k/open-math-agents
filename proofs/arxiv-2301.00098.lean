import OMAStatements.S_arxiv_2301_00098
import Mathlib

open OMA.S_arxiv_2301_00098

private theorem positivePart_sub_neg (x : ℝ) :
    positivePart x - positivePart (-x) = x := by
  rcases le_total 0 x with hx | hx
  · simp [positivePart, max_eq_right hx, max_eq_left (neg_nonpos.mpr hx)]
  · simp [positivePart, max_eq_left hx, max_eq_right (neg_nonneg.mpr hx)]

private theorem positivePart_mul_neg (x : ℝ) :
    positivePart x * positivePart (-x) = 0 := by
  rcases le_total 0 x with hx | hx
  · simp [positivePart, max_eq_left (neg_nonpos.mpr hx)]
  · simp [positivePart, max_eq_left hx]

/-- The sum of the two quadratics is the square of the larger of the total
positive part and the total negative part of the two inputs. -/
private theorem unshifted_quadratic_bound (a b : ℝ) :
    (max |a| |b|) ^ 2 ≤ tetrahedronQuadratic a b + tetrahedronQuadratic b a := by
  let P := positivePart a + positivePart b
  let N := positivePart (-a) + positivePart (-b)
  have hPN : P - N = a + b := by
    dsimp [P, N]
    linarith [positivePart_sub_neg a, positivePart_sub_neg b]
  have haP : a ≤ P :=
    (le_max_right 0 a).trans (le_add_of_nonneg_right (le_max_left 0 b))
  have hbP : b ≤ P :=
    (le_max_right 0 b).trans (le_add_of_nonneg_left (le_max_left 0 a))
  have haN : -a ≤ N :=
    (le_max_right 0 (-a)).trans (le_add_of_nonneg_right (le_max_left 0 (-b)))
  have hbN : -b ≤ N :=
    (le_max_right 0 (-b)).trans (le_add_of_nonneg_left (le_max_left 0 (-a)))
  have hnonneg : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  rcases le_total 0 (a + b) with hs | hs
  · have hNP : N ≤ P := by linarith
    have hmax : max |a| |b| ≤ P :=
      max_le (abs_le'.mpr ⟨haP, haN.trans hNP⟩) (abs_le'.mpr ⟨hbP, hbN.trans hNP⟩)
    calc
      (max |a| |b|) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hnonneg hmax 2
      _ = tetrahedronQuadratic a b + tetrahedronQuadratic b a := by
        have hp : positivePart (a + b) = P - N := by
          rw [hPN, positivePart, max_eq_right hs]
        have hn : positivePart (-(a + b)) = 0 := max_eq_left (neg_nonpos.mpr hs)
        simp only [tetrahedronQuadratic, add_comm b a, hp, hn, mul_zero, add_zero, P, N]
        linear_combination positivePart_mul_neg a + positivePart_mul_neg b
  · have hPN' : P ≤ N := by linarith
    have hmax : max |a| |b| ≤ N :=
      max_le (abs_le'.mpr ⟨haP.trans hPN', haN⟩) (abs_le'.mpr ⟨hbP.trans hPN', hbN⟩)
    calc
      (max |a| |b|) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hnonneg hmax 2
      _ = tetrahedronQuadratic a b + tetrahedronQuadratic b a := by
        have hp : positivePart (a + b) = 0 := max_eq_left hs
        have hn : positivePart (-(a + b)) = N - P := by
          rw [positivePart, max_eq_right (neg_nonneg.mpr hs)]
          linarith
        simp only [tetrahedronQuadratic, add_comm b a, hp, hn, mul_zero, zero_add, P, N]
        linear_combination positivePart_mul_neg a + positivePart_mul_neg b

private theorem product_loss {p q p' q' D : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : 0 ≤ p') (hq' : 0 ≤ q')
    (hD : 0 ≤ D) (h₁ : p - p' ≤ D) (h₂ : q - q' ≤ D) :
    p * q ≤ p' * q' + D * (p + q) := by
  let u := min p p'
  let v := min q q'
  have hu : 0 ≤ u := le_min hp hp'
  have hv : 0 ≤ v := le_min hq hq'
  have hu' : p - u ≤ D := by
    change p - min p p' ≤ D
    rw [← max_sub_sub_left, sub_self]
    exact max_le hD h₁
  have hv' : q - v ≤ D := by
    change q - min q q' ≤ D
    rw [← max_sub_sub_left, sub_self]
    exact max_le hD h₂
  have huv : u * v ≤ p' * q' := mul_le_mul (min_le_right p p') (min_le_right q q') hv hp'
  have hlast : u * (q - v) ≤ D * p := calc
    u * (q - v) ≤ u * D := mul_le_mul_of_nonneg_left hv' hu
    _ ≤ p * D := mul_le_mul_of_nonneg_right (min_le_left p p') hD
    _ = D * p := mul_comm _ _
  calc
    p * q = u * v + (p - u) * q + u * (q - v) := by ring
    _ ≤ p' * q' + D * q + D * p :=
      add_le_add (add_le_add huv (mul_le_mul_of_nonneg_right hu' hq)) hlast
    _ = p' * q' + D * (p + q) := by ring

private theorem shifted_quadratic_bound (m e d s : ℝ) (hm : |m| ≤ s) (he : |e| ≤ s) :
    tetrahedronQuadratic m e ≤ tetrahedronQuadratic (m - d) (e - d) + 16 * |d| * s := by
  have hD : 0 ≤ 2 * |d| := mul_nonneg (by norm_num) (abs_nonneg d)
  have hd : d ≤ |d| := le_abs_self d
  have hnd : -d ≤ |d| := neg_le_abs d
  have part_loss (x y : ℝ) (h : x - y ≤ 2 * |d|) :
      positivePart x - positivePart y ≤ 2 * |d| :=
    (max_sub_max_le_max 0 x 0 y).trans (max_le (by simpa only [sub_self] using hD) h)
  have loss (x y x' y' : ℝ) (hx : x - x' ≤ 2 * |d|) (hy : y - y' ≤ 2 * |d|) :
      positivePart x * positivePart y ≤
        positivePart x' * positivePart y' + 2 * |d| * (positivePart x + positivePart y) :=
    product_loss (le_max_left 0 x) (le_max_left 0 y) (le_max_left 0 x') (le_max_left 0 y')
      hD (part_loss x x' hx) (part_loss y y' hy)
  have h₁ := loss m (m + e) (m - d) (m - d + (e - d)) (by linarith) (by linarith)
  have h₂ := loss (-m) e (-(m - d)) (e - d) (by linarith) (by linarith)
  have h₃ := loss (-e) (-(m + e)) (-(e - d)) (-(m - d + (e - d)))
    (by linarith) (by linarith)
  have part_le (x : ℝ) {t : ℝ} (h : |x| ≤ t) : positivePart x ≤ t :=
    max_le ((abs_nonneg x).trans h) ((le_abs_self x).trans h)
  have hme : |m + e| ≤ 2 * s := by linarith only [abs_add_le m e, hm, he]
  have htotal : (positivePart m + positivePart (m + e)) + (positivePart (-m) + positivePart e) +
      (positivePart (-e) + positivePart (-(m + e))) ≤ 8 * s := by
    linarith only [part_le m hm, part_le (m + e) hme,
      part_le (-m) (by simpa only [abs_neg] using hm), part_le e he,
      part_le (-e) (by simpa only [abs_neg] using he),
      part_le (-(m + e)) (by simpa only [abs_neg] using hme)]
  unfold tetrahedronQuadratic
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_left htotal hD]

private theorem degree_bound (n n' a k : ℝ)
    (h : 2 * (16 * |n - n'| + 2 * |n + n'| + 4) ≤ max |a| |k|) :
    2 * max |a| |k| ≤ twiceSummandDegree n n' a k := by
  let b := a + k
  let s := max |a| |b|
  let r := max |a| |k|
  change 2 * (16 * |n - n'| + 2 * |n + n'| + 4) ≤ r at h
  have ha : |a| ≤ s := le_max_left _ _
  have hb : |b| ≤ s := le_max_right _ _
  have hs : 0 ≤ s := (abs_nonneg a).trans ha
  have hk : |k| ≤ 2 * s := calc
    |k| = |b - a| := by rw [show b - a = k by dsimp [b]; ring]
    _ ≤ |b| + |a| := abs_sub _ _
    _ ≤ 2 * s := by linarith only [ha, hb]
  have hr : r ≤ 2 * s := max_le (by linarith only [ha, hs]) hk
  have hgrowth : (16 * |n - n'| + 2 * |n + n'| + 4) * s ≤ s ^ 2 := by
    have hs' : 16 * |n - n'| + 2 * |n + n'| + 4 ≤ s := by linarith only [h, hr]
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hs' hs
  have hcolor : -(2 * s * |n + n'|) ≤ k * (n + n') := calc
    -(2 * s * |n + n'|) ≤ -(|k| * |n + n'|) :=
      neg_le_neg (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
    _ = -|k * (n + n')| := by rw [abs_mul]
    _ ≤ _ := neg_abs_le _
  have hquadratic : s ^ 2 ≤ tetrahedronQuadratic a b + tetrahedronQuadratic b a :=
    unshifted_quadratic_bound a b
  have hshift := shifted_quadratic_bound b a (n - n') s hb ha
  have htet (m e : ℝ) : tetrahedronQuadratic m e ≤ twiceTetDegree m e :=
    le_add_of_nonneg_right ((le_max_left 0 m).trans (le_max_left _ _))
  change 2 * r ≤ k * (n + n') + twiceTetDegree a b + twiceTetDegree (b - (n - n')) (a - (n - n'))
  linarith only [hr, hgrowth, hcolor, hquadratic, hshift, htet a b,
    htet (b - (n - n')) (a - (n - n'))]

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_00098.main := by
  intro n n'
  refine ⟨2 * (16 * |(n : ℝ) - (n' : ℝ)| + 2 * |(n : ℝ) + (n' : ℝ)| + 4), ?_⟩
  intro k₁ k₂ h
  exact degree_bound n n' k₁ k₂ h
