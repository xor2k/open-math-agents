import OMAStatements.S_mo_220309
import Mathlib

open OMA.S_mo_220309
namespace OMA_Helpers

lemma part1 (X : Type) [PseudoMetricSpace X] (γ : ℝ → X) (L : ℝ)
    (hL : 0 < L) (h : IsMinimizingSegment γ L) :
      let z := γ (-(L / 2))
      let z' := γ (L / 2)
      (∀ p : X, 0 ≤ excess z z' L p) ∧
      (∀ t ∈ Set.Icc (-(L / 2)) (L / 2),
        excess z z' L (γ t) = 0 ∧ splitCoord z z' (γ t) = t) ∧
      (∀ p q : X, |excess z z' L p - excess z z' L q| ≤ 2 * dist p q) ∧
      (∀ p q : X, |splitCoord z z' p - splitCoord z z' q| ≤ dist p q) ∧
      (∀ p : X,
        dist p z = L / 2 + splitCoord z z' p + excess z z' L p / 2 ∧
        dist p z' = L / 2 - splitCoord z z' p + excess z z' L p / 2) := by
  intro z z'
  have h1 : -(L/2) ∈ Set.Icc (-(L / 2)) (L / 2) := ⟨le_rfl, by linarith⟩
  have h2 : L/2 ∈ Set.Icc (-(L / 2)) (L / 2) := ⟨by linarith, le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have e := h _ h1 _ h2
    rw [abs_of_neg (by linarith)] at e
    have := dist_triangle_left z z' p
    unfold excess
    change dist z z' = _ at e
    linarith
  · intro t ht
    have e1 := h _ ht _ h1
    have e2 := h _ ht _ h2
    rw [abs_of_nonneg (by linarith [ht.1])] at e1
    rw [abs_of_nonpos (by linarith [ht.2])] at e2
    change dist (γ t) z = _ at e1
    change dist (γ t) z' = _ at e2
    unfold excess splitCoord
    rw [e1, e2]
    constructor <;> ring
  · intro p q
    have a1 := abs_le.mp (abs_dist_sub_le p q z)
    have a2 := abs_le.mp (abs_dist_sub_le p q z')
    unfold excess
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · intro p q
    have a1 := abs_le.mp (abs_dist_sub_le p q z)
    have a2 := abs_le.mp (abs_dist_sub_le p q z')
    unfold splitCoord
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · intro p
    unfold excess splitCoord
    constructor <;> ring

lemma expo (U V : ℝ) : 2 * Real.sinh ((U+V)/2) ≤
    Real.sinh U + Real.sinh V + (Real.cosh U - 1) + (Real.cosh V - 1) := by
  have e1 : Real.exp U = Real.exp (U/2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp V = Real.exp (V/2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp ((U+V)/2) = Real.exp (U/2) * Real.exp (V/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 := Real.cosh_add_sinh U
  have h2 := Real.cosh_add_sinh V
  have h3 := Real.cosh_add_sinh ((U+V)/2)
  have h4 := Real.one_le_cosh ((U+V)/2)
  nlinarith [sq_nonneg (Real.exp (U/2) - Real.exp (V/2))]

lemma hyp {A B x y D : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : Real.sinh B * Real.cosh x + Real.sinh A * Real.cosh y ≤
      Real.sinh (A+B) * Real.cosh D) :
    Real.sinh ((x+y-(A+B))/2) * (Real.sinh A * Real.sinh B) ≤
      Real.sinh (A+B) * Real.sinh (D/2)^2 := by
  have sA := Real.sinh_pos_iff.mpr hA
  have sB := Real.sinh_pos_iff.mpr hB
  have e := expo (x-A) (y-B)
  rw [show (x-A+(y-B))/2 = (x+y-(A+B))/2 by ring] at e
  have ex : Real.cosh x = Real.cosh A * Real.cosh (x-A) + Real.sinh A * Real.sinh (x-A) := by
    rw [← Real.cosh_add]; congr 1; ring
  have ey : Real.cosh y = Real.cosh B * Real.cosh (y-B) + Real.sinh B * Real.sinh (y-B) := by
    rw [← Real.cosh_add]; congr 1; ring
  have eD : Real.cosh D = 1 + 2 * Real.sinh (D/2)^2 := by
    have := Real.cosh_two_mul (D/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at this
    linarith [Real.cosh_sq (D/2)]
  rw [ex, ey, eD] at h
  have eL := Real.sinh_add A B
  have m1 := mul_le_mul_of_nonneg_left e (mul_pos sA sB).le
  have m2 := mul_nonneg (mul_nonneg sB.le (sub_nonneg.mpr (Real.sinh_lt_cosh A).le))
    (sub_nonneg.mpr (Real.one_le_cosh (x-A)))
  have m3 := mul_nonneg (mul_nonneg sA.le (sub_nonneg.mpr (Real.sinh_lt_cosh B).le))
    (sub_nonneg.mpr (Real.one_le_cosh (y-B)))
  have eL' : Real.sinh (A+B) * (1 + 2 * Real.sinh (D/2)^2) =
    Real.sinh A * Real.cosh B + Real.cosh A * Real.sinh B +
      2 * (Real.sinh (A+B) * Real.sinh (D/2)^2) := by rw [← eL]; ring
  rw [eL'] at h
  linarith

lemma hypX {X : Type} [PseudoMetricSpace X] {z z' m p : X} {k a b L : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (hL : a + b = L) (h : SatisfiesCBBHypComparison k z z' m p a b) :
    Real.sinh (k * excess z z' L p / 2) * (Real.sinh (k*a) * Real.sinh (k*b)) ≤
      Real.sinh (k*L) * Real.sinh (k * dist p m / 2)^2 := by
  unfold SatisfiesCBBHypComparison at h
  rw [mul_add] at h
  have := hyp (mul_pos hk ha) (mul_pos hk hb) h
  subst hL
  unfold excess
  rw [mul_add k a b]
  convert this using 3
  ring

lemma sinh_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.sinh x ≤ 2 * x := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith, h1⟩))).2
  rw [Real.sinh_eq]
  nlinarith [Real.add_one_le_exp (-x)]

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_220309.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro X _ γ L t p hL hγ h1 h2 z z' a b
    have ha : 0 < a := by change 0 < L/2 + t; linarith
    have hb : 0 < b := by change 0 < L/2 - t; linarith
    have hab : a + b = L := by change L/2 + t + (L/2 - t) = L; ring
    have he : 0 ≤ excess z z' L p := (part1 X γ L hL hγ).1 p
    clear_value a b
    constructor
    · intro h
      unfold SatisfiesCBBZeroComparison at h
      rw [le_div_iff₀ (by positivity)]
      unfold excess
      subst hab
      nlinarith [mul_nonneg hb.le (sq_nonneg (dist p z - a)),
        mul_nonneg ha.le (sq_nonneg (dist p z' - b))]
    · intro k hk h
      have hh := hypX hk ha hb hab h
      have sA := Real.sinh_pos_iff.mpr (mul_pos hk ha)
      have sB := Real.sinh_pos_iff.mpr (mul_pos hk hb)
      have key : Real.sinh (k * excess z z' L p / 2) ≤
          Real.sinh (k * L) / (Real.sinh (k * a) * Real.sinh (k * b)) *
            Real.sinh (k * dist p (γ t) / 2) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos sA sB)]
        exact hh
      refine ⟨key, ?_⟩
      have h3 := (Real.self_le_sinh_iff.mpr
        (show 0 ≤ k * excess z z' L p / 2 by positivity)).trans key
      calc excess z z' L p = 2 / k * (k * excess z z' L p / 2) := by field_simp
        _ ≤ 2 / k * _ := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by field_simp
  · intro r R η hr hR hη
    obtain ⟨L, hLd⟩ : ∃ L, L = 4*r + R + 64*R^2/η := ⟨_, rfl⟩
    have hq : 0 < 64*R^2/η := by positivity
    have hL : 0 < L := by linarith
    refine ⟨(1/L)^2, L, by positivity, by linarith, ?_⟩
    intro X _ γ hγ k t p hk hke ht hd h
    have ht' := abs_le.mp ht
    have P := part1 X γ L hL hγ
    have he := P.1 p
    have hf := P.2.2.2.1 p (γ t)
    rw [(P.2.1 t ⟨by linarith, by linarith⟩).2] at hf
    refine ⟨he, ?_, hf.trans hd⟩
    have ha : L/4 ≤ L/2 + t := by linarith
    have hb : L/4 ≤ L/2 - t := by linarith
    have hh := hypX hk (by linarith) (by linarith) (by ring : L/2 + t + (L/2 - t) = L) h
    have hkL : k * L ≤ 1 := by
      have := le_of_sq_le_sq hke (by positivity)
      rwa [le_div_iff₀ hL] at this
    generalize excess (γ (-(L / 2))) (γ (L / 2)) L p = e at *
    have hdn : 0 ≤ dist p (γ t) := dist_nonneg
    have hkR : k * R ≤ k * L := mul_le_mul_of_nonneg_left (by linarith) hk.le
    have hkL0 : 0 < k * L := mul_pos hk hL
    have hkR0 : 0 < k * R := mul_pos hk hR
    have s1 : k*e/2 ≤ Real.sinh (k*e/2) := Real.self_le_sinh_iff.mpr (by positivity)
    have s2 : k*(L/4) ≤ Real.sinh (k*(L/2+t)) :=
      (mul_le_mul_of_nonneg_left ha hk.le).trans
        (Real.self_le_sinh_iff.mpr (mul_nonneg hk.le (by linarith)))
    have s3 : k*(L/4) ≤ Real.sinh (k*(L/2-t)) :=
      (mul_le_mul_of_nonneg_left hb hk.le).trans
        (Real.self_le_sinh_iff.mpr (mul_nonneg hk.le (by linarith)))
    have s4 := sinh_le hkL0.le hkL
    have s5 : Real.sinh (k * dist p (γ t) / 2) ≤ k * R := by
      have h1 : k * dist p (γ t) ≤ k * R := mul_le_mul_of_nonneg_left hd hk.le
      have := sinh_le (show 0 ≤ k * dist p (γ t) / 2 by positivity) (by linarith)
      linarith
    have s6 : 0 ≤ Real.sinh (k * dist p (γ t) / 2) := Real.sinh_nonneg_iff.mpr (by positivity)
    have f : k*e/2 * (k*(L/4) * (k*(L/4))) ≤ 2*(k*L) * (k*R)^2 := by
      have q : 0 ≤ k*(L/4) := by positivity
      refine le_trans ?_ (hh.trans ?_)
      · exact mul_le_mul s1 (mul_le_mul s2 s3 q (q.trans s2)) (mul_nonneg q q)
          (le_trans (by positivity) s1)
      · gcongr
    have f2 : e * L ≤ 64 * R^2 := by
      have hc : 0 < k^3 * L := by positivity
      refine le_of_mul_le_mul_left ?_ hc
      nlinarith [f]
    have f3 : 64 * R^2 < η * L := by
      have : 64*R^2/η < L := by linarith
      rw [div_lt_iff₀ hη] at this
      linarith
    exact lt_of_mul_lt_mul_right (f2.trans_lt f3) hL.le
  · intro L h hL hh e
    have hs : Real.sqrt ((L / 2) ^ 2 + h ^ 2) ^ 2 = (L / 2) ^ 2 + h ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h1 : L/2 ≤ Real.sqrt ((L / 2) ^ 2 + h ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have h2 : Real.sqrt ((L / 2) ^ 2 + h ^ 2) ≤ L/2 + h :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    change 2 * h ^ 2 / (L + 2 * h) ≤ 2 * Real.sqrt ((L / 2) ^ 2 + h ^ 2) - L ∧
      2 * Real.sqrt ((L / 2) ^ 2 + h ^ 2) - L ≤ 2 * h ^ 2 / L
    generalize Real.sqrt ((L / 2) ^ 2 + h ^ 2) = s at *
    constructor
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2), mul_nonneg (sub_nonneg.mpr h1) hh.le]
    · rw [le_div_iff₀ hL]
      nlinarith [sq_nonneg (s - L/2)]
