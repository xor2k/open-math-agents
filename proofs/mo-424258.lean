import OMAStatements.S_mo_424258
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace OMA.EulerProof

open Set Filter

private theorem solutionDeriv {F : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy : S_mo_424258.solves F y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt y (F t (y t)) (Icc 0 1) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hy t ht.1 ht.2 ε hε
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hδ] with u hu hus
  simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using
    H u hus.1 hus.2 (by simpa [Metric.mem_ball, Real.dist_eq] using hu)

private theorem intervalBound {g g' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hb : ∀ x ∈ Icc a b, |g' x| ≤ C) :
    |g b - g a| ≤ C * (b - a) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
    norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun x hx => by simpa [Real.norm_eq_abs] using hb x ⟨hx.1, hx.2.le⟩) b ⟨hab, le_rfl⟩

private theorem powerBound (L i : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hi : (i : ℝ) * r ≤ 1) :
    (1 + (L : ℝ) * r)^i ≤ (2 : ℝ)^(2*(L+1)) := by
  have hL : 0 ≤ (L : ℝ) := by positivity
  calc
    (1 + (L : ℝ) * r)^i ≤ (Real.exp ((L : ℝ) * r))^i :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp ((L : ℝ)*r)) _
    _ = Real.exp ((L : ℝ) * ((i : ℝ) * r)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (L : ℝ) := by
      apply Real.exp_le_exp.mpr
      simpa using mul_le_mul_of_nonneg_left hi hL
    _ ≤ (Real.exp 1)^(L+1) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    _ ≤ (4 : ℝ)^(L+1) :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = (2 : ℝ)^(2*(L+1)) := by rw [pow_mul]; norm_num

end OMA.EulerProof

open Set OMA.EulerProof in
theorem OMA.solution : type_of% @OMA.S_mo_424258.main := by
  intro F y L B hy hB hL n h z f hh hn hz hf
  let r : ℝ := h
  let C : ℝ := (L : ℝ) * (B+1) + 1
  let a : ℝ := 1 + (L : ℝ) * r
  let t (j : ℕ) : ℝ := (j : ℝ)*r
  let w (j : ℕ) : ℝ := S_mo_424258.euler h z f j
  let E (j : ℕ) : ℝ := |y (t j) - w j|
  have hr : 0 < r := by dsimp [r]; exact_mod_cast hh
  have hn' : (n : ℝ)*r = 1 := by dsimp [r]; exact_mod_cast hn
  have ht (j : ℕ) (hj : j ≤ n) : t j ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp [t]; positivity, ?_⟩
    rw [← hn']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hr.le
  have ha : 1 ≤ a := by
    have hlr : 0 ≤ (L : ℝ)*r := by positivity
    dsimp [a]
    linarith
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) := solutionDeriv hy hx
  have lip {x v : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
      (hxv : x ≤ v) : |y v - y x| ≤ (B : ℝ) * (v-x) := by
    have hs : Icc x v ⊆ Icc (0 : ℝ) 1 :=
      fun q hq => ⟨hx.1.trans hq.1, hq.2.trans hv.2⟩
    exact intervalBound hxv (fun q hq => (hd (hs hq)).mono hs)
      (fun q hq => hB q (hs hq).1 (hs hq).2)
  have step (j : ℕ) (hj : j+1 ≤ n) : E (j+1) ≤ a * E j + C*r*r := by
    have hx := ht j (Nat.le_trans (Nat.le_succ j) hj)
    have hv := ht (j+1) hj
    have hvx : t (j+1) - t j = r := by simp [t, Nat.cast_add]; ring
    have hxv : t j ≤ t (j+1) := by linarith
    have hs : Icc (t j) (t (j+1)) ⊆ Icc (0 : ℝ) 1 :=
      fun q hq => ⟨hx.1.trans hq.1, hq.2.trans hv.2⟩
    have trunc : |y (t (j+1)) - y (t j) - r * F (t j) (y (t j))| ≤
        (L : ℝ)*(B+1)*r*r := by
      let g := fun q : ℝ => y q - (q - t j)*F (t j) (y (t j))
      have dg (q : ℝ) (hq : q ∈ Icc (t j) (t (j+1))) :
          HasDerivWithinAt g (F q (y q) - F (t j) (y (t j)))
            (Icc (t j) (t (j+1))) q := by
        have d := (((hasDerivWithinAt_id q (Icc (t j) (t (j+1)))).sub_const (t j)).mul_const
          (F (t j) (y (t j))))
        simpa only [g, Pi.sub_def, id_eq, one_mul] using ((hd (hs hq)).mono hs).sub d
      have bg (q : ℝ) (hq : q ∈ Icc (t j) (t (j+1))) :
          |F q (y q) - F (t j) (y (t j))| ≤ (L : ℝ)*(B+1)*r := by
        refine (hL q (t j) (y q) (y (t j)) (hs hq).1 (hs hq).2 hx.1 hx.2).trans ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hq.1)]
        have hhq : q - t j ≤ r := by linarith [hq.2]
        have hbq := lip hx (hs hq) hq.1
        have hbr := mul_le_mul_of_nonneg_left hhq (show 0 ≤ (B : ℝ) by positivity)
        calc
          (L : ℝ) * (q - t j + |y q - y (t j)|) ≤ (L : ℝ) * ((B+1)*r) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          _ = _ := by ring
      have H := intervalBound hxv dg bg
      simp only [g, sub_self, zero_mul, sub_zero, hvx] at H
      convert H using 1 <;> ring_nf
    let tq : ℚ := (j : ℚ)*h
    have htq : (tq : ℝ) = t j := by simp [tq, t, r]
    have hq0 : 0 ≤ tq := by exact_mod_cast (htq.symm ▸ hx.1)
    have hq1 : tq ≤ 1 := by exact_mod_cast (htq.symm ▸ hx.2)
    let v : ℝ := f tq (S_mo_424258.euler h z f j)
    have hvf : |F (t j) (w j) - v| ≤ r := by
      simpa only [htq] using hf tq (S_mo_424258.euler h z f j) hq0 hq1
    have diff : |F (t j) (y (t j)) - F (t j) (w j)| ≤ (L : ℝ)*E j := by
      simpa [E] using hL (t j) (t j) (y (t j)) (w j) hx.1 hx.2 hx.1 hx.2
    have hw : w (j+1) = w j + r*v := by
      simp [w, v, tq, r, S_mo_424258.euler]
    have split : y (t (j+1)) - w (j+1) =
        (y (t (j+1)) - y (t j) - r*F (t j) (y (t j))) +
        ((y (t j) - w j) + r*((F (t j) (y (t j)) - F (t j) (w j)) +
          (F (t j) (w j) - v))) := by rw [hw]; ring
    have inner : |(y (t j) - w j) + r*((F (t j) (y (t j)) - F (t j) (w j)) +
          (F (t j) (w j) - v))| ≤ E j + r*((L : ℝ)*E j + r) := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_pos hr]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        ((abs_add_le ..).trans (add_le_add diff hvf)) hr.le) _
    calc
      E (j+1) ≤ (L : ℝ)*(B+1)*r*r + (E j + r*((L : ℝ)*E j + r)) := by
        dsimp only [E] at ⊢
        rw [split]
        exact (abs_add_le ..).trans (add_le_add trunc inner)
      _ = a * E j + C*r*r := by dsimp [a, C]; ring
  have induct (j : ℕ) (hj : j ≤ n) : E j ≤ (r + C*r*r*(j : ℝ))*a^j := by
    induction j with
    | zero => simpa [E, t, w, S_mo_424258.euler] using hz
    | succ j ih =>
      have hp : 1 ≤ a^(j+1) := one_le_pow₀ ha
      have hc : 0 ≤ C*r*r := by positivity
      calc
        E (j+1) ≤ a * E j + C*r*r := step j hj
        _ ≤ a * ((r + C*r*r*(j : ℝ))*a^j) + C*r*r :=
          add_le_add_left (mul_le_mul_of_nonneg_left (ih (Nat.le_trans (Nat.le_succ j) hj)) ha0) _
        _ ≤ a * ((r + C*r*r*(j : ℝ))*a^j) + (C*r*r)*a^(j+1) :=
          add_le_add_right (by simpa using mul_le_mul_of_nonneg_left hp hc) _
        _ = _ := by push_cast; rw [pow_succ]; ring
  intro i hi
  change E i ≤ ((L : ℝ)*(B+2)+2) * (2 : ℝ)^(2*(L+1)) * r
  have hti := (ht i hi).2
  have hc : C ≤ (L : ℝ)*(B+2)+1 := by
    dsimp [C]
    have hLn : 0 ≤ (L : ℝ) := by positivity
    linarith [mul_nonneg hLn (show (0 : ℝ) ≤ 1 by norm_num)]
  have hs : r + C*r*r*(i : ℝ) ≤ ((L : ℝ)*(B+2)+2)*r := by
    have h := mul_le_mul_of_nonneg_left hti (show 0 ≤ C*r by positivity)
    dsimp [t] at h
    nlinarith [mul_le_mul_of_nonneg_right hc hr.le]
  calc
    E i ≤ (r + C*r*r*(i : ℝ))*a^i := induct i hi
    _ ≤ (((L : ℝ)*(B+2)+2)*r) * (2 : ℝ)^(2*(L+1)) :=
      mul_le_mul hs (powerBound L i hr.le hti) (by positivity) (by positivity)
    _ = _ := by ring
