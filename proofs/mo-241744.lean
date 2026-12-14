import OMAStatements.S_mo_241744

open Polynomial OMA.S_mo_241744
open scoped Topology

namespace Tangent

lemma quadBound (a b c : ℂ) : (quadratic a b c).natDegree ≤ 2 := by
  unfold quadratic
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by simp)
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans (by simp)

lemma solvePoly {k : ℕ} (hk : 0 < k) {x y : ℂ[X]}
    (hx : x.natDegree = k) (hy : y.natDegree = k) (h : IsCoprime x y)
    (F : ℂ[X]) (hf : F.natDegree ≤ k + k) (d : ℂ) :
    ∃! w : ℂ[X] × ℂ[X], w.1.natDegree ≤ k ∧ w.2.natDegree ≤ k ∧
      w.1.coeff k = d ∧ y * w.1 + x * w.2 = F := by
  have xn : x ≠ 0 := by intro e; simp [e] at hx; omega
  have hc : x.coeff k ≠ 0 := by
    rw [← hx]
    exact leadingCoeff_ne_zero.mpr xn
  obtain ⟨u,v,hu⟩ := h
  let r := v * F % x
  have hr : r.natDegree < k := hx ▸ natDegree_mod_lt (v * F) (q := x) (by omega)
  let a := d / x.coeff k
  let P := r + C a * x
  let Q := u * F + y * (v * F / x) - y * C a
  have hp : P.natDegree ≤ k :=
    (natDegree_add_le _ _).trans (max_le hr.le ((natDegree_C_mul_le _ _).trans hx.le))
  have hd : P.coeff k = d := by
    simp [P, coeff_eq_zero_of_natDegree_lt hr, coeff_C_mul, a, hc]
  have he : y * P + x * Q = F := by
    have hm : r + x * (v * F / x) = v * F := EuclideanDomain.mod_add_div _ _
    unfold P Q
    linear_combination y * hm + F * hu
  refine ⟨(P,Q), ⟨hp, ?_, hd, he⟩, ?_⟩
  · change Q.natDegree ≤ k
    by_cases hq : Q = 0
    · simp [hq]
    have hb : (x * Q).natDegree ≤ k + k := by
      rw [show x * Q = F - y * P by linear_combination he]
      exact (natDegree_sub_le _ _).trans (max_le hf
        ((natDegree_mul_le).trans (Nat.add_le_add hy.le hp)))
    rw [natDegree_mul xn hq, hx] at hb
    omega
  · rintro ⟨R,S⟩ ⟨hr', -, hd', he'⟩
    dsimp at hr' hd' he'
    have dv : x ∣ R - P := by
      apply IsCoprime.dvd_of_dvd_mul_left (show IsCoprime x y from ⟨u,v,hu⟩)
      exact ⟨Q - S, by linear_combination he' - he⟩
    have eq : R = P := by
      by_contra hn
      have nz := sub_ne_zero.mpr hn
      have le := natDegree_le_of_dvd dv nz
      have e : (R - P).natDegree = k :=
        le_antisymm ((natDegree_sub_le _ _).trans (max_le hr' hp)) (hx ▸ le)
      apply leadingCoeff_ne_zero.mpr nz
      rw [leadingCoeff, e, coeff_sub, hd', hd, sub_self]
    subst R
    exact Prod.ext rfl (mul_left_cancel₀ xn (add_left_cancel (he'.trans he.symm)))

noncomputable def dotC (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

lemma normDer {f : ℝ → ℂ} {w : ℂ} {t : ℝ} (h : HasDerivAt f w t) :
    HasDerivAt (fun s => Complex.normSq (f s)) (2 * dotC w (f t)) t := by
  have hr : HasDerivAt (fun s => (f s).re) w.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hi : HasDerivAt (fun s => (f s).im) w.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  convert! (hr.mul hr).add (hi.mul hi) using 1
  unfold dotC
  ring

lemma deltaDer {a : ℝ → ℂ} {b : ℝ → ℝ} {t db : ℝ} {da : ℂ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (u : ℂ) (v : ℝ) (hu : a t ≠ u) :
    HasDerivAt (fun s => delta (a s) u (b s) v)
      ((2 * (b t - v) * db + 2 * dotC da (a t - u)) /
        (2 * delta (a t) u (b t) v)) t := by
  have hn := Complex.normSq_pos.mpr (sub_ne_zero.mpr hu)
  have h := ((hb.sub_const v).pow 2).add (normDer (ha.sub_const u))
  simpa [delta] using h.sqrt (by dsimp; positivity)

lemma scalar (z w : ℂ) (b c D : ℝ) (hn : 0 < Complex.normSq z)
    (hd : 0 < D) (hs : D ^ 2 = b ^ 2 + Complex.normSq z) :
    (c + (2 * b * c + 2 * dotC w z) / (2 * D)) / (b + D) =
      1 / D * c + (((↑((D - b) / D) : ℂ) / z) * w).re := by
  have hp : 0 < b + D := by nlinarith
  rw [div_mul_eq_mul_div _ z w, Complex.div_re, Complex.mul_re, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  unfold dotC
  field_simp
  grind

end Tangent

open Tangent

theorem OMA.solution : type_of% @OMA.S_mo_241744.main := by
  constructor
  · intro k hk p a b c x y hp hx hy h _ da db dc dA
    apply solvePoly hk hx hy h
    unfold productVariation
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply le_trans (natDegree_prod_le _ _)
    calc
      _ ≤ ∑ _j : Fin k, 2 := by
        apply Finset.sum_le_sum
        intro j _
        split
        · exact quadBound _ _ _
        · exact (natDegree_sub_le _ _).trans (max_le (quadBound _ _ _) (hp j))
      _ = k + k := by simp [mul_two]
  · intro k u v a A b t da dA db ha hA hb hu he
    let D (i : Fin k) (s : ℝ) := delta (a s) (u i) (b s) (v i)
    let f (i : Fin k) (s : ℝ) := b s - v i + D i s
    have hn (i : Fin k) := Complex.normSq_pos.mpr (sub_ne_zero.mpr (hu i))
    have hd (i : Fin k) : 0 < D i t := by
      have := hn i
      unfold D delta
      positivity
    have hs (i : Fin k) : D i t ^ 2 = (b t - v i) ^ 2 + Complex.normSq (a t - u i) :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (hn i).le)
    have hD (i : Fin k) := deltaDer ha hb (u i) (v i) (hu i)
    have hf (i : Fin k) : HasDerivAt (f i) (db + deriv (D i) t) t :=
      (hb.sub_const (v i)).add (hD i).differentiableAt.hasDerivAt
    dsimp only
    constructor
    · have eq : (fun s => Complex.normSq (A s)) =ᶠ[𝓝 t] (fun s => ∏ i, f i s) := he
      have pos (i : Fin k) : f i t ≠ 0 := by
        unfold f
        exact ne_of_gt (by nlinarith [hd i, hs i, hn i])
      have L := logDeriv_prod (s := Finset.univ) (f := f) (x := t)
        (fun i _ => pos i) (fun i _ => (hf i).differentiableAt)
      refine Eq.trans ?_ (L.trans ?_)
      · rw [logDeriv_apply, ← eq.deriv_eq, ← eq.eq_of_nhds, (normDer hA).deriv]
        simp [Complex.div_re, dotC]
        <;> ring
      · apply Finset.sum_congr rfl
        intro i _
        rw [logDeriv_apply, (hf i).deriv]
    · unfold gamma deltaCoefficient
      rw [Finset.sum_mul, Finset.sum_mul]
      change _ = _ + Complex.reCLM _
      rw [map_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hD i).deriv]
      exact scalar _ _ _ _ _ (hn i) (hd i) (hs i)
