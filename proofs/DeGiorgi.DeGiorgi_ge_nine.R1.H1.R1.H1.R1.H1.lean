import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1
import Mathlib

/-!
# Bombieri–De Giorgi–Giusti quartic polynomial subsolution (`DeGiorgi...R1.H1`)

For `W(w) = u(w)^2 - v(w)^2` on `ℝ^8` with `u(w) = ∑_{i<4} w_i^2` and `v(w) = ∑_{i≥4} w_i^2`,
direct computation of first and second directional derivatives yields
`M(W)(w) = 24 (u - v) + 192 (u - v)^3 (u + v) > 0` whenever `v < u`.
-/

open scoped Laplacian

namespace OMA.P_DeGiorgi_H1

noncomputable section

abbrev E8 := EuclideanSpace ℝ (Fin 8)

private def e (i : Fin 8) : E8 := EuclideanSpace.single i 1

private def blk1 (w : E8) : ℝ := ∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2

private def blk2 (w : E8) : ℝ := ∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2

private def W (w : E8) : ℝ := (blk1 w) ^ 2 - (blk2 w) ^ 2

private lemma sum_fin8_split (f : Fin 8 → ℝ) :
    (∑ i : Fin 8, f i) =
      (∑ i : Fin 4, f ⟨i.val, by omega⟩) + (∑ i : Fin 4, f ⟨i.val + 4, by omega⟩) := by
  simp [Fin.sum_univ_eight, Fin.sum_univ_four]
  ring

private lemma contDiff_W : ContDiff ℝ 2 W := by
  have hb1 : ContDiff ℝ 2 blk1 := by
    refine ContDiff.sum fun i _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, by omega⟩ : Fin 8) : E8 →L[ℝ] ℝ)).contDiff.pow 2
  have hb2 : ContDiff ℝ 2 blk2 := by
    refine ContDiff.sum fun i _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val + 4, by omega⟩ : Fin 8) : E8 →L[ℝ] ℝ)).contDiff.pow 2
  exact (hb1.pow 2).sub (hb2.pow 2)

private lemma hasDerivAt_coord (w : E8) (i k : Fin 8) :
    HasDerivAt (fun t : ℝ => (w + t • e i) k) (if k = i then (1 : ℝ) else 0) 0 := by
  have hcoord : (fun t : ℝ => (w + t • e i) k) =
      fun t : ℝ => w k + t * (if k = i then (1 : ℝ) else 0) := by
    ext t
    simp [e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  rw [hcoord]
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const (if k = i then (1 : ℝ) else 0)).const_add (w k)
  rwa [one_mul] at h

private lemma hasDerivAt_blk1 (w : E8) (i : Fin 8) :
    HasDerivAt (fun t : ℝ => blk1 (w + t • e i)) (if i.val < 4 then 2 * w i else 0) 0 := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 4)),
      HasDerivAt (fun t : ℝ => ((w + t • e i) ⟨k.val, by omega⟩) ^ 2)
        (2 * w ⟨k.val, by omega⟩ * (if (⟨k.val, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0)) 0 := by
    intro k _
    have hsq := (hasDerivAt_coord w i ⟨k.val, by omega⟩).pow 2
    have hder : (2 : ℕ) * ((w + (0 : ℝ) • e i) ⟨k.val, by omega⟩) ^ (2 - 1) *
        (if (⟨k.val, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0) =
        2 * w ⟨k.val, by omega⟩ * (if (⟨k.val, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0) := by
      simp
    rwa [hder] at hsq
  have hsum := HasDerivAt.fun_sum hterm
  have hval : (∑ k : Fin 4, 2 * w ⟨k.val, by omega⟩ *
      (if (⟨k.val, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0)) =
      if i.val < 4 then 2 * w i else 0 := by
    by_cases hi : i.val < 4
    · rw [if_pos hi]
      rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin 4)]
      · simp
      · intro k _ hne
        have hneq : (⟨k.val, by omega⟩ : Fin 8) ≠ i := by
          intro h
          have hv : k.val = i.val := congrArg Fin.val h
          exact hne (Fin.ext hv)
        simp [hneq]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro k _
      have hneq : (⟨k.val, by omega⟩ : Fin 8) ≠ i := by
        intro h
        have hv : k.val = i.val := congrArg Fin.val h
        have hk : k.val < 4 := k.isLt
        omega
      simp [hneq]
  rwa [hval] at hsum

private lemma hasDerivAt_blk2 (w : E8) (i : Fin 8) :
    HasDerivAt (fun t : ℝ => blk2 (w + t • e i)) (if 4 ≤ i.val then 2 * w i else 0) 0 := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 4)),
      HasDerivAt (fun t : ℝ => ((w + t • e i) ⟨k.val + 4, by omega⟩) ^ 2)
        (2 * w ⟨k.val + 4, by omega⟩ *
          (if (⟨k.val + 4, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0)) 0 := by
    intro k _
    have hsq := (hasDerivAt_coord w i ⟨k.val + 4, by omega⟩).pow 2
    have hder : (2 : ℕ) * ((w + (0 : ℝ) • e i) ⟨k.val + 4, by omega⟩) ^ (2 - 1) *
        (if (⟨k.val + 4, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0) =
        2 * w ⟨k.val + 4, by omega⟩ *
          (if (⟨k.val + 4, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0) := by
      simp
    rwa [hder] at hsq
  have hsum := HasDerivAt.fun_sum hterm
  have hval : (∑ k : Fin 4, 2 * w ⟨k.val + 4, by omega⟩ *
      (if (⟨k.val + 4, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0)) =
      if 4 ≤ i.val then 2 * w i else 0 := by
    by_cases hi : 4 ≤ i.val
    · rw [if_pos hi]
      rw [Finset.sum_eq_single (⟨i.val - 4, by omega⟩ : Fin 4)]
      · have heq : (⟨i.val - 4 + 4, by omega⟩ : Fin 8) = i := by ext; simp; omega
        simp [heq]
      · intro k _ hne
        have hneq : (⟨k.val + 4, by omega⟩ : Fin 8) ≠ i := by
          intro h
          have hv : k.val + 4 = i.val := congrArg Fin.val h
          exact hne (Fin.ext (by dsimp; omega))
        simp [hneq]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro k _
      have hneq : (⟨k.val + 4, by omega⟩ : Fin 8) ≠ i := by
        intro h
        have hv : k.val + 4 = i.val := congrArg Fin.val h
        omega
      simp [hneq]
  rwa [hval] at hsum

private lemma lineDeriv_W (w : E8) (i : Fin 8) :
    lineDeriv ℝ W w (e i) =
      if i.val < 4 then 4 * blk1 w * w i else -(4 * blk2 w * w i) := by
  have h1 := (hasDerivAt_blk1 w i).pow 2
  have h2 := (hasDerivAt_blk2 w i).pow 2
  have hsub := h1.sub h2
  have hd : lineDeriv ℝ W w (e i) =
      (2 : ℕ) * (blk1 (w + (0 : ℝ) • e i)) ^ (2 - 1) * (if i.val < 4 then 2 * w i else 0) -
      (2 : ℕ) * (blk2 (w + (0 : ℝ) • e i)) ^ (2 - 1) * (if 4 ≤ i.val then 2 * w i else 0) :=
    hsub.deriv
  rw [hd]
  by_cases hi : i.val < 4
  · have hi' : ¬ 4 ≤ i.val := by omega
    simp [hi, hi']
    ring
  · have hi' : 4 ≤ i.val := by omega
    simp [hi, hi']
    ring

private lemma second_lineDeriv_W (w : E8) (i j : Fin 8) :
    lineDeriv ℝ (fun z => lineDeriv ℝ W z (e i)) w (e j) =
      if i.val < 4 then
        if j.val < 4 then 8 * w i * w j + (if i = j then 4 * blk1 w else 0) else 0
      else
        if 4 ≤ j.val then -(8 * w i * w j + (if i = j then 4 * blk2 w else 0)) else 0 := by
  have hfun : (fun z => lineDeriv ℝ W z (e i)) =
      fun z => if i.val < 4 then 4 * blk1 z * z i else -(4 * blk2 z * z i) := by
    ext z
    exact lineDeriv_W z i
  rw [hfun]
  by_cases hi : i.val < 4
  · simp only [if_pos hi]
    have hmul := ((hasDerivAt_blk1 w j).const_mul 4).mul (hasDerivAt_coord w j i)
    have hd := hmul.deriv
    change deriv ((fun t : ℝ => 4 * blk1 (w + t • e j)) * (fun t : ℝ => (w + t • e j) i)) 0 = _
    rw [hd]
    by_cases hj : j.val < 4
    · simp only [if_pos hj, zero_smul, add_zero]
      by_cases hij : i = j
      · simp only [if_pos hij]; ring
      · simp only [if_neg hij]; ring
    · have hij : i ≠ j := by intro h; subst h; exact hj hi
      simp [hj, hij]
  · simp only [if_neg hi]
    have hmul := (((hasDerivAt_blk2 w j).const_mul 4).mul (hasDerivAt_coord w j i)).neg
    have hd := hmul.deriv
    change deriv (-((fun t : ℝ => 4 * blk2 (w + t • e j)) * (fun t : ℝ => (w + t • e j) i))) 0 = _
    rw [hd]
    by_cases hj : 4 ≤ j.val
    · simp only [if_pos hj, zero_smul, add_zero]
      by_cases hij : i = j
      · simp only [if_pos hij]; ring
      · simp only [if_neg hij]; ring
    · have hij : i ≠ j := by intro h; subst h; omega
      simp [hj, hij]

private lemma second_lineDeriv_eq_iteratedFDeriv (w : E8) (u v : E8) :
    lineDeriv ℝ (fun z => lineDeriv ℝ W z u) w v = iteratedFDeriv ℝ 2 W w ![v, u] := by
  have hg : ContDiffAt ℝ 2 W w := contDiff_W.contDiffAt
  have hev : (fun z => lineDeriv ℝ W z u) =ᶠ[nhds w] (fun z => fderiv ℝ W z u) := by
    filter_upwards [hg.eventually (by norm_num)] with z hz
    exact (hz.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have h_eq : lineDeriv ℝ (fun z => lineDeriv ℝ W z u) w v =
      lineDeriv ℝ (fun z => fderiv ℝ W z u) w v := by
    unfold lineDeriv
    have hcomp : (fun t : ℝ => lineDeriv ℝ W (w + t • v) u) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => fderiv ℝ W (w + t • v) u) := by
      have hcont : ContinuousAt (fun t : ℝ => w + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : w + (0 : ℝ) • v = w := by simp
      rw [← h0] at hev
      exact hcont.eventually hev
    exact hcomp.deriv_eq
  rw [h_eq]
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ W) w := hg.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ W) w := hf1.differentiableAt one_ne_zero
  have hclm := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const u w)
  have hld := hclm.differentiableAt.lineDeriv_eq_fderiv (v := v)
  rw [hld, hclm.fderiv, iteratedFDeriv_two_apply]
  simp

private lemma laplacian_W (w : E8) :
    Δ W w = 24 * (blk1 w - blk2 w) := by
  have hL := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis W
    (EuclideanSpace.basisFun (Fin 8) ℝ)
  rw [congrFun hL w]
  have hsum : (∑ i : Fin 8, iteratedFDeriv ℝ 2 W w
      ![(EuclideanSpace.basisFun (Fin 8) ℝ) i, (EuclideanSpace.basisFun (Fin 8) ℝ) i]) =
      ∑ i : Fin 8, lineDeriv ℝ (fun z => lineDeriv ℝ W z (e i)) w (e i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.basisFun_apply]
    exact (second_lineDeriv_eq_iteratedFDeriv w (e i) (e i)).symm
  rw [hsum, sum_fin8_split]
  have h1 : (∑ i : Fin 4, lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val, by omega⟩)) w
      (e ⟨i.val, by omega⟩)) = 24 * blk1 w := by
    have hpt : ∀ i : Fin 4,
        lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val, by omega⟩)) w (e ⟨i.val, by omega⟩) =
        8 * (w ⟨i.val, by omega⟩) ^ 2 + 4 * blk1 w := by
      intro i
      rw [second_lineDeriv_W]
      have hi : (⟨i.val, by omega⟩ : Fin 8).val < 4 := i.isLt
      simp only [if_pos hi, ite_true]
      ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    change 8 * blk1 w + 4 • (4 * blk1 w) = 24 * blk1 w
    simp [nsmul_eq_mul]
    ring
  have h2 : (∑ i : Fin 4, lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val + 4, by omega⟩)) w
      (e ⟨i.val + 4, by omega⟩)) = -(24 * blk2 w) := by
    have hpt : ∀ i : Fin 4,
        lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val + 4, by omega⟩)) w
          (e ⟨i.val + 4, by omega⟩) =
        -(8 * (w ⟨i.val + 4, by omega⟩) ^ 2 + 4 * blk2 w) := by
      intro i
      rw [second_lineDeriv_W]
      have hi1 : ¬ (⟨i.val + 4, by omega⟩ : Fin 8).val < 4 := by simp
      have hi2 : 4 ≤ (⟨i.val + 4, by omega⟩ : Fin 8).val := by simp
      simp only [if_neg hi1, if_pos hi2, ite_true]
      ring
    simp_rw [hpt]
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    change -(8 * blk2 w + 4 • (4 * blk2 w)) = -(24 * blk2 w)
    simp [nsmul_eq_mul]
    ring
  rw [h1, h2]
  ring

private lemma grad_sq_W (w : E8) :
    (∑ i : Fin 8, (lineDeriv ℝ W w (e i)) ^ 2) = 16 * ((blk1 w) ^ 3 + (blk2 w) ^ 3) := by
  rw [sum_fin8_split]
  have h1 : (∑ i : Fin 4, (lineDeriv ℝ W w (e ⟨i.val, by omega⟩)) ^ 2) = 16 * (blk1 w) ^ 3 := by
    have hpt : ∀ i : Fin 4, (lineDeriv ℝ W w (e ⟨i.val, by omega⟩)) ^ 2 =
        16 * (blk1 w) ^ 2 * (w ⟨i.val, by omega⟩) ^ 2 := by
      intro i
      rw [lineDeriv_W]
      have hi : (⟨i.val, by omega⟩ : Fin 8).val < 4 := i.isLt
      simp only [if_pos hi]
      ring
    simp_rw [hpt]
    rw [← Finset.mul_sum]
    change 16 * (blk1 w) ^ 2 * blk1 w = 16 * (blk1 w) ^ 3
    ring
  have h2 : (∑ i : Fin 4, (lineDeriv ℝ W w (e ⟨i.val + 4, by omega⟩)) ^ 2) =
      16 * (blk2 w) ^ 3 := by
    have hpt : ∀ i : Fin 4, (lineDeriv ℝ W w (e ⟨i.val + 4, by omega⟩)) ^ 2 =
        16 * (blk2 w) ^ 2 * (w ⟨i.val + 4, by omega⟩) ^ 2 := by
      intro i
      rw [lineDeriv_W]
      have hi : ¬ (⟨i.val + 4, by omega⟩ : Fin 8).val < 4 := by simp
      simp only [if_neg hi]
      ring
    simp_rw [hpt]
    rw [← Finset.mul_sum]
    change 16 * (blk2 w) ^ 2 * blk2 w = 16 * (blk2 w) ^ 3
    ring
  rw [h1, h2]
  ring

private lemma hess_quad_W (w : E8) :
    (∑ i : Fin 8, ∑ j : Fin 8,
      lineDeriv ℝ W w (e i) * lineDeriv ℝ W w (e j) *
      lineDeriv ℝ (fun z => lineDeriv ℝ W z (e i)) w (e j)) =
    192 * ((blk1 w) ^ 4 - (blk2 w) ^ 4) := by
  rw [sum_fin8_split]
  have h1 : (∑ i : Fin 4, ∑ j : Fin 8,
      lineDeriv ℝ W w (e ⟨i.val, by omega⟩) * lineDeriv ℝ W w (e j) *
      lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val, by omega⟩)) w (e j)) =
      192 * (blk1 w) ^ 4 := by
    have hinner : ∀ i : Fin 4, (∑ j : Fin 8,
        lineDeriv ℝ W w (e ⟨i.val, by omega⟩) * lineDeriv ℝ W w (e j) *
        lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val, by omega⟩)) w (e j)) =
        192 * (blk1 w) ^ 3 * (w ⟨i.val, by omega⟩) ^ 2 := by
      intro i
      rw [sum_fin8_split]
      have hzero : (∑ j : Fin 4,
          lineDeriv ℝ W w (e ⟨i.val, by omega⟩) * lineDeriv ℝ W w (e ⟨j.val + 4, by omega⟩) *
          lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val, by omega⟩)) w
            (e ⟨j.val + 4, by omega⟩)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [second_lineDeriv_W]
        have hi : (⟨i.val, by omega⟩ : Fin 8).val < 4 := i.isLt
        have hj : ¬ (⟨j.val + 4, by omega⟩ : Fin 8).val < 4 := by simp
        simp [hi, hj]
      rw [hzero, add_zero]
      have hpt : ∀ j : Fin 4,
          lineDeriv ℝ W w (e ⟨i.val, by omega⟩) * lineDeriv ℝ W w (e ⟨j.val, by omega⟩) *
          lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val, by omega⟩)) w
            (e ⟨j.val, by omega⟩) =
          128 * (blk1 w) ^ 2 * (w ⟨i.val, by omega⟩) ^ 2 * (w ⟨j.val, by omega⟩) ^ 2 +
          (if i = j then 64 * (blk1 w) ^ 3 * (w ⟨i.val, by omega⟩) ^ 2 else 0) := by
        intro j
        rw [lineDeriv_W, lineDeriv_W, second_lineDeriv_W]
        have hi : (⟨i.val, by omega⟩ : Fin 8).val < 4 := i.isLt
        have hj : (⟨j.val, by omega⟩ : Fin 8).val < 4 := j.isLt
        simp only [if_pos hi, if_pos hj]
        by_cases hij : i = j
        · subst hij
          simp only [ite_true]
          ring
        · have hij8 : (⟨i.val, by omega⟩ : Fin 8) ≠ ⟨j.val, by omega⟩ := by
            intro h
            have hv : i.val = j.val := congrArg (fun x : Fin 8 => x.val) h
            exact hij (Fin.ext hv)
          simp only [if_neg hij, if_neg hij8]
          ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq Finset.univ i]
      simp only [Finset.mem_univ, ite_true]
      change 128 * (blk1 w) ^ 2 * (w ⟨i.val, by omega⟩) ^ 2 * blk1 w +
        64 * (blk1 w) ^ 3 * (w ⟨i.val, by omega⟩) ^ 2 =
        192 * (blk1 w) ^ 3 * (w ⟨i.val, by omega⟩) ^ 2
      ring
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    change 192 * (blk1 w) ^ 3 * blk1 w = 192 * (blk1 w) ^ 4
    ring
  have h2 : (∑ i : Fin 4, ∑ j : Fin 8,
      lineDeriv ℝ W w (e ⟨i.val + 4, by omega⟩) * lineDeriv ℝ W w (e j) *
      lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val + 4, by omega⟩)) w (e j)) =
      -(192 * (blk2 w) ^ 4) := by
    have hinner : ∀ i : Fin 4, (∑ j : Fin 8,
        lineDeriv ℝ W w (e ⟨i.val + 4, by omega⟩) * lineDeriv ℝ W w (e j) *
        lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val + 4, by omega⟩)) w (e j)) =
        -(192 * (blk2 w) ^ 3 * (w ⟨i.val + 4, by omega⟩) ^ 2) := by
      intro i
      rw [sum_fin8_split]
      have hzero : (∑ j : Fin 4,
          lineDeriv ℝ W w (e ⟨i.val + 4, by omega⟩) * lineDeriv ℝ W w (e ⟨j.val, by omega⟩) *
          lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val + 4, by omega⟩)) w
            (e ⟨j.val, by omega⟩)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [second_lineDeriv_W]
        have hi : ¬ (⟨i.val + 4, by omega⟩ : Fin 8).val < 4 := by simp
        have hj : ¬ 4 ≤ (⟨j.val, by omega⟩ : Fin 8).val := by have := j.isLt; simp
        simp [hi, hj]
      rw [hzero, zero_add]
      have hpt : ∀ j : Fin 4,
          lineDeriv ℝ W w (e ⟨i.val + 4, by omega⟩) * lineDeriv ℝ W w (e ⟨j.val + 4, by omega⟩) *
          lineDeriv ℝ (fun z => lineDeriv ℝ W z (e ⟨i.val + 4, by omega⟩)) w
            (e ⟨j.val + 4, by omega⟩) =
          -(128 * (blk2 w) ^ 2 * (w ⟨i.val + 4, by omega⟩) ^ 2 * (w ⟨j.val + 4, by omega⟩) ^ 2) +
          (if i = j then -(64 * (blk2 w) ^ 3 * (w ⟨i.val + 4, by omega⟩) ^ 2) else 0) := by
        intro j
        rw [lineDeriv_W, lineDeriv_W, second_lineDeriv_W]
        have hi1 : ¬ (⟨i.val + 4, by omega⟩ : Fin 8).val < 4 := by simp
        have hj1 : ¬ (⟨j.val + 4, by omega⟩ : Fin 8).val < 4 := by simp
        have hj2 : 4 ≤ (⟨j.val + 4, by omega⟩ : Fin 8).val := by simp
        simp only [if_neg hi1, if_neg hj1, if_pos hj2]
        by_cases hij : i = j
        · subst hij
          simp only [ite_true]
          ring
        · have hij8 : (⟨i.val + 4, by omega⟩ : Fin 8) ≠ ⟨j.val + 4, by omega⟩ := by
            intro h
            apply hij
            ext
            have := congrArg Fin.val h
            simp at this
            omega
          simp only [if_neg hij, if_neg hij8]
          ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq Finset.univ i]
      simp only [Finset.mem_univ, ite_true]
      change -(128 * (blk2 w) ^ 2 * (w ⟨i.val + 4, by omega⟩) ^ 2 * blk2 w) +
        -(64 * (blk2 w) ^ 3 * (w ⟨i.val + 4, by omega⟩) ^ 2) =
        -(192 * (blk2 w) ^ 3 * (w ⟨i.val + 4, by omega⟩) ^ 2)
      ring
    simp_rw [hinner]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    change -(192 * (blk2 w) ^ 3 * blk2 w) = -(192 * (blk2 w) ^ 4)
    ring
  rw [h1, h2]
  ring

end

end OMA.P_DeGiorgi_H1

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1.H1 := by
  intro w hlt
  change 0 < (1 + ∑ i : Fin 8, (lineDeriv ℝ OMA.P_DeGiorgi_H1.W w (OMA.P_DeGiorgi_H1.e i)) ^ 2) *
      (Δ OMA.P_DeGiorgi_H1.W w) -
    ∑ i : Fin 8, ∑ j : Fin 8,
      lineDeriv ℝ OMA.P_DeGiorgi_H1.W w (OMA.P_DeGiorgi_H1.e i) *
      lineDeriv ℝ OMA.P_DeGiorgi_H1.W w (OMA.P_DeGiorgi_H1.e j) *
      lineDeriv ℝ (fun z => lineDeriv ℝ OMA.P_DeGiorgi_H1.W z (OMA.P_DeGiorgi_H1.e i)) w
        (OMA.P_DeGiorgi_H1.e j)
  rw [OMA.P_DeGiorgi_H1.grad_sq_W, OMA.P_DeGiorgi_H1.laplacian_W, OMA.P_DeGiorgi_H1.hess_quad_W]
  have hv : 0 ≤ OMA.P_DeGiorgi_H1.blk2 w := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hdiff : 0 < OMA.P_DeGiorgi_H1.blk1 w - OMA.P_DeGiorgi_H1.blk2 w := sub_pos.mpr hlt
  have hsum : 0 < OMA.P_DeGiorgi_H1.blk1 w + OMA.P_DeGiorgi_H1.blk2 w := by linarith
  have hid :
      (1 + 16 * (OMA.P_DeGiorgi_H1.blk1 w ^ 3 + OMA.P_DeGiorgi_H1.blk2 w ^ 3)) *
        (24 * (OMA.P_DeGiorgi_H1.blk1 w - OMA.P_DeGiorgi_H1.blk2 w)) -
      192 * (OMA.P_DeGiorgi_H1.blk1 w ^ 4 - OMA.P_DeGiorgi_H1.blk2 w ^ 4) =
      24 * (OMA.P_DeGiorgi_H1.blk1 w - OMA.P_DeGiorgi_H1.blk2 w) +
      192 * (OMA.P_DeGiorgi_H1.blk1 w - OMA.P_DeGiorgi_H1.blk2 w) ^ 3 *
        (OMA.P_DeGiorgi_H1.blk1 w + OMA.P_DeGiorgi_H1.blk2 w) := by ring
  rw [hid]
  positivity
