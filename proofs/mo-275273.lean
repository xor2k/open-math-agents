import OMAStatements.S_mo_275273
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

namespace OMA.S_mo_275273

private theorem updateSqSum {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    (∑ j : Fin n, Function.update x i s j ^ 2) =
      (∑ j ∈ Finset.univ.erase i, x j ^ 2) + s ^ 2 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem radialDeriv {n : ℕ} (hn : (n : ℝ) ≠ 0)
    (R g : ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    deriv (fun s => radialSol n R g (Function.update x i s)) t = t / (n : ℝ) := by
  let c : ℝ := ∑ j ∈ Finset.univ.erase i, x j ^ 2
  have hf : (fun s => radialSol n R g (Function.update x i s)) =
      (fun s : ℝ => (c + s ^ 2 - R ^ 2) / (2 * (n : ℝ)) + g - R / (n : ℝ)) := by
    funext s
    rw [radialSol, updateSqSum]
  rw [hf]
  have hpow := (hasDerivAt_id' t).pow 2
  have hnum := HasDerivAt.sub (HasDerivAt.add (hasDerivAt_const t c) hpow)
    (hasDerivAt_const t (R ^ 2))
  have h := HasDerivAt.add (hnum.div_const (2 * (n : ℝ))) (hasDerivAt_const t g)
  have hh : deriv (fun s : ℝ => (c + s ^ 2 - R ^ 2) / (2 * (n : ℝ)) + g - R / (n : ℝ)) t = _ :=
    (HasDerivAt.sub h (hasDerivAt_const t (R / (n : ℝ)))).deriv
  rw [hh]
  norm_num
  field_simp [hn]

private theorem velMul {n : ℕ} {g r : ℝ} (hn : (n : ℝ) ≠ 0) (hr : r ≠ 0) :
    radialVel n g r * (r / (n : ℝ)) =
      g * (r / (n : ℝ)) - (r / (n : ℝ)) ^ 2 - (((n : ℝ) - 1) / (n : ℝ)) := by
  unfold radialVel
  field_simp [hn, hr]
  ring

end OMA.S_mo_275273

open OMA.S_mo_275273 in
theorem OMA.solution : type_of% @OMA.S_mo_275273.main := by
  intro n R g hn hR
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn0 := hnpos.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hd (i : Fin n) :
        (fun t => deriv (fun s => radialSol n R g (Function.update x i s)) t) =
          (fun t : ℝ => t / (n : ℝ)) := funext (radialDeriv hn0 R g x i)
    have hlin (t : ℝ) : deriv (fun s : ℝ => s / (n : ℝ)) t = 1 / (n : ℝ) :=
      (HasDerivAt.div_const (hasDerivAt_id' t) (n : ℝ)).deriv
    simp_rw [hd, hlin]
    simp [hn0]
  · intro x hx
    have hsum : (∑ i : Fin n, (x i / (n : ℝ)) * (x i / R)) =
        (∑ i : Fin n, (x i) ^ 2) / ((n : ℝ) * R) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_mul_div_comm, ← sq]
    simp_rw [radialDeriv hn0 R g x]
    rw [hsum, radialSol, hx]
    field_simp [hn0, hR.ne']
    ring
  · intro x hx
    simp [radialSol, radialVel, hx, add_sub_assoc]
  · intro hn2 hg r hr
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have ha : 0 ≤ (((n : ℝ) - 1) / (n : ℝ)) := div_nonneg (by linarith) hnpos.le
    have hs := Real.sq_sqrt ha
    have hq : 0 < r / (n : ℝ) := div_pos hr hnpos
    have hprod := mul_pos (sub_pos.mpr hg) hq
    have hsq := sq_nonneg (r / (n : ℝ) - Real.sqrt (((n : ℝ) - 1) / (n : ℝ)))
    have hv := velMul (g := g) hn0 hr.ne'
    by_contra! h
    have := mul_nonneg h hq.le
    nlinarith only [hs, hprod, hsq, hv, this]
  · intro hn2 hg
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    let a : ℝ := ((n : ℝ) - 1) / (n : ℝ)
    have ha : 0 < a := div_pos (by linarith) hnpos
    change 2 * Real.sqrt a ≤ g at hg
    have hs := Real.sq_sqrt ha.le
    have hspos := Real.sqrt_pos.mpr ha
    have hb : 0 < g / 2 := by linarith
    have hc : 0 ≤ (g / 2) ^ 2 - a := by
      have hh := mul_nonneg (show 0 ≤ g / 2 - Real.sqrt a by linarith)
        (show 0 ≤ g / 2 + Real.sqrt a by linarith)
      nlinarith only [hh, hs]
    let d := Real.sqrt ((g / 2) ^ 2 - a)
    have hd : d ^ 2 = (g / 2) ^ 2 - a := Real.sq_sqrt hc
    let q := g / 2 + d
    have hq : 0 < q := add_pos_of_pos_of_nonneg hb (Real.sqrt_nonneg _)
    let r := (n : ℝ) * q
    have hr : 0 < r := mul_pos hnpos hq
    have hdiv : r / (n : ℝ) = q := by
      dsimp [r]
      field_simp [hn0]
    refine ⟨r, hr, ?_⟩
    have hv := velMul (g := g) hn0 hr.ne'
    rw [hdiv] at hv
    have hpoly : g * q - q ^ 2 - a = 0 := by
      dsimp [q]
      nlinarith only [hd]
    change radialVel n g r * q = g * q - q ^ 2 - a at hv
    rw [hpoly] at hv
    exact (mul_eq_zero.mp hv).resolve_right hq.ne'
