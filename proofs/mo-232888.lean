import OMAStatements.S_mo_232888
import Mathlib

open OMA.S_mo_232888

lemma replace_deriv {f g : ℝ → ℝ} {d d' x : ℝ} (hfg : f = g) (hg : HasDerivAt g d x)
    (hd : d = d') : HasDerivAt f d' x := by
  rw [hfg, ← hd]
  exact hg

lemma hasDerivAt_const_mul_real (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => c * f y) (c * f') x := by
  have hc : HasDerivAt (fun _ : ℝ => c) 0 x := by apply hasDerivAt_const
  refine replace_deriv ?_ (hc.mul hf) ?_
  · rfl
  · try dsimp only
    ring

lemma finish_eq {f g : ℝ → ℝ} {d target : ℝ} (hfg : ∀ ε, f ε = g ε)
    (hg : HasDerivAt g d 0) (hd : d = target) : deriv f 0 = target := by
  rw [funext hfg, hg.deriv, hd]

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have hc1 : HasDerivAt (fun _ : ℝ => u x) 0 0 := by apply hasDerivAt_const
  have hc2 : HasDerivAt (fun _ : ℝ => deriv u x) 0 0 := by apply hasDerivAt_const
  have hid : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id (0 : ℝ)
  have h1 : HasDerivAt (fun ε : ℝ => u x + v x * ε) (0 + v x * 1) 0 :=
    hc1.add (hasDerivAt_const_mul_real (v x) hid)
  have h2 : HasDerivAt (fun ε : ℝ => deriv u x + deriv v x * ε) (0 + deriv v x * 1) 0 :=
    hc2.add (hasDerivAt_const_mul_real (deriv v x) hid)
  have hm := h1.mul h2
  refine finish_eq ?_ hm ?_
  · intro ε
    change (u x + ε * v x) * deriv (fun y => u y + ε * v y) x =
      (u x + v x * ε) * (deriv u x + deriv v x * ε)
    have hd : HasDerivAt (fun y => u y + ε * v y) (deriv u x + ε * deriv v x) x :=
      hu.hasDerivAt.add (hasDerivAt_const_mul_real ε hv.hasDerivAt)
    rw [hd.deriv]
    ring
  · try dsimp only
    ring
