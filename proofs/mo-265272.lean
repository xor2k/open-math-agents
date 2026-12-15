import OMAStatements.S_mo_265272
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace OMA.S_mo_265272.Helper

private lemma m_ne_zero (u : ℝ) : m u ≠ 0 :=
  mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_ne_zero u)

private lemma hasDerivAt_m (u : ℝ) : HasDerivAt m (m u) u := by
  unfold m
  exact (Real.hasDerivAt_exp u).const_mul 4

private lemma px_eq (d : Data) (e u p q z : ℝ) : px d e u p q z = p := by
  have h : HasDerivAt (fun r => L d e u r q z) (2 * p / 2) p := by
    unfold L
    rw [hasDerivAt_add_const_iff, hasDerivAt_sub_const_iff]
    simpa using ((hasDerivAt_pow 2 p).add_const (q ^ 2)).div_const 2
  exact h.deriv.trans (by ring)

private lemma py_eq (d : Data) (e u p q z : ℝ) : py d e u p q z = q := by
  have h : HasDerivAt (fun r => L d e u p r z) (2 * q / 2) q := by
    unfold L
    rw [hasDerivAt_add_const_iff, hasDerivAt_sub_const_iff]
    simpa using ((hasDerivAt_pow 2 q).const_add (p ^ 2)).div_const 2
  exact h.deriv.trans (by ring)

private lemma deriv_L_z_eq_zero_iff (d : Data) (u p q z : ℝ) :
    deriv (L d 1 u p q) z = 0 ↔ codazzi d u := by
  have h : HasDerivAt (L d 1 u p q)
      (0 + 1 * ((d.ax + d.by' - m u * d.Hx) ^ 2 + (d.bx - d.ay - m u * d.Hy) ^ 2)) z := by
    unfold L
    exact (hasDerivAt_const z _).add ((hasDerivAt_id z).mul_const _)
  rw [h.deriv, zero_add, one_mul, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]
  rfl

private lemma deriv_L_u (d : Data) (e u p q z : ℝ) :
    deriv (fun r => L d e r p q z) u =
      -2 * m u * d.H ^ 2 + e * 2 * (d.a ^ 2 + d.b ^ 2) / m u +
      z * (2 * (d.ax + d.by' - m u * d.Hx) * (-(m u * d.Hx)) +
           2 * (d.bx - d.ay - m u * d.Hy) * (-(m u * d.Hy))) := by
  have hm := hasDerivAt_m u
  have hm0 := m_ne_zero u
  have h1 := hasDerivAt_const u ((p ^ 2 + q ^ 2) / 2)
  have h2 := (hm.const_mul 2).mul_const (d.H ^ 2)
  have h3 := (hasDerivAt_const u (e * 2 * (d.a ^ 2 + d.b ^ 2))).div hm hm0
  have h4 := ((hm.mul_const d.Hx).const_sub (d.ax + d.by')).pow 2
  have h5 := ((hm.mul_const d.Hy).const_sub (d.bx - d.ay)).pow 2
  have hL := (h1.sub (h2.add h3)).add ((h4.add h5).const_mul z)
  refine hL.deriv.trans ?_
  simp only [Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hm0]
  ring

private lemma meaning_of_L_eq (d : Data) (e u p q z W : ℝ)
    (hL : L d e u p q z = m u * (2 * spinSq u p q - W)) :
    meaning d e u p q z W := by
  refine ⟨hL, ?_⟩
  intro X Y
  have hm0 := m_ne_zero u
  unfold stress
  rw [px_eq, py_eq, hL]
  unfold spinSq
  field_simp [hm0]
  ring

end OMA.S_mo_265272.Helper

open OMA.S_mo_265272 OMA.S_mo_265272.Helper

theorem OMA.solution : type_of% @OMA.S_mo_265272.main := by
  intro d u p q z lap
  have hm0 := m_ne_zero u
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    exact ⟨px_eq d e u p q z, py_eq d e u p q z⟩
  · rw [deriv_L_z_eq_zero_iff]
    apply and_congr_left
    intro hc
    have hg : deriv (fun r => L d 1 r p q z) u = -(detS d u * (2 * m u)) := by
      rw [deriv_L_u, hc.1, hc.2]
      unfold detS
      field_simp [hm0]
      ring
    rw [hg, div_eq_iff (mul_ne_zero (by norm_num) hm0), neg_eq_iff_eq_neg]
    exact eq_comm
  · intro hcz
    have hZ : z * ((d.ax + d.by' - m u * d.Hx) ^ 2 + (d.bx - d.ay - m u * d.Hy) ^ 2) = 0 := by
      rcases hcz with ⟨h1, h2⟩ | rfl
      · rw [h1, h2]
        ring
      · ring
    constructor
    · apply meaning_of_L_eq
      unfold L spinSq shapeSq
      rw [hZ]
      field_simp [hm0]
      ring
    · apply meaning_of_L_eq
      unfold L spinSq detS
      rw [hZ]
      field_simp [hm0]
      ring
  · intro A2 hH hab e
    rw [deriv_L_u, hH, hab, Real.exp_neg]
    have hexp : Real.exp u ≠ 0 := Real.exp_ne_zero u
    unfold m
    constructor
    · intro h
      rw [← h]
      field_simp [hexp]
      ring
    · intro h
      have h' : lap = -(2 * Real.exp u) + 2 * e * A2 * (Real.exp u)⁻¹ := by linarith
      rw [h']
      field_simp [hexp]
      ring
