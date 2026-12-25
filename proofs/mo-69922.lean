import OMAStatements.S_mo_69922
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_69922

lemma act_mul (g h : Gam) (p : ℝ × ℝ × ℝ) : act (mul g h) p = act g (act h p) := by
  simp only [act, mul, Prod.mk.injEq]
  push_cast
  refine ⟨by ring, by ring, by ring⟩

lemma act_one (p : ℝ × ℝ × ℝ) : act (0, 0, 0) p = p := by
  simp [act]

lemma act_free (g : Gam) (p : ℝ × ℝ × ℝ) (h : act g p = p) : g = (0, 0, 0) := by
  obtain ⟨t, m, k⟩ := g
  obtain ⟨x, y, s⟩ := p
  simp only [act, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hm : (m : ℝ) = 0 := by linarith
  have hk : (k : ℝ) = 0 := by linarith
  rw [hm] at h3
  have ht : t = 0 := by linarith
  have hm' : m = 0 := by exact_mod_cast hm
  have hk' : k = 0 := by exact_mod_cast hk
  simp [ht, hm', hk']

lemma act_inj (g h : Gam) (p : ℝ × ℝ × ℝ) (e : act g p = act h p) : g = h := by
  obtain ⟨t, m, k⟩ := g
  obtain ⟨t', m', k'⟩ := h
  obtain ⟨x, y, s⟩ := p
  simp only [act, Prod.mk.injEq] at e
  obtain ⟨h1, h2, h3⟩ := e
  have hm : (m : ℝ) = m' := by linarith
  have hk : (k : ℝ) = k' := by linarith
  rw [hm] at h3
  have ht : t = t' := by linarith
  have hm' : m = m' := by exact_mod_cast hm
  have hk' : k = k' := by exact_mod_cast hk
  simp [ht, hm', hk']

noncomputable def coef (n : ℕ) [NeZero n] (d : ℤ) (g : Gam) (j : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (d * g.1 / n)) *
    ZMod.stdAddChar ((d : ZMod n) * (g.2.1 : ZMod n) * (j - (g.2.2 : ZMod n)))

lemma coef_norm (n : ℕ) [NeZero n] (d : ℤ) (g : Gam) (j : ZMod n) :
    starRingEnd ℂ (coef n d g j) * coef n d g j = 1 := by
  have h : ‖coef n d g j‖ = 1 := by
    unfold coef
    rw [norm_mul, AddChar.norm_apply, mul_one]
    have : (2 * Real.pi * Complex.I * (d * g.1 / n) : ℂ)
        = ((2 * Real.pi * (d * g.1 / n) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [Complex.conj_mul', h]; simp

lemma coef_mul (n : ℕ) [NeZero n] (d : ℤ) (g h : Gam) (j : ZMod n) :
    coef n d (mul g h) j = coef n d g j * coef n d h (j - (g.2.2 : ZMod n)) := by
  obtain ⟨t, m, k⟩ := g
  obtain ⟨t', m', k'⟩ := h
  have e1 : (2 * Real.pi * Complex.I * (d * ((t + t' + m * k' : ℝ) : ℂ) / n) : ℂ)
      = 2 * Real.pi * Complex.I * (d * t / n) + 2 * Real.pi * Complex.I * (d * t' / n)
        + 2 * Real.pi * Complex.I * ((d * m * k' : ℤ) : ℂ) / n := by
    push_cast; ring
  have e2 : (d : ZMod n) * ((m + m' : ℤ) : ZMod n) * (j - ((k + k' : ℤ) : ZMod n))
      + ((d * m * k' : ℤ) : ZMod n)
      = (d : ZMod n) * (m : ZMod n) * (j - (k : ZMod n))
        + (d : ZMod n) * (m' : ZMod n) * (j - (k : ZMod n) - (k' : ZMod n)) := by
    push_cast; ring
  have e3 := congrArg (ZMod.stdAddChar (N := n)) e2
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul] at e3
  simp only [coef, mul]
  rw [e1, Complex.exp_add, Complex.exp_add, ← ZMod.stdAddChar_coe]
  linear_combination (Complex.exp (2 * Real.pi * Complex.I * (d * t / n)) *
    Complex.exp (2 * Real.pi * Complex.I * (d * t' / n))) * e3

noncomputable def rep (n : ℕ) [NeZero n] (d : ℤ) (g : Gam) :
    (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) where
  toFun v j := coef n d g j * v (j - (g.2.2 : ZMod n))
  map_add' v w := by ext j; simp [mul_add]
  map_smul' c v := by ext j; simp; ring

lemma rep_central (n : ℕ) [NeZero n] (d : ℤ) (t : ℝ) : rep n d (t, 0, 0) =
    Complex.exp (2 * Real.pi * Complex.I * (d * t / n)) • LinearMap.id := by
  apply LinearMap.ext; intro v; ext j
  simp [rep, coef]

end OMA_Helpers

open OMA.S_mo_69922 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_69922.main := by
  refine ⟨act_mul, act_one, act_free, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, s⟩ ⟨x', y', s'⟩
    constructor
    · rintro ⟨⟨t, m, k⟩, h⟩
      simp only [act, Prod.mk.injEq] at h
      exact ⟨⟨m, h.1.symm⟩, ⟨k, h.2.1.symm⟩⟩
    · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
      refine ⟨(s' - s - m * y, m, k), ?_⟩
      simp only [act, Prod.mk.injEq]
      exact ⟨hm.symm, hk.symm, by ring⟩
  · intro t t'
    simp only [mul, Prod.mk.injEq]
    push_cast
    refine ⟨by ring, by norm_num, by norm_num⟩
  · intro E _ _ ρ h1 hmul p
    refine ⟨?_, ?_⟩
    · intro v
      refine ⟨fun q => ρ q.2.choose v, ⟨?_, ?_⟩, ?_⟩
      · intro q hq
        have h := q.2.choose_spec
        have : q.2.choose = (0, 0, 0) := act_free _ p (h.trans hq)
        simp only [this, h1, LinearMap.id_apply]
      · intro g q q' h
        have a := q.2.choose_spec
        have b := q'.2.choose_spec
        have : q'.2.choose = mul g q.2.choose := by
          apply act_inj _ _ p
          rw [act_mul, a, b, h]
        simp only [this, hmul, LinearMap.comp_apply]
      · rintro f ⟨hf1, hf2⟩
        funext q
        have h := hf2 q.2.choose ⟨p, (0, 0, 0), act_one p⟩ q q.2.choose_spec
        rw [h, hf1 _ rfl]
    · intro B hB f f' hf hf'
      have key : ∀ q : Orbit p, B (f q) (f' q)
          = B (f ⟨p, (0, 0, 0), act_one p⟩) (f' ⟨p, (0, 0, 0), act_one p⟩) := by
        intro q
        obtain ⟨g, hg⟩ := q.2
        rw [hf g ⟨p, (0, 0, 0), act_one p⟩ q hg, hf' g ⟨p, (0, 0, 0), act_one p⟩ q hg, hB]
      intro q q'
      rw [key q, key q']
  · intro n _ d
    refine ⟨rep n d, ?_, ?_, ?_, rep_central n d⟩
    · rw [rep_central]; simp
    · intro g h
      apply LinearMap.ext; intro v; ext j
      simp only [rep, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, coef_mul]
      simp only [mul, Int.cast_add, sub_sub, mul_assoc]
    · intro g v w
      rw [← Equiv.sum_comp (Equiv.subRight (g.2.2 : ZMod n))
        (fun j => starRingEnd ℂ (v j) * w j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [rep, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Equiv.subRight_apply]
      linear_combination (starRingEnd ℂ (v (j - (g.2.2 : ZMod n))) *
        w (j - (g.2.2 : ZMod n))) * coef_norm n d g j
