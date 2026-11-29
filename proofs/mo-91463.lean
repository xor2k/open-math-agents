import OMAStatements.S_mo_91463
import Mathlib

namespace OMA.P_mo_91463

/-- A function on `[0, ∞)` with nonpositive one-sided derivative stays below its initial value. -/
theorem le_init (f f' : ℝ → ℝ)
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf' : ∀ t, 0 ≤ t → f' t ≤ 0) : ∀ t, 0 ≤ t → f t ≤ f 0 := by
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro t ht
      exact (h t ht).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact ((h t ht.le).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [((h t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact hf' t ht.le
  intro t ht
  exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

theorem key1 (a b c d m1 m4 δ1 δ4 : ℝ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : 0 < m1) (h4 : 0 < m4) (hδ1 : 0 < δ1) (hδ4 : 0 < δ4) (hu : δ1 ≤ b - a) (hw : δ4 ≤ d - c) :
    (d - a) * (m4 * ((d - a)⁻¹ * ((d - b)⁻¹ * (d - c)⁻¹))
      - m1 * ((a - b)⁻¹ * ((a - c)⁻¹ * (a - d)⁻¹))) ≤ m4 / δ4 ^ 2 + m1 / δ1 ^ 2 := by
  have e : (d - a) * (m4 * ((d - a)⁻¹ * ((d - b)⁻¹ * (d - c)⁻¹))
      - m1 * ((a - b)⁻¹ * ((a - c)⁻¹ * (a - d)⁻¹)))
      = m4 / ((d - b) * (d - c)) + m1 / ((b - a) * (c - a)) := by
    have n1 : d - a ≠ 0 := by linarith
    have n2 : d - b ≠ 0 := by linarith
    have n3 : d - c ≠ 0 := by linarith
    have n4 : a - b ≠ 0 := by linarith
    have n5 : a - c ≠ 0 := by linarith
    have n6 : a - d ≠ 0 := by linarith
    have n7 : b - a ≠ 0 := by linarith
    have n8 : c - a ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  have p1 : m4 / ((d - b) * (d - c)) ≤ m4 / δ4 ^ 2 := by
    apply div_le_div_of_nonneg_left h4.le (by positivity)
    nlinarith
  have p2 : m1 / ((b - a) * (c - a)) ≤ m1 / δ1 ^ 2 := by
    apply div_le_div_of_nonneg_left h1.le (by positivity)
    nlinarith
  linarith

theorem key2 (a b c d m2 m3 : ℝ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h2 : 0 < m2) (h3 : 0 < m3) :
    (c - b) * (m3 * ((c - a)⁻¹ * ((c - b)⁻¹ * (c - d)⁻¹))
      - m2 * ((b - a)⁻¹ * ((b - c)⁻¹ * (b - d)⁻¹))) ≤ -((m2 + m3) / (d - a) ^ 2) := by
  have e : (c - b) * (m3 * ((c - a)⁻¹ * ((c - b)⁻¹ * (c - d)⁻¹))
      - m2 * ((b - a)⁻¹ * ((b - c)⁻¹ * (b - d)⁻¹)))
      = -(m3 / ((c - a) * (d - c)) + m2 / ((b - a) * (d - b))) := by
    have n1 : c - a ≠ 0 := by linarith
    have n2 : c - b ≠ 0 := by linarith
    have n3 : c - d ≠ 0 := by linarith
    have n4 : b - a ≠ 0 := by linarith
    have n5 : b - c ≠ 0 := by linarith
    have n6 : b - d ≠ 0 := by linarith
    have n7 : d - c ≠ 0 := by linarith
    have n8 : d - b ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  have q1 : 0 < (c - a) * (d - c) := mul_pos (by linarith) (by linarith)
  have q2 : 0 < (b - a) * (d - b) := mul_pos (by linarith) (by linarith)
  have p1 : m3 / (d - a) ^ 2 ≤ m3 / ((c - a) * (d - c)) := by
    apply div_le_div_of_nonneg_left h3.le q1
    nlinarith
  have p2 : m2 / (d - a) ^ 2 ≤ m2 / ((b - a) * (d - b)) := by
    apply div_le_div_of_nonneg_left h2.le q2
    nlinarith
  have : (m2 + m3) / (d - a) ^ 2 = m2 / (d - a) ^ 2 + m3 / (d - a) ^ 2 := by ring
  linarith

/-- The four-point system written out, with no global ordered solution. -/
theorem core (m1 m2 m3 m4 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3) (h4 : 0 < m4)
    (a b c d : ℝ → ℝ)
    (hord : ∀ t, 0 ≤ t → a t < b t ∧ b t < c t ∧ c t < d t)
    (ha : ∀ t, 0 ≤ t → HasDerivWithinAt a
      (m1 * ((a t - b t)⁻¹ * ((a t - c t)⁻¹ * (a t - d t)⁻¹))) (Set.Ici 0) t)
    (hb : ∀ t, 0 ≤ t → HasDerivWithinAt b
      (m2 * ((b t - a t)⁻¹ * ((b t - c t)⁻¹ * (b t - d t)⁻¹))) (Set.Ici 0) t)
    (hc : ∀ t, 0 ≤ t → HasDerivWithinAt c
      (m3 * ((c t - a t)⁻¹ * ((c t - b t)⁻¹ * (c t - d t)⁻¹))) (Set.Ici 0) t)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt d
      (m4 * ((d t - a t)⁻¹ * ((d t - b t)⁻¹ * (d t - c t)⁻¹))) (Set.Ici 0) t) : False := by
  obtain ⟨hab0, hbc0, hcd0⟩ := hord 0 le_rfl
  -- signs of the four velocities
  have sa : ∀ t, 0 ≤ t → m1 * ((a t - b t)⁻¹ * ((a t - c t)⁻¹ * (a t - d t)⁻¹)) ≤ 0 := by
    intro t ht
    obtain ⟨hab, hbc, hcd⟩ := hord t ht
    have i1 : (a t - b t)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have i2 : (a t - c t)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have i3 : (a t - d t)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos h1.le
      (mul_nonpos_of_nonpos_of_nonneg i1.le (mul_pos_of_neg_of_neg i2 i3).le)
  have sb : ∀ t, 0 ≤ t → 0 ≤ m2 * ((b t - a t)⁻¹ * ((b t - c t)⁻¹ * (b t - d t)⁻¹)) := by
    intro t ht
    obtain ⟨hab, hbc, hcd⟩ := hord t ht
    have i1 : 0 < (b t - a t)⁻¹ := inv_pos.mpr (by linarith)
    have i2 : (b t - c t)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have i3 : (b t - d t)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    exact mul_nonneg h2.le (mul_nonneg i1.le (mul_pos_of_neg_of_neg i2 i3).le)
  have sc : ∀ t, 0 ≤ t → m3 * ((c t - a t)⁻¹ * ((c t - b t)⁻¹ * (c t - d t)⁻¹)) ≤ 0 := by
    intro t ht
    obtain ⟨hab, hbc, hcd⟩ := hord t ht
    have i1 : 0 < (c t - a t)⁻¹ := inv_pos.mpr (by linarith)
    have i2 : 0 < (c t - b t)⁻¹ := inv_pos.mpr (by linarith)
    have i3 : (c t - d t)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos h3.le
      (mul_nonpos_of_nonneg_of_nonpos i1.le (mul_nonpos_of_nonneg_of_nonpos i2.le i3.le))
  have sd : ∀ t, 0 ≤ t → 0 ≤ m4 * ((d t - a t)⁻¹ * ((d t - b t)⁻¹ * (d t - c t)⁻¹)) := by
    intro t ht
    obtain ⟨hab, hbc, hcd⟩ := hord t ht
    have i1 : 0 < (d t - a t)⁻¹ := inv_pos.mpr (by linarith)
    have i2 : 0 < (d t - b t)⁻¹ := inv_pos.mpr (by linarith)
    have i3 : 0 < (d t - c t)⁻¹ := inv_pos.mpr (by linarith)
    exact mul_nonneg h4.le (mul_nonneg i1.le (mul_nonneg i2.le i3.le))
  -- the outer gaps do not shrink
  have gap1 : ∀ t, 0 ≤ t → b 0 - a 0 ≤ b t - a t := by
    intro t ht
    have : a t - b t ≤ a 0 - b 0 :=
      le_init (fun s => a s - b s) _ (fun s hs => (ha s hs).sub (hb s hs))
      (fun s hs => by have := sa s hs; have := sb s hs; linarith) t ht
    linarith
  have gap4 : ∀ t, 0 ≤ t → d 0 - c 0 ≤ d t - c t := by
    intro t ht
    have : c t - d t ≤ c 0 - d 0 :=
      le_init (fun s => c s - d s) _ (fun s hs => (hc s hs).sub (hd s hs))
      (fun s hs => by have := sc s hs; have := sd s hs; linarith) t ht
    linarith
  set δ1 := b 0 - a 0 with hδ1
  set δ4 := d 0 - c 0 with hδ4
  have hδ1p : 0 < δ1 := by rw [hδ1]; linarith
  have hδ4p : 0 < δ4 := by rw [hδ4]; linarith
  set K := m4 / δ4 ^ 2 + m1 / δ1 ^ 2 with hK
  have hKp : 0 < K := by rw [hK]; positivity
  set L0 := d 0 - a 0 with hL0
  have hL0p : 0 < L0 := by rw [hL0]; linarith
  -- the spread grows at most like a square root
  have spread : ∀ t, 0 ≤ t → (d t - a t) ^ 2 ≤ L0 ^ 2 + 2 * K * t := by
    intro t ht
    have hder : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => (d s - a s) ^ 2 - 2 * K * s)
        (2 * (d s - a s) ^ 1 * (m4 * ((d s - a s)⁻¹ * ((d s - b s)⁻¹ * (d s - c s)⁻¹))
          - m1 * ((a s - b s)⁻¹ * ((a s - c s)⁻¹ * (a s - d s)⁻¹))) - 2 * K * 1) (Set.Ici 0) s := by
      intro s hs
      exact (((hd s hs).sub (ha s hs)).pow 2).sub ((hasDerivWithinAt_id s _).const_mul (2 * K))
    have : (d t - a t) ^ 2 - 2 * K * t ≤ (d 0 - a 0) ^ 2 - 2 * K * 0 := le_init _ _ hder (fun s hs => by
      obtain ⟨hab, hbc, hcd⟩ := hord s hs
      have := key1 (a s) (b s) (c s) (d s) m1 m4 δ1 δ4 hab hbc hcd h1 h4 hδ1p hδ4p
        (gap1 s hs) (gap4 s hs)
      rw [← hK] at this
      nlinarith) t ht
    rw [hL0]
    linarith
  set μ := m2 + m3 with hμ
  have hμp : 0 < μ := by rw [hμ]; linarith
  -- the Lyapunov function
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < L0 ^ 2 + 2 * K * s := by
    intro s hs
    positivity
  have lyap : ∀ t, 0 ≤ t →
      (c t - b t) ^ 2 + μ / K * Real.log (L0 ^ 2 + 2 * K * t)
        ≤ (c 0 - b 0) ^ 2 + μ / K * Real.log (L0 ^ 2 + 2 * K * 0) := by
    intro t ht
    have hder : ∀ s, 0 ≤ s → HasDerivWithinAt
        (fun s => (c s - b s) ^ 2 + μ / K * Real.log (L0 ^ 2 + 2 * K * s))
        (2 * (c s - b s) ^ 1 * (m3 * ((c s - a s)⁻¹ * ((c s - b s)⁻¹ * (c s - d s)⁻¹))
          - m2 * ((b s - a s)⁻¹ * ((b s - c s)⁻¹ * (b s - d s)⁻¹)))
          + μ / K * ((2 * K * 1) / (L0 ^ 2 + 2 * K * s))) (Set.Ici 0) s := by
      intro s hs
      have hlin : HasDerivWithinAt (fun s : ℝ => L0 ^ 2 + 2 * K * s) (2 * K * 1) (Set.Ici 0) s :=
        ((hasDerivWithinAt_id s _).const_mul (2 * K)).const_add (L0 ^ 2)
      exact (((hc s hs).sub (hb s hs)).pow 2).add
        ((hlin.log (hpos s hs).ne').const_mul (μ / K))
    exact le_init _ _ hder (fun s hs => by
      obtain ⟨hab, hbc, hcd⟩ := hord s hs
      have k2 := key2 (a s) (b s) (c s) (d s) m2 m3 hab hbc hcd h2 h3
      rw [← hμ] at k2
      have hsp := spread s hs
      have hda : 0 < (d s - a s) ^ 2 := by
        have : 0 < d s - a s := by linarith
        positivity
      have h5 : μ / (L0 ^ 2 + 2 * K * s) ≤ μ / (d s - a s) ^ 2 :=
        div_le_div_of_nonneg_left hμp.le hda hsp
      have h6 : μ / K * ((2 * K * 1) / (L0 ^ 2 + 2 * K * s)) = 2 * (μ / (L0 ^ 2 + 2 * K * s)) := by
        have := (hpos s hs).ne'
        field_simp
      rw [h6]
      nlinarith) t ht
  -- contradiction at a large time
  set G := (c 0 - b 0) ^ 2 + μ / K * Real.log (L0 ^ 2 + 2 * K * 0) with hG
  set E := Real.exp ((G + 1) * K / μ) with hE
  have hEp : 0 < E := Real.exp_pos _
  have ht0 : 0 ≤ E / (2 * K) := by positivity
  have hl := lyap (E / (2 * K)) ht0
  have hval : L0 ^ 2 + 2 * K * (E / (2 * K)) = L0 ^ 2 + E := by
    field_simp
  rw [hval] at hl
  have hlog : (G + 1) * K / μ ≤ Real.log (L0 ^ 2 + E) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    rw [← hE]
    nlinarith
  have hmul : G + 1 ≤ μ / K * Real.log (L0 ^ 2 + E) := by
    have h7 : μ / K * ((G + 1) * K / μ) = G + 1 := by
      field_simp
    have h8 : μ / K * ((G + 1) * K / μ) ≤ μ / K * Real.log (L0 ^ 2 + E) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith
  nlinarith [sq_nonneg (c (E / (2 * K)) - b (E / (2 * K)))]

theorem solution' (m : Fin 4 → ℝ) (hm : ∀ j, 0 < m j) :
    ¬ ∃ x : Fin 4 → ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → x 0 t < x 1 t ∧ x 1 t < x 2 t ∧ x 2 t < x 3 t) ∧
      (∀ j : Fin 4, ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (x j)
          (m j * ∏ k ∈ Finset.univ.erase j, (x j t - x k t)⁻¹) (Set.Ici 0) t) := by
  rintro ⟨x, hord, hode⟩
  have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  refine core (m 0) (m 1) (m 2) (m 3) (hm 0) (hm 1) (hm 2) (hm 3) (x 0) (x 1) (x 2) (x 3) hord
    ?_ ?_ ?_ ?_
  · intro t ht
    have := hode 0 t ht
    rw [e0] at this
    simp at this
    convert this using 1
    ring
  · intro t ht
    have := hode 1 t ht
    rw [e1] at this
    simp at this
    convert this using 1
    ring
  · intro t ht
    have := hode 2 t ht
    rw [e2] at this
    simp at this
    convert this using 1
    ring
  · intro t ht
    have := hode 3 t ht
    rw [e3] at this
    simp at this
    convert this using 1
    ring

end OMA.P_mo_91463

theorem OMA.solution : type_of% @OMA.S_mo_91463.main := OMA.P_mo_91463.solution'
