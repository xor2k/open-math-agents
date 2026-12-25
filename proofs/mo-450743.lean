import OMAStatements.S_mo_450743
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_450743

lemma compact_of (S : Set (Fin 5 → ℝ)) (hS : IsClosed S) (M : ℝ) (hM : 1 ≤ M)
    (h : ∀ p ∈ S, ∀ i, p i ^ 2 ≤ M) : IsCompact S := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := fun _ : Fin 5 => -M) (b := fun _ : Fin 5 => M)) hS ?_
  intro p hp
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := h p hp i
    show -M ≤ p i
    nlinarith
  · have := h p hp i
    show p i ≤ M
    nlinarith

lemma slice_compact : IsCompact slice := by
  refine compact_of _ ?_ 1 le_rfl ?_
  · have h1 : IsClosed {p : Fin 5 → ℝ | η p p = 1} :=
      isClosed_eq (by unfold η; fun_prop) continuous_const
    have h2 : IsClosed {p : Fin 5 → ℝ | p 0 = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · rintro p ⟨h1, h2⟩ i
    simp only [dS, Set.mem_setOf_eq, η, h2] at h1
    have s1 := sq_nonneg (p 1)
    have s2 := sq_nonneg (p 2)
    have s3 := sq_nonneg (p 3)
    have s4 := sq_nonneg (p 4)
    fin_cases i
    · show p 0 ^ 2 ≤ 1
      rw [h2]; norm_num
    · show p 1 ^ 2 ≤ 1
      linarith
    · show p 2 ^ 2 ≤ 1
      linarith
    · show p 3 ^ 2 ≤ 1
      linarith
    · show p 4 ^ 2 ≤ 1
      linarith

lemma surf_compact (T : ℝ) : IsCompact (Surf T) := by
  refine compact_of _ ?_ (1 + T ^ 2) (by nlinarith [sq_nonneg T]) ?_
  · have h1 : IsClosed {p : Fin 5 → ℝ | p 0 = T} :=
      isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {p : Fin 5 → ℝ | p 4 = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {p : Fin 5 → ℝ | p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 + T ^ 2} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  · rintro p ⟨h1, h2, h3⟩ i
    fin_cases i <;> simp [h1, h2] <;>
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3), sq_nonneg T]

lemma null_part (p k : V) (hp : p ∈ dS) (hk : η k k = 0) (hpk : η p k = 0) (h0 : k ≠ 0) :
    (∀ s : ℝ, p + s • k ∈ dS) ∧ ∃! s : ℝ, p + s • k ∈ slice := by
  have hd : ∀ s : ℝ, p + s • k ∈ dS := by
    intro s
    simp only [dS, Set.mem_setOf_eq, η, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    linear_combination hp + 2 * s * hpk + s ^ 2 * hk
  have hk0 : k 0 ≠ 0 := by
    intro h
    apply h0
    simp only [η, h] at hk
    funext i
    fin_cases i <;> simp <;> first
      | exact h
      | nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3), sq_nonneg (k 4)]
  refine ⟨hd, -p 0 / k 0, ⟨hd _, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · rintro s ⟨-, hs⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs
    rw [eq_div_iff hk0]
    linarith

lemma time_part (p u : V) (hp : p ∈ dS) (hu : η u u = -1) (hpu : η p u = 0) (h0 : 0 < u 0) :
    (∀ s : ℝ, Real.cosh s • p + Real.sinh s • u ∈ dS) ∧
      ∃! s : ℝ, Real.cosh s • p + Real.sinh s • u ∈ slice := by
  have hd : ∀ s : ℝ, Real.cosh s • p + Real.sinh s • u ∈ dS := by
    intro s
    have hc := Real.cosh_sq s
    simp only [dS, Set.mem_setOf_eq, η, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    linear_combination Real.cosh s ^ 2 * hp + 2 * Real.cosh s * Real.sinh s * hpu +
      Real.sinh s ^ 2 * hu + hc
  have hlt : p 0 ^ 2 + 1 ≤ u 0 ^ 2 := by
    simp only [dS, Set.mem_setOf_eq, η] at *
    have cs : (p 1 * u 1 + p 2 * u 2 + p 3 * u 3 + p 4 * u 4) ^ 2 ≤
        (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + p 4 ^ 2) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2) := by
      nlinarith [sq_nonneg (p 1 * u 2 - p 2 * u 1), sq_nonneg (p 1 * u 3 - p 3 * u 1),
        sq_nonneg (p 1 * u 4 - p 4 * u 1), sq_nonneg (p 2 * u 3 - p 3 * u 2),
        sq_nonneg (p 2 * u 4 - p 4 * u 2), sq_nonneg (p 3 * u 4 - p 4 * u 3)]
    rw [show p 1 * u 1 + p 2 * u 2 + p 3 * u 3 + p 4 * u 4 = p 0 * u 0 by linarith,
      show p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + p 4 ^ 2 = 1 + p 0 ^ 2 by linarith,
      show u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 = u 0 ^ 2 - 1 by linarith] at cs
    nlinarith
  have hD : 0 < u 0 ^ 2 - p 0 ^ 2 := by linarith
  set D := Real.sqrt (u 0 ^ 2 - p 0 ^ 2) with hDdef
  have hDp : 0 < D := Real.sqrt_pos.2 hD
  have hDs : D ^ 2 = u 0 ^ 2 - p 0 ^ 2 := Real.sq_sqrt hD.le
  have key : ∀ s : ℝ, Real.cosh s * p 0 + Real.sinh s * u 0 = 0 ↔ Real.sinh s = -p 0 / D := by
    intro s
    have hc := Real.cosh_sq s
    have hcp := Real.cosh_pos s
    rw [eq_div_iff hDp.ne']
    constructor
    · intro h
      have h2 : (Real.cosh s * D) ^ 2 = (u 0) ^ 2 := by
        have : (Real.cosh s * p 0) ^ 2 = (Real.sinh s * u 0) ^ 2 := by
          rw [show Real.cosh s * p 0 = -(Real.sinh s * u 0) by linarith]; ring
        rw [mul_pow, hDs]
        linear_combination (u 0) ^ 2 * hc - this
      have h3 : Real.cosh s * D = u 0 := by
        rwa [sq_eq_sq₀ (by positivity) h0.le] at h2
      apply mul_left_cancel₀ hcp.ne'
      linear_combination h + Real.sinh s * h3
    · intro h
      have h2 : (Real.cosh s * D) ^ 2 = (u 0) ^ 2 := by
        have : (Real.sinh s * D) ^ 2 = (p 0) ^ 2 := by rw [h]; ring
        linear_combination D ^ 2 * hc + this + hDs
      have h3 : Real.cosh s * D = u 0 := by
        rwa [sq_eq_sq₀ (by positivity) h0.le] at h2
      rw [← h3]
      linear_combination Real.cosh s * h
  refine ⟨hd, Real.arsinh (-p 0 / D), ⟨hd _, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (key _).2 (Real.sinh_arsinh _)
  · rintro s ⟨-, hs⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs
    rw [← (key s).1 hs, Real.arsinh_sinh]

lemma normal_ex (T e : ℝ) (he : e ^ 2 = 1) (p : V) (hp : p ∈ Surf T) (R : ℝ) (hR : 0 < R)
    (hR2 : R ^ 2 = 1 + T ^ 2) :
    FutureNullNormal T p ![R, T / R * p 1, T / R * p 2, T / R * p 3, e] := by
  obtain ⟨h0, h4, h⟩ := hp
  have hc : T / R * R = T := by field_simp
  generalize T / R = c at *
  refine ⟨by simpa using hR, ?_, ?_, ?_⟩
  · simp [η]
    linear_combination c ^ 2 * h - c ^ 2 * hR2 + (c * R + T) * hc + he - hR2
  · simp [η, h0, h4]
    linear_combination c * h - c * hR2 + R * hc
  · intro v v0 v4 hv
    simp [η, v0, v4] at hv ⊢
    linear_combination c * hv

lemma accel (T : ℝ) (hT : T < 0) (p : V) (hp : p ∈ Surf T) (k : V) (hk : FutureNullNormal T p k)
    (γ γ' : ℝ → V) (a : V) (hγ : ∀ s, γ s ∈ Surf T) (h0 : γ 0 = p)
    (h1 : ∀ s, HasDerivAt γ (γ' s) s) (h2 : HasDerivAt γ' a 0)
    (hn : η (γ' 0) (γ' 0) = 1) : 0 < η a k := by
  have d1 : ∀ i s, HasDerivAt (fun t => γ t i) (γ' s i) s := fun i s => hasDerivAt_pi.1 (h1 s) i
  have d2 : ∀ i, HasDerivAt (fun t => γ' t i) (a i) 0 := fun i => hasDerivAt_pi.1 h2 i
  have z0 : ∀ s, γ' s 0 = 0 := fun s => (d1 0 s).unique (by
    rw [show (fun t => γ t 0) = fun _ => T from funext fun t => (hγ t).1]
    exact hasDerivAt_const s T)
  have z4 : ∀ s, γ' s 4 = 0 := fun s => (d1 4 s).unique (by
    rw [show (fun t => γ t 4) = fun _ => (0 : ℝ) from funext fun t => (hγ t).2.1]
    exact hasDerivAt_const s 0)
  have a0 : a 0 = 0 := (d2 0).unique (by
    rw [show (fun t => γ' t 0) = fun _ => (0 : ℝ) from funext z0]
    exact hasDerivAt_const _ _)
  have a4 : a 4 = 0 := (d2 4).unique (by
    rw [show (fun t => γ' t 4) = fun _ => (0 : ℝ) from funext z4]
    exact hasDerivAt_const _ _)
  have o : ∀ s, γ s 1 * γ' s 1 + γ s 2 * γ' s 2 + γ s 3 * γ' s 3 = 0 := by
    intro s
    have h := (((d1 1 s).fun_pow 2).fun_add ((d1 2 s).fun_pow 2)).fun_add ((d1 3 s).fun_pow 2)
    rw [show (fun t => γ t 1 ^ 2 + γ t 2 ^ 2 + γ t 3 ^ 2) = fun _ => 1 + T ^ 2 from
      funext fun t => (hγ t).2.2] at h
    have := h.unique (hasDerivAt_const s _)
    norm_num at this
    linarith
  have o2 : p 1 * a 1 + p 2 * a 2 + p 3 * a 3 = -1 := by
    have h := (((d1 1 0).fun_mul (d2 1)).fun_add ((d1 2 0).fun_mul (d2 2))).fun_add
      ((d1 3 0).fun_mul (d2 3))
    rw [show (fun t => γ t 1 * γ' t 1 + γ t 2 * γ' t 2 + γ t 3 * γ' t 3) = fun _ => (0 : ℝ) from
      funext o] at h
    have := h.unique (hasDerivAt_const _ _)
    rw [h0] at this
    simp only [η, z0, z4] at hn
    linarith
  obtain ⟨p0, p4, pp⟩ := hp
  obtain ⟨k0, -, hpk, hv⟩ := hk
  have e1 := hv ![0, p 2, -p 1, 0, 0] (by simp) (by simp) (by simp [η]; ring)
  have e2 := hv ![0, p 3, 0, -p 1, 0] (by simp) (by simp) (by simp [η]; ring)
  have e3 := hv ![0, 0, p 3, -p 2, 0] (by simp) (by simp) (by simp [η]; ring)
  simp [η] at e1 e2 e3
  simp only [η, p0, p4] at hpk
  have fin : (1 + T ^ 2) * η a k = -T * k 0 := by
    simp only [η, a0, a4]
    rw [← pp]
    linear_combination (p 1 * a 1 + p 2 * a 2 + p 3 * a 3) * hpk + T * k 0 * o2 +
      (a 1 * p 2 - a 2 * p 1) * e1 + (a 1 * p 3 - a 3 * p 1) * e2 + (a 2 * p 3 - a 3 * p 2) * e3
  have : 0 < -T * k 0 := mul_pos (by linarith) k0
  rw [← fin] at this
  exact pos_of_mul_pos_right this (by positivity)

end OMA_Helpers

open OMA_Helpers OMA.S_mo_450743 in
theorem OMA.solution : type_of% @OMA.S_mo_450743.main := by
  refine ⟨⟨slice_compact, ![0, 1, 0, 0, 0], ?_, ?_⟩, null_part, time_part, ?_, ?_⟩
  · simp [dS, η]
  · simp
  · intro T hT
    have hR : 0 < Real.sqrt (1 + T ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hR2 : Real.sqrt (1 + T ^ 2) ^ 2 = 1 + T ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨?_, surf_compact T, ⟨![T, Real.sqrt (1 + T ^ 2), 0, 0, 0], ?_⟩, ?_⟩
    · rintro p ⟨h0, h4, h⟩
      simp only [dS, Set.mem_setOf_eq, η, h0, h4]
      linarith
    · refine ⟨by simp, by simp, ?_⟩
      simp [hR2]
    · intro p hp
      refine ⟨⟨_, _, normal_ex T 1 (by norm_num) p hp _ hR hR2,
        normal_ex T (-1) (by norm_num) p hp _ hR hR2, ?_⟩, ?_⟩
      · rintro ⟨c, hc⟩
        have c0 := congrFun hc 0
        have c4 := congrFun hc 4
        simp at c0 c4
        rw [← c4] at c0
        linarith
      · intro k hk γ γ' a h1 h2 h3 h4 h5
        exact accel T hT p hp k hk γ γ' a h1 h2 h3 h4 h5
  · intro B S _ _ _ _ _ _ hS f hf ho
    apply hS
    have h1 : IsCompact (Set.range f) := isCompact_range hf
    have h2 : IsClopen (Set.range f) := ⟨h1.isClosed, ho.isOpen_range⟩
    rw [h2.eq_univ (Set.range_nonempty f)] at h1
    exact ⟨h1⟩
