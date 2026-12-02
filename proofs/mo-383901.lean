import OMAStatements.S_mo_383901
import Mathlib

namespace OMA.helper383901

noncomputable def phi : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun q := (q.1 * Real.exp q.2, q.2)
  invFun q := (q.1 * Real.exp (-q.2), q.2)
  left_inv q := by
    ext
    · simp [mul_assoc, ← Real.exp_add]
    · simp
  right_inv q := by
    ext
    · simp [mul_assoc, ← Real.exp_add]
    · simp

lemma fix_iff (q : ℝ × ℝ) : phi q = q ↔ q.1 = 0 ∨ q.2 = 0 := by
  obtain ⟨x, y⟩ := q
  simp only [phi, Equiv.coe_fn_mk, Prod.mk.injEq, and_true]
  constructor
  · intro h
    have : x * (Real.exp y - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; have := Real.exp_eq_one_iff y |>.mp (by linarith); exact this
  · rintro (h | h) <;> simp [h]

open Filter Topology in
lemma no_reg (c : ℕ) :
    ¬ OMA.S_mo_383901.IsRegularLevelSetAt {q | phi q = q} (0,0) c := by
  rintro ⟨U, hU, h0, F, hF, hsurj, hS⟩
  have hmem : ∀ q ∈ U, (q.1 = 0 ∨ q.2 = 0) → F q = 0 := by
    intro q hq hq0
    have h1 : q ∈ {q | phi q = q} ∩ U := ⟨(fix_iff q).mpr hq0, hq⟩
    rw [hS] at h1
    exact h1.2
  have hnhds : U ∈ 𝓝 ((0:ℝ), (0:ℝ)) := hU.mem_nhds h0
  have hFd : HasFDerivAt F (fderiv ℝ F (0,0)) (0,0) :=
    ((hF.contDiffAt hnhds).differentiableAt (by norm_num)).hasFDerivAt
  have hdir : ∀ v : ℝ × ℝ, (v.1 = 0 ∨ v.2 = 0) →
      (∀ t : ℝ, (t • v).1 = 0 ∨ (t • v).2 = 0) → fderiv ℝ F (0,0) v = 0 := by
    intro v hv hv'
    have hγ : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const v
    have h1 : HasDerivAt (fun t : ℝ => F (t • v)) (fderiv ℝ F (0,0) v) 0 := by
      have hF0 : HasFDerivAt F (fderiv ℝ F (0,0)) ((fun t : ℝ => t • v) 0) := by
        rw [show (fun t : ℝ => t • v) 0 = ((0:ℝ),(0:ℝ)) from Prod.ext (by simp) (by simp)]; exact hFd
      have := hF0.comp_hasDerivAt (0:ℝ) hγ
      exact this
    have hev : ∀ᶠ t in 𝓝 (0:ℝ), t • v ∈ U := by
      have hc : Continuous fun t : ℝ => t • v := by fun_prop
      have := hc.tendsto 0
      simp only [zero_smul] at this
      exact this.eventually (by exact hnhds)
    have h2 : HasDerivAt (fun t : ℝ => F (t • v)) 0 0 := by
      refine (hasDerivAt_const (0:ℝ) (0 : Fin c → ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht using hmem _ ht (hv' t)
    exact h1.unique h2
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hev : ∀ᶠ t in 𝓝 (0:ℝ), (t, t) ∈ U := by
      have hc : Continuous fun t : ℝ => (t, t) := by fun_prop
      exact (hc.tendsto 0).eventually (by exact hnhds)
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      : ∀ᶠ t in 𝓝[≠] (0:ℝ), (t, t) ∈ U ∧ t ≠ 0).exists
    have h1 : (t, t) ∈ {q | phi q = q} ∩ U := by
      rw [hS]; exact ⟨ht, Subsingleton.elim _ _⟩
    exact ht0 (((fix_iff _).mp h1.1).elim id id)
  · have hz : fderiv ℝ F (0,0) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      have e : v = (v.1, 0) + (0, v.2) := by ext <;> simp
      rw [e, map_add]
      have a := hdir (v.1, 0) (by simp) (by intro t; simp)
      have b := hdir (0, v.2) (by simp) (by intro t; simp)
      simp only [ContinuousLinearMap.zero_apply]
      rw [a, b]; simp
    obtain ⟨v, hv⟩ := hsurj (fun _ => 1)
    rw [hz] at hv
    have := congrFun hv ⟨0, hc⟩
    simp at this

end OMA.helper383901

open OMA.helper383901 in
theorem OMA.solution : type_of% @OMA.S_mo_383901.main := by
  refine ⟨phi, ?_, ?_, (0,0), ?_, fun c => no_reg c⟩
  · show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ => (q.1 * Real.exp q.2, q.2))
    fun_prop
  · show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ => (q.1 * Real.exp (-q.2), q.2))
    fun_prop
  · simp [phi]
