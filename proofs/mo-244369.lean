import OMAStatements.S_mo_244369
import Mathlib

/-! Rate one is allowed. Take the field with two elements, length `t`, the whole space as code and
minimum distance `1`. The weight-one words number `n`, and `n <= 2^(n^beta)` eventually because
`log n = o(n^beta)`. All coordinate permutations are symmetries, giving `n!`. -/

namespace OMA.P244369
open OMA.S_mo_244369 Filter Finset
open scoped Topology

lemma weight_eq_one {n : ℕ} (w : Word (ZMod 2) n) (h : weight w = 1) :
    ∃ i, w = Pi.single i 1 := by
  unfold weight at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, funext fun j => ?_⟩
  have hj : j ∈ support w ↔ w j ≠ 0 := by simp [support]
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  by_cases hji : j = i
  · subst hji
    have : j ∈ support w := by rw [hi]; simp
    simpa using h1 _ (hj.mp this)
  · have : j ∉ support w := by rw [hi]; simpa using hji
    have : w j = 0 := by by_contra hc; exact this (hj.mpr hc)
    simp [this, Pi.single_apply, hji]

lemma mult_le (n : ℕ) :
    (OMA.S_mo_244369.multiplicity (⊤ : Code (ZMod 2) n) 1 : ℝ) ≤ n := by
  have : OMA.S_mo_244369.multiplicity (⊤ : Code (ZMod 2) n) 1 ≤ n := by
    unfold OMA.S_mo_244369.multiplicity
    set T : Finset (Word (ZMod 2) n) :=
      (Finset.univ : Finset (Fin n)).image (fun i => (Pi.single i 1 : Word (ZMod 2) n)) with hT
    have h1 : {w : Word (ZMod 2) n | w ∈ (⊤ : Code (ZMod 2) n) ∧ weight w = 1} ⊆ (T : Set _) := by
      intro w hw
      obtain ⟨i, hi⟩ := weight_eq_one w hw.2
      simp only [hT, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨i, hi.symm⟩
    have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h2
    have h3 : T.card ≤ n := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => (Pi.single i 1 : Word (ZMod 2) n))
    omega
  exact_mod_cast this

lemma eventually_le (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ β) := by
  have h := (isLittleO_log_rpow_atTop hβ).def (Real.log_pos one_lt_two)
  have h2 : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ Real.log 2 * ‖(n : ℝ) ^ β‖ :=
    tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h2, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg hn0.le _
  rw [Real.norm_of_nonneg hp] at hn
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_of_nonneg hl] at hn
  rw [Real.rpow_def_of_pos two_pos]
  calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hn0).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end OMA.P244369

theorem OMA.solution : type_of% @OMA.S_mo_244369.main := by
  intro α β hβ hβα hα1
  refine ⟨ZMod 2, inferInstance, inferInstance, fun t => t, fun t => ⊤, fun _ => 1, ?_⟩
  refine ⟨Filter.tendsto_id, 1, 1, 1, 1, one_pos, le_rfl, one_pos, one_pos, one_pos, ?_⟩
  filter_upwards [OMA.P244369.eventually_le β hβ, Filter.eventually_ge_atTop 1] with n hn hn1
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1' : 0 < n := hn1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · refine ⟨⟨Pi.single ⟨0, hn1'⟩ 1, Submodule.mem_top, ?_, ?_⟩, ?_⟩
    · intro h
      have := congrFun h ⟨0, hn1'⟩
      simp at this
    · unfold OMA.S_mo_244369.weight OMA.S_mo_244369.support
      classical
      simp [Pi.single_apply]
      rw [Finset.card_eq_one]
      exact ⟨⟨0, hn1'⟩, by ext; simp⟩
    · intro w _ hw
      unfold OMA.S_mo_244369.weight
      apply Finset.card_pos.mpr
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
      exact ⟨i, by simpa [OMA.S_mo_244369.support] using hi⟩
  · simp only [Nat.cast_one, one_mul]
    exact Real.one_le_rpow hn0 (by linarith)
  · simp only [one_mul]
    exact (OMA.P244369.mult_le n).trans hn
  · simp only [one_mul]
    have : (OMA.S_mo_244369.symmetries (⊤ : OMA.S_mo_244369.Code (ZMod 2) n) : ℕ) = n.factorial := by
      unfold OMA.S_mo_244369.symmetries
      simp [Set.ncard_univ]
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [this]
    exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)
