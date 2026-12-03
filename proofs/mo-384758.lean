import OMAStatements.S_mo_384758
import Mathlib

namespace OMA.H384758
open OMA.S_mo_384758 Filter Topology

lemma lim_mem (S : Set (Fin 2 → ℂ)) (s : ℕ → Fin 2 → ℂ) (hs : ∀ n, s n ∈ S)
    (hl : Tendsto s atTop (𝓝 0)) : (0 : Fin 2 → ℂ) ∈ zcl S := by
  intro f hf
  have h1 : Tendsto (fun n => MvPolynomial.eval (s n) f) atTop (𝓝 (MvPolynomial.eval 0 f)) :=
    ((MvPolynomial.continuous_eval f).tendsto 0).comp hl
  have h2 : (fun n => MvPolynomial.eval (s n) f) = fun _ => 0 := funext fun n => hf _ (hs n)
  rw [h2] at h1
  exact (tendsto_nhds_unique h1 tendsto_const_nhds)

lemma tz : Tendsto (fun n : ℕ => ((1 / ((n:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Complex.ofReal_zero] at this
  exact this

lemma pos (n : ℕ) : ((1 / ((n:ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
  have : (1 / ((n:ℝ) + 1) : ℝ) ≠ 0 := by positivity
  exact_mod_cast this
end OMA.H384758

theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  open OMA.S_mo_384758 OMA.H384758 Filter Topology in
  intro h
  have e : zcl ((Z₁ ∩ Z₂) \ Y) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    have := hp 1 (by
      intro s hs
      exfalso
      exact hs.2 (by
        have a : s 0 = 0 := hs.1.1
        have b : s 0 = s 1 := hs.1.2
        show s 1 = 0
        rw [← b, a]))
    simp at this
  have m1 : (0 : Fin 2 → ℂ) ∈ zcl (Z₁ \ Y) := by
    refine lim_mem _ (fun n => ![0, ((1 / ((n:ℝ) + 1) : ℝ) : ℂ)]) (fun n => ⟨by simp [Z₁], by simpa [Y] using pos n⟩) ?_
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa using tendsto_const_nhds
    · simpa using tz
  have m2 : (0 : Fin 2 → ℂ) ∈ zcl (Z₂ \ Y) := by
    refine lim_mem _ (fun n => ![((1 / ((n:ℝ) + 1) : ℝ) : ℂ), ((1 / ((n:ℝ) + 1) : ℝ) : ℂ)]) (fun n => ⟨by simp [Z₂], by simpa [Y] using pos n⟩) ?_
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa using tz
    · simpa using tz
  have : (0 : Fin 2 → ℂ) ∈ zcl ((Z₁ ∩ Z₂) \ Y) := by rw [← h]; exact ⟨m1, m2⟩
  rw [e] at this
  exact this
