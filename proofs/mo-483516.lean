import OMAStatements.S_mo_483516
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open MvPolynomial OMA.S_mo_483516

namespace HamiltonianProof

lemma mixed (f : MvPolynomial (Fin 2) ℂ) :
    pderiv 0 (pderiv 1 f) = pderiv 1 (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [pderiv_mul, pderiv_X, hp] <;> ring

lemma divergence (f : MvPolynomial (Fin 2) ℂ) : holoDiv (hamField f) = 0 := by
  simp [holoDiv, hamField, mixed]

end HamiltonianProof

open HamiltonianProof

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_483516.main := by
  refine ⟨?_, ?_, ?_, ?_, divergence, ?_⟩
  · intro f g
    unfold poissonBracket
    ring
  · intro f g h
    simp only [poissonBracket, pderiv_mul]
    ring
  · intro f g h
    simp only [poissonBracket, map_sub, pderiv_mul, mixed]
    ring
  · intro f g
    apply Prod.ext <;>
      simp only [lieBracket, hamField, poissonBracket, map_neg, map_sub, pderiv_mul, mixed] <;>
      ring
  · refine ⟨(X 0, 0), ?_, ?_⟩
    · simp [holoDiv]
    · intro f hf
      have h := divergence f
      rw [hf] at h
      simp [holoDiv] at h
