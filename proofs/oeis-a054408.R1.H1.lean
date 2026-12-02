import OMAReductions.R_oeis_a054408_R1
import Mathlib

namespace OMA.A054408H1

open OMA.S_oeis_a054408

lemma ps_succ (a : ℕ → ℕ) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a (n + 1) := by
  unfold partialSum
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
    ext x; simp [Finset.mem_Icc]; omega]
  rw [Finset.sum_insert]
  · ring
  · simp [Finset.mem_Icc]

lemma ps_zero (a : ℕ → ℕ) : partialSum a 0 = 0 := by
  unfold partialSum
  simp

lemma us_succ (a : ℕ → ℕ) (n : ℕ) :
    used a (n + 1) = insert (a (n + 1)) (used a n) := by
  unfold used
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
    ext x; simp [Finset.mem_Icc]; omega]
  simp

lemma us_zero (a : ℕ → ℕ) : used a 0 = ∅ := by
  unfold used
  simp

lemma ex (st : Finset ℕ × ℕ) : ∃ m : ℕ, 0 < m ∧ m ∉ st.1 ∧ (st.2 + m).Prime := by
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (st.2 + st.1.sup id + 1)
  refine ⟨p - st.2, by omega, ?_, by rwa [show st.2 + (p - st.2) = p by omega]⟩
  intro hm
  have := Finset.le_sup (f := id) hm
  simp at this
  omega

noncomputable def nxt (st : Finset ℕ × ℕ) : ℕ := by
  classical
  exact Nat.find (ex st)

noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 0)
  | n + 1 => (insert (nxt (state n)) (state n).1, (state n).2 + nxt (state n))

noncomputable def seq : ℕ → ℕ
  | 0 => 0
  | n + 1 => nxt (state n)

lemma seq_state : ∀ n, used seq n = (state n).1 ∧ partialSum seq n = (state n).2
  | 0 => by simp [us_zero, ps_zero, state]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := seq_state n
    rw [us_succ, ps_succ, h1, h2]
    simp [state, seq]

end OMA.A054408H1

theorem OMA.solution : OMA.R_oeis_a054408_R1.H1 := by
  classical
  refine ⟨OMA.A054408H1.seq, fun n => ?_⟩
  obtain ⟨h1, h2⟩ := OMA.A054408H1.seq_state n
  unfold OMA.S_oeis_a054408.eligible
  rw [h1, h2]
  refine ⟨?_, fun m hm => ?_⟩
  · show _ ∧ _ ∧ _
    simp only [OMA.A054408H1.seq, OMA.A054408H1.nxt]
    convert Nat.find_spec (OMA.A054408H1.ex (OMA.A054408H1.state n))
  · simp only [OMA.A054408H1.seq, OMA.A054408H1.nxt]
    convert Nat.find_min' (OMA.A054408H1.ex (OMA.A054408H1.state n)) hm
