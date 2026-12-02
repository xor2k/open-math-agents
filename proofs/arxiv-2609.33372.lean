import OMAStatements.S_arxiv_2609_33372
import Mathlib

namespace OMA.P2609

lemma rec2 (r s c : ℝ) (u z m : ℕ → ℝ)
    (hz : ∀ k, z (k + 1) = r * z k + u k) (hm : ∀ k, m (k + 1) = s * m k + c * z k) (k : ℕ) :
    m (k + 2) = (r + s) * m (k + 1) - r * s * m k + c * u k := by
  have h1 := hm (k + 1)
  have h2 := hz k
  have h3 := hm k
  rw [h1, h2]
  linear_combination (-r) * h3

lemma swap (r s c : ℝ) (u z m z' m' : ℕ → ℝ) (hz0 : z 0 = 0) (hm0 : m 0 = 0) (hz0' : z' 0 = 0)
    (hm0' : m' 0 = 0)
    (hz : ∀ k, z (k + 1) = r * z k + u k) (hm : ∀ k, m (k + 1) = s * m k + c * z k)
    (hz' : ∀ k, z' (k + 1) = s * z' k + u k) (hm' : ∀ k, m' (k + 1) = r * m' k + c * z' k) :
    ∀ k, m' k = m k := by
  have key : ∀ k, m' k = m k ∧ m' (k + 1) = m (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [hm0, hm0'], ?_⟩
      rw [hm 0, hm' 0, hm0, hm0', hz0, hz0']; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [rec2 r s c u z m hz hm k, rec2 s r c u z' m' hz' hm' k, ih.1, ih.2]
      ring
  exact fun k => (key k).1

end OMA.P2609

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_33372.main := by
  refine ⟨fun r s c u z m hz0 hm0 hz hm k => OMA.P2609.rec2 r s c u z m hz hm k,
    fun r s c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm' =>
      OMA.P2609.swap r s c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm', ?_⟩
  intro c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm'
  refine OMA.P2609.swap (-(-0.2 : ℝ)) (1 + (-0.6 : ℝ)) c u z m z' m' hz0 hm0 hz0' hm0' hz hm ?_ ?_
  · intro k; rw [hz' k]; norm_num
  · intro k; rw [hm' k]; norm_num
