import OMAStatements.S_mo_508213
import Mathlib

namespace OMA.S_mo_508213

lemma pa_succ (l : List ℤ) (k : ℕ) :
    partialAlt l (k + 1) = l.getD k 0 - partialAlt l k := by
  unfold partialAlt
  rw [Finset.sum_Icc_succ_top (by omega)]
  have : ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * l.getD (j - 1) 0
      = - ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - j) * l.getD (j - 1) 0 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    have : k + 1 - j = (k - j) + 1 := by omega
    rw [this, pow_succ]; ring
  rw [this]; simp; ring

lemma one_end (l : List ℤ) (hv : Valid l) (i : ℕ) (hi : i < l.length) (h1 : l.getD i 0 = 1) :
    i = 0 ∨ i = l.length - 1 := by
  by_contra hc
  push_neg at hc
  have a := hv.2 i (by omega) (by omega)
  have b := hv.2 (i + 1) (by omega) (by omega)
  rw [pa_succ, h1] at b
  omega

end OMA.S_mo_508213

theorem OMA.solution : type_of% @OMA.S_mo_508213.main := by
  refine ⟨?_, ?_⟩
  · intro l _ hv i hi h1
    exact OMA.S_mo_508213.one_end l hv i hi h1
  · rintro ⟨l, hp, hv⟩
    have hlen : l.length = 6 := by simpa using hp.length_eq
    have hmem : ∀ x ∈ l, x = 1 ∨ x = 2 := by
      intro x hx
      have := hp.subset hx
      simp at this
      omega
    have e := OMA.S_mo_508213.one_end l hv
    have c1 := hp.count_eq 1
    have c2 := hp.count_eq 2
    match l, hlen with
    | [a, b, c, d, e', f], _ =>
      have hb := e 1 (by simp) 
      have hc := e 2 (by simp)
      have hd := e 3 (by simp)
      have he := e 4 (by simp)
      simp at hb hc hd he
      have mb := hmem b (by simp)
      have mc := hmem c (by simp)
      have md := hmem d (by simp)
      have me := hmem e' (by simp)
      have : b = 2 := by tauto
      have : c = 2 := by tauto
      have : d = 2 := by tauto
      have : e' = 2 := by tauto
      subst_vars
      simp [List.count_cons] at c2
      omega
