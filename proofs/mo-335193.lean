import OMAStatements.S_mo_335193

open OMA.S_mo_335193
open Matrix

namespace OMA

lemma orientedIncidence_mul_self_entry {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (e : Sym2 V) :
    orientedIncidence G a e * orientedIncidence G a e =
      G.incMatrix ℤ a e * G.incMatrix ℤ a e := by
  simp only [orientedIncidence, SimpleGraph.incMatrix_apply']
  by_cases ha : e ∈ G.incidenceSet a
  · simp only [if_pos ha]
    split_ifs <;> norm_num
  · simp only [if_neg ha]

lemma orientedIncidence_mul_entry_of_ne {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : a ≠ b) (e : Sym2 V) :
    orientedIncidence G a e * orientedIncidence G b e =
      -(G.incMatrix ℤ a e * G.incMatrix ℤ b e) := by
  simp only [orientedIncidence, SimpleGraph.incMatrix_apply']
  by_cases ha : e ∈ G.incidenceSet a
  · by_cases hb : e ∈ G.incidenceSet b
    · simp only [if_pos ha, if_pos hb]
      by_cases hfirst : a = e.out.1
      · have hbfirst : b ≠ e.out.1 := fun h => hab (hfirst.trans h.symm)
        simp only [if_pos hfirst, if_neg hbfirst, one_mul]
      · have he : s(e.out.1, e.out.2) = e := Quot.out_eq e
        have ha' : a ∈ e := ha.2
        have hb' : b ∈ e := hb.2
        rw [← he, Sym2.mem_iff] at ha' hb'
        have hbfirst : b = e.out.1 :=
          hb'.resolve_right fun h => hab ((ha'.resolve_left hfirst).trans h.symm)
        simp only [if_neg hfirst, if_pos hbfirst, mul_one, one_mul]
    · simp only [if_neg hb, mul_zero, neg_zero]
  · simp only [if_neg ha, zero_mul, neg_zero]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_335193.main := by
  intro V instFintype instDecidableEq G instDecidableAdj
  apply Matrix.ext
  intro a b
  have hInc := SimpleGraph.incMatrix_mul_transpose (R := ℤ) G
  by_cases hab : a = b
  · subst b
    have hprod :
        (orientedIncidence G * (orientedIncidence G)ᵀ) a a =
          (G.incMatrix ℤ * (G.incMatrix ℤ)ᵀ) a a := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun e _ => OMA.orientedIncidence_mul_self_entry G a e
    rw [hprod, hInc]
    simp [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix]
  · have hprod :
        (orientedIncidence G * (orientedIncidence G)ᵀ) a b =
          -((G.incMatrix ℤ * (G.incMatrix ℤ)ᵀ) a b) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => OMA.orientedIncidence_mul_entry_of_ne G hab e
    rw [hprod, hInc]
    simp [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, hab]
