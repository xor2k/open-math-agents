import OMAStatements.S_mo_140916

namespace OMA.S_mo_140916

private theorem dist_eq_max4 (one : Bool) (x p : Point) :
    dist one x p = max4 (forms one x p) := by
  let a := x.1 - p.1
  let b := x.2 - p.2
  cases one with
  | false =>
    change max |a| |b| = max (max a (-a)) (max b (-b))
    simp only [abs_eq_max_neg]
  | true =>
    change |a| + |b| = max (max (a + b) (a - b)) (max (-a + b) (-a - b))
    rw [sub_eq_add_neg a b, sub_eq_add_neg (-a) b, ← add_max, ← add_max, ← max_add,
      ← abs_eq_max_neg, ← abs_eq_max_neg]

private theorem le_max4 (f : Fin 4 → ℝ) (i : Fin 4) : f i ≤ max4 f := by
  unfold max4
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem dist_eq_form_of_max {one : Bool} {x p : Point} {i : Fin 4}
    (hi : ∀ k, forms one x p k ≤ forms one x p i) : dist one x p = forms one x p i := by
  rw [dist_eq_max4]
  exact le_antisymm (max_le (max_le (hi 0) (hi 1)) (max_le (hi 2) (hi 3))) (le_max4 _ i)

private theorem exists_max_form (one : Bool) (x p : Point) :
    ∃ i : Fin 4, ∀ k, forms one x p k ≤ forms one x p i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (forms one x p) Finset.univ_nonempty
  exact ⟨i, fun k => hi k (Finset.mem_univ k)⟩

private theorem dist_rotate (x p : Point) :
    dist true x p = dist false (rotate x) (rotate p) := by
  let a := x.1 - p.1
  let b := x.2 - p.2
  have hadd : (rotate x).1 - (rotate p).1 = a + b := by
    dsimp [rotate, a, b]
    ring
  have hsub : (rotate x).2 - (rotate p).2 = a - b := by
    dsimp [rotate, a, b]
    ring
  rw [dist_eq_max4 true, dist_eq_max4 false]
  change max (max (a + b) (a - b)) (max (-a + b) (-a - b)) =
    max (max ((rotate x).1 - (rotate p).1) (-((rotate x).1 - (rotate p).1)))
      (max ((rotate x).2 - (rotate p).2) (-((rotate x).2 - (rotate p).2)))
  have hnegAdd : -a - b = -(a + b) := by ring
  have hnegSub : -a + b = -(a - b) := by ring
  rw [hadd, hsub, hnegAdd, hnegSub, max_comm (-(a - b)) (-(a + b)), max_max_max_comm]

end OMA.S_mo_140916

open OMA.S_mo_140916

theorem OMA.solution : type_of% @OMA.S_mo_140916.main := by
  refine ⟨dist_eq_max4, ?_, ?_, dist_rotate⟩
  · intro one p q x
    constructor
    · intro heq
      obtain ⟨i, hi⟩ := exists_max_form one x p
      obtain ⟨j, hj⟩ := exists_max_form one x q
      exact ⟨i, j, hi, hj, (dist_eq_form_of_max hi).symm.trans (heq.trans (dist_eq_form_of_max hj))⟩
    · rintro ⟨i, j, hi, hj, heq⟩
      rwa [dist_eq_form_of_max hi, dist_eq_form_of_max hj]
  · intro one S p q hp hq x
    simp only [Set.mem_inter_iff, cell, Set.mem_ofPred_eq]
    constructor
    · intro ⟨hp_le, hq_le⟩
      have heq := le_antisymm (hp_le q hq) (hq_le p hp)
      obtain ⟨i, hi⟩ := exists_max_form one x p
      obtain ⟨j, hj⟩ := exists_max_form one x q
      have hpi := dist_eq_form_of_max hi
      have hqj := dist_eq_form_of_max hj
      refine ⟨i, j, hi, hj, hpi.symm.trans (heq.trans hqj), ?_⟩
      intro r hr
      obtain ⟨k, hk⟩ := exists_max_form one x r
      exact ⟨k, by simpa only [hpi, dist_eq_form_of_max hk] using hp_le r hr⟩
    · rintro ⟨i, j, hi, hj, heq, hle⟩
      have hdist : S_mo_140916.dist one x p = S_mo_140916.dist one x q := by
        rwa [dist_eq_form_of_max hi, dist_eq_form_of_max hj]
      have hp_le : ∀ r ∈ S, S_mo_140916.dist one x p ≤ S_mo_140916.dist one x r := by
        intro r hr
        obtain ⟨k, hk⟩ := hle r hr
        rw [dist_eq_form_of_max hi, dist_eq_max4 one x r]
        exact hk.trans (le_max4 _ k)
      exact ⟨hp_le, fun r hr => hdist.ge.trans (hp_le r hr)⟩
