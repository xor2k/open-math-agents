import OMAStatements.S_mo_199624
import Mathlib

namespace OMA.P_mo_199624

open S_mo_199624
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma bernoulli_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Finset V) :
    0 ≤ S_mo_199624.bernoulli p s := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact hp
  · exact sub_nonneg.mpr hp'

private lemma bernoulli_eq (p : ℝ) (s : Finset V) :
    S_mo_199624.bernoulli p s = (∏ _i ∈ s, p) * ∏ _i ∈ sᶜ, (1 - p) := by
  rw [S_mo_199624.bernoulli, Finset.prod_ite]
  simp [Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]

/-- Give each vertex of `A` weight zero when it is absent from the sample. -/
private lemma inclusion_bernoulli (p : ℝ) (A : Finset V) :
    inclusion (S_mo_199624.bernoulli p) A = p ^ A.card := by
  let g : V → ℝ := fun i => if i ∈ A then 0 else 1 - p
  have hprod : (∏ i : V, (p + g i)) = p ^ A.card := by
    simp only [g, add_ite, add_zero, add_sub_cancel]
    rw [Fintype.prod_ite_mem A (fun _ => p), Finset.prod_const]
  rw [← hprod, Fintype.prod_add (fun _ : V => p) g]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : A ⊆ s
  · have hg : (∏ i ∈ sᶜ, g i) = ∏ i ∈ sᶜ, (1 - p) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hn : i ∉ s := Finset.mem_compl.mp hi
      exact if_neg (fun hiA => hn (hs hiA))
    rw [if_pos hs, bernoulli_eq, hg]
  · have hex : ∃ i ∈ A, i ∉ s := by
      simpa only [Finset.subset_iff, not_forall, exists_prop] using hs
    obtain ⟨i, hiA, his⟩ := hex
    have hg : (∏ j ∈ sᶜ, g j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.mpr his) (if_pos hiA)
    rw [if_neg hs, hg, mul_zero]

private lemma sum_bernoulli (p : ℝ) : (∑ s : Finset V, S_mo_199624.bernoulli p s) = 1 := by
  simpa [inclusion] using inclusion_bernoulli p (∅ : Finset V)

private lemma inclusion_det (p : ℝ) (A : Finset V) :
    inclusion (S_mo_199624.bernoulli p) A =
      ((kernel p).submatrix (fun i : A => (i : V)) (fun i : A => (i : V))).det := by
  rw [inclusion_bernoulli, kernel, Matrix.submatrix_diagonal _ _ Subtype.val_injective,
    Matrix.det_diagonal]
  simp

private lemma goodMass_pos (E : Finset (V × V)) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    0 < goodMass E p := by
  classical
  have hfree : Free E ∅ := by simp [Free]
  have hterm : 0 < S_mo_199624.bernoulli p (∅ : Finset V) := by
    simp [S_mo_199624.bernoulli, sub_pos.mpr hp']
  refine hterm.trans_le ?_
  unfold goodMass
  simpa only [if_pos hfree] using
    Finset.single_le_sum (f := fun s => if Free E s then S_mo_199624.bernoulli p s else 0)
      (fun s _ => by split_ifs <;> first | exact bernoulli_nonneg hp hp'.le s | rfl)
      (Finset.mem_univ (∅ : Finset V))

private lemma goodMass_le_one (E : Finset (V × V)) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    goodMass E p ≤ 1 := by
  classical
  rw [← sum_bernoulli (V := V) p]
  apply Finset.sum_le_sum
  intro s _
  split_ifs
  · rfl
  · exact bernoulli_nonneg hp hp' s

private lemma hardCore_nonneg (E : Finset (V × V)) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p < 1) (s : Finset V) : 0 ≤ hardCore E p s := by
  classical
  unfold hardCore
  split_ifs
  · exact div_nonneg (bernoulli_nonneg hp hp'.le s) (goodMass_pos E hp hp').le
  · rfl

private lemma sum_hardCore (E : Finset (V × V)) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    (∑ s, hardCore E p s) = 1 := by
  classical
  calc
    (∑ s, hardCore E p s) =
        ∑ s, (if Free E s then S_mo_199624.bernoulli p s else 0) / goodMass E p := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : Free E s <;> simp [hardCore, hs]
    _ = 1 := by
      rw [← Finset.sum_div, ← goodMass, div_self (goodMass_pos E hp hp').ne']

private lemma tv_eq (E : Finset (V × V)) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    tv (hardCore E p) (S_mo_199624.bernoulli p) = 1 - goodMass E p := by
  classical
  have habs (s : Finset V) :
      |hardCore E p s - S_mo_199624.bernoulli p s| =
        hardCore E p s + S_mo_199624.bernoulli p s - 2 * (if Free E s then S_mo_199624.bernoulli p s else 0) := by
    by_cases hs : Free E s
    · have hle : S_mo_199624.bernoulli p s ≤ hardCore E p s := by
        rw [hardCore, if_pos hs, le_div_iff₀ (goodMass_pos E hp hp')]
        exact mul_le_of_le_one_right (bernoulli_nonneg hp hp'.le s)
          (goodMass_le_one E hp hp'.le)
      rw [abs_of_nonneg (sub_nonneg.mpr hle), if_pos hs]
      ring
    · rw [hardCore, if_neg hs, if_neg hs, zero_sub, abs_neg,
        abs_of_nonneg (bernoulli_nonneg hp hp'.le s)]
      ring
  simp_rw [tv, habs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_hardCore E hp hp', sum_bernoulli]
  rw [← goodMass]
  ring

private lemma tv_le (E : Finset (V × V)) (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    tv (hardCore E p) (S_mo_199624.bernoulli p) ≤ E.card * p ^ 2 := by
  classical
  rw [tv_eq E hp hp']
  have hbad : 1 - goodMass E p =
      ∑ s : Finset V, if Free E s then 0 else S_mo_199624.bernoulli p s := by
    rw [← sum_bernoulli (V := V) p, goodMass, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  rw [hbad]
  calc
    -- A sample containing an edge contributes its mass at least once on the right.
    _ ≤ ∑ s : Finset V, ∑ e ∈ E, if {e.1, e.2} ⊆ s then S_mo_199624.bernoulli p s else 0 := by
      apply Finset.sum_le_sum
      intro s _
      have hnonneg (e : V × V) :
          0 ≤ if {e.1, e.2} ⊆ s then S_mo_199624.bernoulli p s else 0 := by
        split_ifs <;> first | exact bernoulli_nonneg hp hp'.le s | rfl
      by_cases hs : Free E s
      · rw [if_pos hs]
        exact Finset.sum_nonneg (fun e _ => hnonneg e)
      · rw [if_neg hs]
        simp only [Free, not_forall, not_not] at hs
        obtain ⟨e, he, he₁, he₂⟩ := hs
        have hsub : {e.1, e.2} ⊆ s :=
          Finset.insert_subset_iff.mpr ⟨he₁, Finset.singleton_subset_iff.mpr he₂⟩
        simpa only [if_pos hsub] using Finset.single_le_sum (fun e _ => hnonneg e) he
    _ = E.card * p ^ 2 := by
      rw [Finset.sum_comm]
      change (∑ e ∈ E, inclusion (S_mo_199624.bernoulli p) {e.1, e.2}) = _
      calc
        _ = ∑ _e ∈ E, p ^ 2 := Finset.sum_congr rfl (fun e he => by
          rw [inclusion_bernoulli, Finset.card_pair (hE e he)])
        _ = _ := by simp [nsmul_eq_mul]

private def path : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}

open scoped Classical in
private lemma sum_path_free (f : Finset (Fin 3) → ℝ) :
    (∑ s : Finset (Fin 3), if Free path s then f s else 0) =
      f ∅ + f {0} + f {1} + f {2} + f {0, 2} := by
  classical
  let sets : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}, {0, 2}}
  have hsets : ∀ s : Finset (Fin 3), Free path s ↔ s ∈ sets := by
    unfold Free sets
    decide
  have hfilter : Finset.univ.filter (Free path) = sets := by
    ext s
    simpa using hsets s
  rw [← Finset.sum_filter, hfilter]
  unfold sets
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

open scoped Classical in
private lemma path_inclusion_sum (p : ℝ) (A : Finset (Fin 3)) :
    inclusion (hardCore path p) A =
      (∑ s : Finset (Fin 3), if Free path s then
        (if A ⊆ s then S_mo_199624.bernoulli p s / goodMass path p else 0) else 0) := by
  classical
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : Free path s <;> by_cases hA : A ⊆ s <;> simp [hardCore, hs, hA]

private lemma path_goodMass (p : ℝ) :
    goodMass path p = 1 - p ^ 2 * (2 - p) := by
  rw [goodMass, sum_path_free]
  simp (disch := decide) [S_mo_199624.bernoulli, Fin.prod_univ_three]
  ring

private lemma path_left (p : ℝ) :
    inclusion (hardCore path p) {0} = p * (1 - p) / goodMass path p := by
  rw [path_inclusion_sum, sum_path_free]
  simp (disch := decide) [S_mo_199624.bernoulli, Fin.prod_univ_three]
  ring

private lemma path_right (p : ℝ) :
    inclusion (hardCore path p) {2} = p * (1 - p) / goodMass path p := by
  rw [path_inclusion_sum, sum_path_free]
  simp (disch := decide) [S_mo_199624.bernoulli, Fin.prod_univ_three]
  ring

private lemma path_endpoints (p : ℝ) :
    inclusion (hardCore path p) {0, 2} = p ^ 2 * (1 - p) / goodMass path p := by
  rw [path_inclusion_sum, sum_path_free]
  simp (disch := decide) [S_mo_199624.bernoulli, Fin.prod_univ_three,
    show ({0, 2} : Finset (Fin 3)) ≠ {0} by decide,
    show ({0, 2} : Finset (Fin 3)) ≠ {1} by decide, pow_two, mul_right_comm]

omit [Fintype V] in
private lemma det_singleton (K : Matrix V V ℂ) (i : V) :
    (K.submatrix (fun j : (↑({i} : Finset V)) => (j : V))
      (fun j : (↑({i} : Finset V)) => (j : V))).det = K i i := by
  let : Unique (↑({i} : Finset V)) :=
    ⟨⟨⟨i, Finset.mem_singleton_self i⟩⟩,
      fun j => Subtype.ext (Finset.mem_singleton.mp j.property)⟩
  rw [Matrix.det_unique]
  rfl

omit [Fintype V] in
private lemma det_pair (K : Matrix V V ℂ) {i j : V} (hij : i ≠ j) :
    (K.submatrix (fun k : (↑({i, j} : Finset V)) => (k : V))
      (fun k : (↑({i, j} : Finset V)) => (k : V))).det =
        K i i * K j j - K i j * K j i := by
  let f : Fin 2 → ↑({i, j} : Finset V) := ![⟨i, by simp⟩, ⟨j, by simp⟩]
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hij (congrArg Subtype.val hab)).elim
      · exact (hij (congrArg Subtype.val hab).symm).elim
      · rfl
    · rintro ⟨k, hk⟩
      rcases Finset.mem_insert.mp hk with hki | hkj
      · exact ⟨0, Subtype.ext hki.symm⟩
      · exact ⟨1, Subtype.ext (Finset.mem_singleton.mp hkj).symm⟩
  let e := Equiv.ofBijective f hf
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  rfl

private lemma hermitian_pair_le (Q : Finset V → ℝ) {K : Matrix V V ℂ}
    (hK : K.IsHermitian) (hdet : ∀ A : Finset V, (inclusion Q A : ℂ) =
      (K.submatrix (fun i : A => (i : V)) (fun i : A => (i : V))).det)
    {i j : V} (hij : i ≠ j) :
    inclusion Q {i, j} ≤ inclusion Q {i} * inclusion Q {j} := by
  have hi := hdet {i}
  have hj := hdet {j}
  have hp := hdet {i, j}
  rw [det_singleton] at hi hj
  have hconj : K j i = (starRingEnd ℂ) (K i j) := (hK.apply j i).symm
  rw [det_pair K hij, ← hi, ← hj, hconj, Complex.mul_conj, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub] at hp
  have hreal := Complex.ofReal_injective hp
  linarith [Complex.normSq_nonneg (K i j)]

private lemma path_covariance {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    inclusion (hardCore path p) {0} * inclusion (hardCore path p) {2} <
      inclusion (hardCore path p) {0, 2} := by
  have hg := goodMass_pos path hp.le hp'
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  rw [path_left, path_right, path_endpoints]
  have hdiff :
      p ^ 2 * (1 - p) / goodMass path p -
          (p * (1 - p) / goodMass path p) * (p * (1 - p) / goodMass path p) =
        p ^ 3 * (1 - p) ^ 3 / goodMass path p ^ 2 := by
    field_simp [hg.ne']
    rw [path_goodMass]
    ring
  apply sub_pos.mp
  rw [hdiff]
  positivity

end OMA.P_mo_199624

open OMA.S_mo_199624 OMA.P_mo_199624 in
theorem OMA.solution : type_of% @OMA.S_mo_199624.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ E hE p hp hp'
    refine ⟨bernoulli_nonneg hp hp'.le, sum_bernoulli p, ?_, inclusion_det p,
      hardCore_nonneg E hp hp', sum_hardCore E hp hp', tv_eq E hp hp', tv_le E hE hp hp'⟩
    exact Matrix.posSemidef_diagonal_iff.mpr (fun _ => hp)
  · intro p hp hp'
    constructor
    · change tv (hardCore path p) (OMA.S_mo_199624.bernoulli p) = _
      rw [tv_eq path hp.le hp', path_goodMass, sub_sub_cancel]
    · rintro ⟨K, hK, hdet⟩
      exact (not_le_of_gt (path_covariance hp hp'))
        (hermitian_pair_le _ hK hdet (i := 0) (j := 2) (by decide))
