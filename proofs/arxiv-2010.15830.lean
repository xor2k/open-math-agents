import OMAStatements.S_arxiv_2010_15830

open MeasureTheory
open scoped ENNReal

namespace OMA.S_arxiv_2010_15830

variable {d : ℕ}

private theorem measurableSet_escape (A : Finset (Site d)) : MeasurableSet (escape A) := by
  rw [escape, Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  exact A.finite_toSet.measurableSet.compl.preimage (measurable_pi_apply (j + 1))

private def lastVisit (A : Finset (Site d)) (i : A × ℕ) : Set (Path d) :=
  atSite i.2 i.1 ∩ (fun (p : Path d) j => p (i.2 + j)) ⁻¹' escape A

private theorem mem_lastVisit {A : Finset (Site d)} {y : A} {n : ℕ} {p : Path d} :
    p ∈ lastVisit A (y, n) ↔ p n = (y : Site d) ∧ ∀ k > n, p k ∉ A := by
  change (p n = (y : Site d) ∧ ∀ j : ℕ, p (n + (j + 1)) ∉ A) ↔ _
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
    simpa only [Nat.add_assoc] using h j
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun j => h _ (by omega)⟩

private theorem measurableSet_lastVisit (A : Finset (Site d)) (i : A × ℕ) :
    MeasurableSet (lastVisit A i) := by
  have hat : MeasurableSet (atSite i.2 (i.1 : Site d)) :=
    (MeasurableSet.singleton (i.1 : Site d)).preimage (measurable_pi_apply i.2)
  have hshift : Measurable (fun (p : Path d) (j : ℕ) => p (i.2 + j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (i.2 + j)
  exact hat.inter ((measurableSet_escape A).preimage hshift)

private theorem lastVisit_disjoint (A : Finset (Site d)) :
    Pairwise (Function.onFun Disjoint (lastVisit A)) := by
  rintro ⟨y, n⟩ ⟨z, m⟩ hne
  change Disjoint (lastVisit A (y, n)) (lastVisit A (z, m))
  rw [Set.disjoint_left]
  intro p hp hq
  rw [mem_lastVisit] at hp hq
  rcases lt_trichotomy n m with hlt | heq | hgt
  · apply hp.2 m hlt
    rw [hq.1]
    exact z.property
  · subst m
    exact hne (Prod.ext (Subtype.ext (hp.1.symm.trans hq.1)) rfl)
  · apply hq.2 n hgt
    rw [hp.1]
    exact y.property

private theorem measure_lastVisit (X : Walk d) (x : Site d) (A : Finset (Site d))
    (y : A) (n : ℕ) :
    X.law x (lastVisit A (y, n)) = X.law x (atSite n y) * X.law y (escape A) :=
  X.markov x y n (escape A) (measurableSet_escape A)

/-- Last-exit decomposition of the probability of hitting a finite set. -/
private theorem measure_hit (X : Walk d) (x : Site d) (A : Finset (Site d)) :
    X.law x (hit A) = ∑ y ∈ A, green X x y * X.law y (escape A) := by
  classical
  have hevents : hit A =ᵐ[X.law x] ⋃ i, lastVisit A i := by
    filter_upwards [X.transient x A] with p hp
    apply propext
    change p ∈ hit A ↔ p ∈ ⋃ i, lastVisit A i
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨N, hN⟩ := hp
      let n := Nat.findGreatest (fun k => p k ∈ A) N
      have hmN : m ≤ N := le_of_not_gt fun h => hN m h hm
      have hn : p n ∈ A := Nat.findGreatest_spec (P := fun k => p k ∈ A) hmN hm
      refine ⟨(⟨p n, hn⟩, n), mem_lastVisit.mpr ⟨rfl, ?_⟩⟩
      intro k hk hmem
      have hkN : k ≤ N := le_of_not_gt fun h => hN k h hmem
      exact (not_le_of_gt hk) (Nat.le_findGreatest (P := fun k => p k ∈ A) hkN hmem)
    · rintro ⟨⟨y, n⟩, hi⟩
      exact ⟨n, (mem_lastVisit.mp hi).1 ▸ y.property⟩
  rw [measure_congr hevents, measure_iUnion (lastVisit_disjoint A) (measurableSet_lastVisit A),
    ENNReal.tsum_prod', tsum_fintype]
  simp_rw [measure_lastVisit, ENNReal.tsum_mul_right]
  exact Finset.sum_attach A (fun y => green X x y * X.law y (escape A))

private theorem crossTerm_eq_hit (X : Walk d) (A B : Finset (Site d)) :
    crossTerm X A B =
      (2 * (d : ℝ≥0∞)) * ∑ x ∈ A, X.law x (escape A) * X.law x (hit B) := by
  unfold crossTerm
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [measure_hit, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _

private theorem crossTerm_mono_right (X : Walk d) (A : Finset (Site d))
    {B B' : Finset (Site d)} (hB : B ⊆ B') : crossTerm X A B ≤ crossTerm X A B' := by
  have hhit : hit B ⊆ hit B' := fun _ ⟨n, hn⟩ => ⟨n, hB hn⟩
  rw [crossTerm_eq_hit, crossTerm_eq_hit]
  exact mul_le_mul_right (Finset.sum_le_sum fun x _ =>
    mul_le_mul_right (measure_mono hhit) (X.law x (escape A))) _

private theorem crossTerm_comm (X : Walk d) (hsymm : ∀ x y, green X x y = green X y x)
    (A B : Finset (Site d)) : crossTerm X A B = crossTerm X B A := by
  unfold crossTerm
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [hsymm x y]
  ac_rfl

private theorem crossTerm_ne_top (X : Walk d) (A B : Finset (Site d)) :
    crossTerm X A B ≠ ⊤ := by
  rw [crossTerm_eq_hit]
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top d)) ?_
  refine ENNReal.sum_ne_top.mpr fun x _ => ?_
  let := X.probability x
  exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

end OMA.S_arxiv_2010_15830

open OMA.S_arxiv_2010_15830

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_15830.main := by
  intro d X hsymm _ A A' B B' hA hB
  apply ENNReal.toReal_mono (crossTerm_ne_top X A' B')
  calc
    crossTerm X A B = crossTerm X B A := crossTerm_comm X hsymm A B
    _ ≤ crossTerm X B A' := crossTerm_mono_right X B hA
    _ = crossTerm X A' B := crossTerm_comm X hsymm B A'
    _ ≤ crossTerm X A' B' := crossTerm_mono_right X A' hB
