import OMAStatements.S_mo_280674
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open scoped BigOperators
open OMA.S_mo_280674

namespace CechProof

private def differential {I V : Type*} [AddCommGroup V] {n : ℕ}
    (c : (Fin n → I) → V) (σ : Fin (n + 1) → I) : V :=
  ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j : ℕ)) • c (σ ∘ j.succAbove)

private theorem cons_face {I : Type*} {n : ℕ} (a : I) (σ : Fin (n + 1) → I)
    (j : Fin (n + 1)) :
    Fin.cons a σ ∘ j.succ.succAbove = Fin.cons a (σ ∘ j.succAbove) := by
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp [Function.comp_def]
  · simp

private theorem differential_cons {I V : Type*} [AddCommGroup V] {n : ℕ}
    (c : (Fin (n + 1) → I) → V) (a : I) (σ : Fin (n + 1) → I) :
    differential c (Fin.cons a σ) = c σ - differential (fun τ => c (Fin.cons a τ)) σ := by
  unfold differential
  rw [Fin.sum_univ_succ]
  have hzero : Fin.cons a σ ∘ (0 : Fin (n + 2)).succAbove = σ := by
    funext k
    simp
  simp only [hzero, Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, cons_face,
    pow_succ, mul_neg_one, neg_zsmul, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem differential_square {I V : Type*} [AddCommGroup V] (n : ℕ)
    (c : (Fin n → I) → V) (σ : Fin (n + 2) → I) :
    differential (differential c) σ = 0 := by
  induction n with
  | zero =>
    rw [← Fin.cons_self_tail σ, differential_cons]
    have hc (τ : Fin 1 → I) : differential c τ = c Fin.elim0 := by
      unfold differential
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_zsmul]
      congr 1
      funext j
      exact Fin.elim0 j
    rw [hc]
    simp_rw [hc]
    simp [differential]
  | succ n ih =>
    rw [← Fin.cons_self_tail σ, differential_cons]
    simp_rw [differential_cons c]
    rw [sub_eq_zero]
    unfold differential at ⊢
    simp only [zsmul_sub, Finset.sum_sub_distrib]
    have hz := ih (fun τ => c (Fin.cons (σ 0) τ)) (Fin.tail σ)
    unfold differential at hz
    rw [hz, sub_zero]

private theorem good_subcover {M I : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    (U : I → Set M) (P : Set M → Prop) (h : IsGoodCover U P) :
    ∃ J : Set I, J.Countable ∧ IsGoodCover (fun j : J => U j.1) P := by
  classical
  obtain ⟨J, hJ, hUnion⟩ := TopologicalSpace.isOpen_iUnion_countable U h.1.1
  refine ⟨J, hJ, ⟨fun j => h.1.1 j, ?_⟩, ?_⟩
  · simpa only [Set.iUnion_subtype, h.1.2] using hUnion
  · intro s hs hi
    have he : (⋂ j ∈ s, U j.1) = ⋂ i ∈ s.image Subtype.val, U i := by
      ext x
      simp only [Set.mem_iInter, Finset.mem_image]
      constructor
      · rintro hx i ⟨j, hj, rfl⟩
        exact hx j hj
      · exact fun hx j hj => hx j ⟨j, hj, rfl⟩
    rw [he] at hi ⊢
    exact h.2 _ (hs.image _) hi

private theorem diff_zero_degree {M I V : Type*} [AddCommGroup V]
    (c : (Fin 1 → I) → M → V) (σ : Fin 2 → I) (x : M) :
    cechDiff c σ x = c (fun _ => σ 1) x - c (fun _ => σ 0) x := by
  have h₀ : σ ∘ (0 : Fin 2).succAbove = fun _ => σ 1 := by
    funext j
    fin_cases j
    rfl
  have h₁ : σ ∘ (1 : Fin 2).succAbove = fun _ => σ 0 := by
    funext j
    fin_cases j
    rfl
  unfold cechDiff
  rw [Fin.sum_univ_two, h₀, h₁]
  simp [sub_eq_add_neg]

private theorem cocycle_pair {M I V : Type*} [AddCommGroup V]
    (U : I → Set M) (c : (Fin 1 → I) → M → V)
    (hc : ∀ (σ : Fin 2 → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0)
    {x : M} {i j : I} (hi : x ∈ U i) (hj : x ∈ U j) :
    c (fun _ => i) x = c (fun _ => j) x := by
  let σ : Fin 2 → I := Fin.cons j (fun _ => i)
  have ho : x ∈ CechOverlap U σ := by
    apply Set.mem_iInter.mpr
    intro k
    refine Fin.cases ?_ (fun _ => ?_) k
    · exact hj
    · exact hi
  have h := hc σ x ho
  rw [diff_zero_degree, sub_eq_zero] at h
  exact h

private theorem weighted_eq {I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (w : I →₀ R) (hw : w.sum (fun _ r => r) = 1) (f : I → V) (v : V)
    (hf : ∀ i ∈ w.support, f i = v) :
    w.sum (fun i r => r • f i) = v := by
  calc
    w.sum (fun i r => r • f i) = ∑ i ∈ w.support, w i • v :=
      Finset.sum_congr rfl fun i hi => congrArg (fun z => w i • z) (hf i hi)
    _ = v := by
      have hs : (∑ i ∈ w.support, w i) = 1 := hw
      rw [← Finset.sum_smul, hs, one_smul]

private theorem glue_at {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (U : I → Set M) (ρ : M → (I →₀ R)) (hρ : IsPartitionOfUnity U ρ)
    (c : (Fin 1 → I) → M → V)
    (hc : ∀ (σ : Fin 2 → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0)
    (i : I) (x : M) (hi : x ∈ U i) :
    cechGlue ρ c x = c (fun _ => i) x := by
  apply weighted_eq _ (hρ.2 x)
  intro j hj
  exact cocycle_pair U c hc (hρ.1 x j (Finsupp.mem_support_iff.mp hj)) hi

private theorem cons_swap {I : Type*} {n : ℕ} (a : I) (σ : Fin (n + 1) → I)
    (i : Fin n) :
    Fin.cons a (σ ∘ Equiv.swap i.castSucc i.succ) =
      Fin.cons a σ ∘ Equiv.swap i.succ.castSucc i.succ.succ := by
  have he : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
  rw [he]
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
      (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
    simp
  · change σ (Equiv.swap i.castSucc i.succ l) =
      (Fin.cons a σ : Fin (n + 2) → I) (Equiv.swap i.castSucc.succ i.succ.succ l.succ)
    have h : Equiv.swap i.castSucc.succ i.succ.succ l.succ =
        (Equiv.swap i.castSucc i.succ l).succ := by
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      simp only [Fin.succ_inj]
      split_ifs <;> rfl
    rw [h, Fin.cons_succ]

private theorem homotopy_alt {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {p : ℕ} (ρ : M → (I →₀ R)) (c : (Fin (p + 2) → I) → M → V)
    (hc : IsAlternatingCochain c) : IsAlternatingCochain (cechHomotopy ρ c) := by
  constructor
  · intro σ i j hij hσ x
    unfold cechHomotopy Finsupp.sum
    apply Finset.sum_eq_zero
    intro a _
    change (ρ x) a • c (Fin.cons a σ) x = 0
    rw [hc.1 (Fin.cons a σ) i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)) hσ x, smul_zero]
  · intro σ i x
    unfold cechHomotopy Finsupp.sum
    simp_rw [cons_swap, hc.2, smul_neg, Finset.sum_neg_distrib]

private theorem homotopy_cocycle {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (U : I → Set M) (ρ : M → (I →₀ R)) (hρ : IsPartitionOfUnity U ρ)
    (p : ℕ) (c : (Fin (p + 2) → I) → M → V)
    (hc : ∀ (σ : Fin (p + 3) → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0)
    (σ : Fin (p + 2) → I) (x : M) (hx : x ∈ CechOverlap U σ) :
    cechDiff (cechHomotopy ρ c) σ x = c σ x := by
  unfold cechDiff cechHomotopy Finsupp.sum
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [smul_comm ((-1 : ℤ) ^ _), ← Finset.smul_sum]
  change (ρ x).sum (fun a r => r • differential (fun τ => c (Fin.cons a τ) x) σ) = c σ x
  apply weighted_eq _ (hρ.2 x)
  intro a ha
  have ho : x ∈ CechOverlap U (Fin.cons a σ) := by
    apply Set.mem_iInter.mpr
    intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · exact hρ.1 x a (Finsupp.mem_support_iff.mp ha)
    · exact Set.mem_iInter.mp hx l
  have hz := hc (Fin.cons a σ) x ho
  change differential (fun τ => c τ x) (Fin.cons a σ) = 0 at hz
  rw [differential_cons, sub_eq_zero] at hz
  exact hz.symm

end CechProof

open CechProof in
theorem OMA.solution : type_of% @OMA.S_mo_280674.main := by
  refine ⟨?_, ?_, fun _ _ _ _ => good_subcover, ?_⟩
  · intro M I V _ p c σ x
    exact differential_square (p + 1) (fun τ => c τ x) σ
  · intro M I R V _ _ _ U ρ hρ
    refine ⟨?_, ?_, ?_⟩
    · intro f σ x
      rw [diff_zero_degree]
      exact sub_self _
    · intro c hc
      refine ⟨glue_at U ρ hρ c hc, ?_⟩
      intro g hg
      funext x
      symm
      exact weighted_eq (ρ x) (hρ.2 x) _ _ fun i hi =>
        (hg i x (hρ.1 x i (Finsupp.mem_support_iff.mp hi))).symm
    · intro p c
      exact ⟨homotopy_alt ρ c, homotopy_cocycle U ρ hρ p c⟩
  · intro M I R V _ _ _ U J ρ ρJ hρ hρJ c hc
    funext x
    exact weighted_eq (ρJ x) (hρJ.2 x) _ _ fun j hj =>
      (glue_at U ρ hρ c hc j.1 x (hρJ.1 x j (Finsupp.mem_support_iff.mp hj))).symm
