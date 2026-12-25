import OMAStatements.S_mo_408179

open OMA.S_mo_408179
open Pointwise

namespace NOB

theorem body_eq {n : ℕ} (a : Fin n → ℕ) :
    okounkovBody a = Set.Icc 0 (fun i => (a i : ℝ)) := by
  classical
  apply Set.Subset.antisymm
  · apply closedConvexHull_min _ (convex_Icc _ _) isClosed_Icc
    rintro v ⟨m, hm, s, hs, α, ⟨hα, -⟩, hv⟩
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [hv i]; simp only [Pi.zero_apply]; positivity
    · rw [hv i, div_le_iff₀ hm0]
      have h1 : α i ≤ m * a i := (MvPolynomial.monomial_le_degreeOf i hα).trans (hs i)
      have h2 : (α i : ℝ) ≤ (m : ℝ) * (a i : ℝ) := by exact_mod_cast h1
      linarith
  · have hbox : Set.Icc (0 : Fin n → ℝ) (fun i => (a i : ℝ)) =
        convexHull ℝ (Set.univ.pi (fun i => ({0, (a i : ℝ)} : Set ℝ))) := by
      rw [convexHull_pi, ← Set.pi_univ_Icc]
      congr 1
      funext i
      rw [convexHull_pair, segment_eq_Icc (by positivity)]
      rfl
    rw [hbox]
    refine subset_trans (convexHull_mono ?_) convexHull_subset_closedConvexHull
    intro v hv
    have hc : ∀ i, ∃ k : ℕ, k ≤ a i ∧ v i = (k : ℝ) := by
      intro i
      have h := hv i (Set.mem_univ i)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · exact ⟨0, Nat.zero_le _, by simpa using h⟩
      · exact ⟨a i, le_rfl, h⟩
    choose k hk hvk using hc
    let α : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm k
    have hsupp : (MvPolynomial.monomial α (1 : ℂ)).support = {α} := by
      rw [MvPolynomial.support_monomial, if_neg one_ne_zero]
    refine ⟨1, le_rfl, MvPolynomial.monomial α 1, ?_, α, ⟨?_, ?_⟩, ?_⟩
    · intro i
      rw [MvPolynomial.degreeOf_le_iff]
      intro m hm
      rw [hsupp, Finset.mem_singleton] at hm
      subst hm
      simpa [α] using hk i
    · rw [hsupp]; exact Finset.mem_singleton_self _
    · intro β hβ
      rw [hsupp, Finset.mem_singleton] at hβ
      rw [hβ]
    · intro i
      rw [hvk i]; simp [α]

theorem vol_box {n : ℕ} (x : Fin n → ℝ) (hx : 0 ≤ x) :
    MeasureTheory.volume.real (Set.Icc 0 x) = ∏ i, x i := by
  rw [MeasureTheory.measureReal_def, Real.volume_Icc_pi_toReal hx]
  simp

theorem box_add {n : ℕ} (x y : Fin n → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Set.Icc 0 x + Set.Icc 0 y = Set.Icc 0 (x + y) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨add_nonneg hu.1 hv.1, add_le_add hu.2 hv.2⟩
  · intro z hz
    refine ⟨fun i => min (z i) (x i), ⟨fun i => le_min (hz.1 i) (hx i), fun i => min_le_right _ _⟩,
      fun i => z i - min (z i) (x i), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp
    · have h1 : z i ≤ x i + y i := hz.2 i
      have h2 : 0 ≤ y i := hy i
      change z i - min (z i) (x i) ≤ y i
      rcases min_cases (z i) (x i) with h | h <;> linarith [h.1]
    · funext i
      simp

theorem box_sum {n : ℕ} {ι : Type} (x : ι → Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (S : Finset ι) :
    ∑ i ∈ S, Set.Icc 0 (x i) = Set.Icc 0 (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; rfl
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih,
      box_add _ _ (hx i) (Finset.sum_nonneg fun j _ => hx j)]

theorem sum_bij_perm {n : ℕ} {R : Type} [CommRing R] (h : (Fin n → Fin n) → R)
    [DecidablePred (fun f : Fin n → Fin n => Function.Bijective f)] :
    ∑ f, (if Function.Bijective f then h f else 0) = ∑ σ : Equiv.Perm (Fin n), h σ := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩
  · intro σ _ τ _ h; exact DFunLike.coe_injective h
  · intro f hf
    exact ⟨Equiv.ofBijective f (Finset.mem_filter.1 hf).2, Finset.mem_univ _, rfl⟩
  · intros; rfl

theorem inter_eq_perm {n : ℕ} (A : Fin n → Fin n → ℕ) :
    intersectionNumber A = ∑ σ : Equiv.Perm (Fin n), ∏ i, (A i (σ i) : ℤ) := by
  classical
  unfold intersectionNumber
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum, ← sum_bij_perm (fun f => ∏ i, (A i (f i) : ℤ))]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.coeff_C_mul]
  have hX : (∏ i, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℤ)) =
      MvPolynomial.monomial (∑ i, Finsupp.single (f i) 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    rfl
  rw [hX, MvPolynomial.coeff_monomial]
  have hiff : (∑ i, Finsupp.single (f i) 1 = Finsupp.equivFunOnFinite.symm (fun _ : Fin n => 1)) ↔
      Function.Bijective f := by
    constructor
    · intro h
      apply Finite.surjective_iff_bijective.1
      intro j
      by_contra hj
      push Not at hj
      have := DFunLike.congr_fun h j
      rw [Finsupp.finsetSum_apply] at this
      simp [hj] at this
    · intro h
      ext j
      rw [Finsupp.finsetSum_apply]
      have := h.sum_comp (fun i => (Finsupp.single i 1 : Fin n →₀ ℕ) j)
      rw [this]
      simp [Finsupp.single_apply]
  by_cases hf : Function.Bijective f
  · rw [if_pos (hiff.2 hf), if_pos hf, mul_one]
  · rw [if_neg (fun h => hf (hiff.1 h)), if_neg hf, mul_zero]

theorem sign_sum {n : ℕ} (T : Finset (Fin n)) :
    ∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) * (if T ⊆ S then 1 else 0) =
      if T = Finset.univ then 1 else 0 := by
  classical
  have h := Finset.prod_add (fun _ : Fin n => (1 : ℝ)) (fun i => if i ∈ T then 0 else -1)
    Finset.univ
  rw [Finset.powerset_univ] at h
  have hL : (∏ i : Fin n, ((1 : ℝ) + if i ∈ T then 0 else -1)) =
      if T = Finset.univ then 1 else 0 := by
    by_cases hT : T = Finset.univ
    · subst hT; simp
    · rw [if_neg hT]
      obtain ⟨i, hi⟩ : ∃ i, i ∉ T := by
        by_contra hc
        push Not at hc
        exact hT (Finset.eq_univ_iff_forall.2 hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [← hL, h]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, one_mul]
  by_cases hTS : T ⊆ S
  · rw [if_pos hTS, mul_one]
    have h1 : ∏ i ∈ Finset.univ \ S, (if i ∈ T then (0 : ℝ) else -1) =
        ∏ _i ∈ Finset.univ \ S, (-1 : ℝ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [if_neg (fun hiT => (Finset.mem_sdiff.1 hi).2 (hTS hiT))]
    rw [h1, Finset.prod_const, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
  · rw [if_neg hTS, mul_zero]
    obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.1 hTS
    exact (Finset.prod_eq_zero (i := i) (by simp [hiS]) (by simp [hiT])).symm

theorem ryser {n : ℕ} (a : Fin n → Fin n → ℝ) :
    ∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) * ∏ j, ∑ i ∈ S, a i j =
      ∑ σ : Equiv.Perm (Fin n), ∏ j, a (σ j) j := by
  classical
  have h1 : ∀ S : Finset (Fin n), ∏ j, ∑ i ∈ S, a i j =
      ∑ f : Fin n → Fin n, (if Finset.univ.image f ⊆ S then 1 else 0) * ∏ j, a (f j) j := by
    intro S
    rw [Finset.prod_univ_sum]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f
    simp [Fintype.mem_piFinset, Finset.image_subset_iff]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm, ← sum_bij_perm (fun f => ∏ j, a (f j) j)]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, sign_sum]
  have hiff : Finset.univ.image f = Finset.univ ↔ Function.Bijective f := by
    rw [← Finite.surjective_iff_bijective, Finset.eq_univ_iff_forall]
    simp [Function.Surjective]
  by_cases hf : Function.Bijective f
  · rw [if_pos (hiff.2 hf), if_pos hf, one_mul]
  · rw [if_neg (fun h => hf (hiff.1 h)), if_neg hf, zero_mul]

end NOB

theorem OMA.solution : type_of% @OMA.S_mo_408179.main := by
  classical
  intro n
  refine ⟨NOB.body_eq, ?_, ?_⟩
  · intro a
    rw [NOB.body_eq, NOB.vol_box _ (fun i => by positivity), NOB.inter_eq_perm]
    push_cast
    have : ∀ σ : Equiv.Perm (Fin n), ∏ i, (a (σ i) : ℝ) = ∏ i, (a i : ℝ) := fun σ =>
      Equiv.prod_comp σ (fun i => (a i : ℝ))
    rw [Finset.sum_congr rfl fun σ _ => this σ]
    simp [Fintype.card_perm]
  · intro A
    have hv : ∀ S : Finset (Fin n), MeasureTheory.volume.real (∑ i ∈ S, okounkovBody (A i)) =
        ∏ j, ∑ i ∈ S, (A i j : ℝ) := by
      intro S
      rw [Finset.sum_congr rfl fun i _ => NOB.body_eq (A i),
        NOB.box_sum (fun i j => (A i j : ℝ)) (fun i j => by simp) S,
        NOB.vol_box _ (Finset.sum_nonneg fun i _ j => by simp)]
      simp
    simp_rw [hv]
    rw [NOB.ryser (fun i j => (A i j : ℝ)), NOB.inter_eq_perm]
    push_cast
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Equiv.prod_comp σ]
    simp
