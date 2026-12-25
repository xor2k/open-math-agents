import OMAStatements.S_mo_371075
import Mathlib

theorem OMA_Helpers.nn {N ι : Type} [AddCommGroup N] (B : N →ₗ[ℤ] N →ₗ[ℤ] ℤ) (C : ι → N)
    (meet : ∀ i j, i ≠ j → 0 ≤ B (C i) (C j)) (s : Finset ι) (g : ι → ℤ) :
    0 ≤ B (∑ i ∈ s, (max (g i) 0) • C i) (∑ i ∈ s, (max (-g i) 0) • C i) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun i _ => ?_
  try rw [Finset.mul_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rcases le_total (g i) 0 with h | h
    · simp [max_eq_right h]
    · simp [h]
  · have := meet _ _ hij
    have := meet _ _ (Ne.symm hij)
    positivity

theorem OMA.solution : type_of% @OMA.S_mo_371075.main := by
  intro N _ _ _ B hsymm H K hH hodge hK ι C meet ample hKC p adj
  have neg : ∀ D, B K D = 0 → D ≠ 0 → B D D < 0 := by
    intro D hD hD0
    by_cases hd : B H D = 0
    · exact hodge D hd hD0
    have hm : B H K ≠ 0 := by
      intro h
      have hK0 : K ≠ 0 := by
        rintro rfl
        simp at hK
      have := hodge K h hK0
      omega
    have e1 : B H (B H K • D - B H D • K) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul]; ring
    have e2 : B (B H K • D - B H D • K) (B H K • D - B H D • K)
        = (B H K)^2 * B D D + (B H D)^2 * B K K := by
      have hD' : B D K = 0 := by rw [hsymm, hD]
      simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply, hD, hD']
      ring
    have e3 : B (B H K • D - B H D • K) (B H K • D - B H D • K) ≤ 0 := by
      by_cases h : B H K • D - B H D • K = 0
      · rw [h]; simp
      · exact (hodge _ e1 h).le
    have h1 : 0 < (B H D)^2 * B K K := by positivity
    have h2 : 0 < (B H K)^2 := by positivity
    by_contra h
    push Not at h
    have := mul_nonneg h2.le h
    linarith
  have ne : ∀ i, C i ≠ 0 := by
    intro i h
    have := ample i
    rw [h] at this
    simp at this
  have self : ∀ i, B (C i) (C i) = -2 ∧ p i = 0 := by
    intro i
    have h1 := neg (C i) (hKC i) (ne i)
    have h2 := adj i
    rw [hKC i] at h2
    constructor <;> omega
  have li : LinearIndependent ℤ C := by
    rw [linearIndependent_iff']
    intro s g hg
    have hPM : ∑ i ∈ s, (max (g i) 0) • C i = ∑ i ∈ s, (max (-g i) 0) • C i := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul]
      congr 1
      omega
    have hnn := OMA_Helpers.nn B C meet s g
    have hP : ∑ i ∈ s, (max (g i) 0) • C i = 0 := by
      by_contra h
      have h1 := neg _ (by simp [map_sum, hKC]) h
      rw [← hPM] at hnn
      omega
    have key : ∀ a : ι → ℤ, (∀ i, 0 ≤ a i) → ∑ i ∈ s, a i • C i = 0 → ∀ i ∈ s, a i = 0 := by
      intro a ha h i hi
      have h1 := congrArg (B H) h
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (ha j) (ample j).le)).1 h1 i hi
      exact (mul_eq_zero.1 h2).resolve_right (ample i).ne'
    intro i hi
    have h1 : max (g i) 0 = 0 :=
      key (fun i => max (g i) 0) (fun i => le_max_right _ _) hP i hi
    have h2 : max (-g i) 0 = 0 :=
      key (fun i => max (-g i) 0) (fun i => le_max_right _ _) (hPM.symm.trans hP) i hi
    omega
  have spanK : ∀ D ∈ Submodule.span ℤ (Set.range C), B K D = 0 := by
    intro D hD
    have : Submodule.span ℤ (Set.range C) ≤ LinearMap.ker (B K) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hKC i
    exact this hD
  refine ⟨self, ?_, li, ?_, fun D hD h0 => neg D (spanK D hD) h0⟩
  · intro i j hij
    have h1 := meet i j hij
    have hne : C i + C j ≠ 0 := by
      intro h
      have h3 := congrArg (B H) h
      simp only [map_add, map_zero] at h3
      have := ample i
      have := ample j
      omega
    have h2 := neg (C i + C j) (by simp [hKC]) hne
    simp only [map_add, LinearMap.add_apply, (self i).1, (self j).1, hsymm (C j) (C i)] at h2
    omega
  · have hfin : Finite ι := li.finite
    refine ⟨hfin, ?_⟩
    have := Fintype.ofFinite ι
    have li2 : LinearIndependent ℤ (Sum.elim C (fun _ : Unit => K)) := by
      refine li.sum_type ?_ ?_
      · rw [linearIndependent_iff']
        intro s g hg i hi
        have h1 := congrArg (B K) hg
        simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h1
        have hs : s = {i} := by ext x; simp [hi]
        rw [hs, Finset.sum_singleton] at h1
        exact (mul_eq_zero.1 h1).resolve_right hK.ne'
      · rw [Submodule.disjoint_def]
        intro x hx hx'
        have h1 := spanK x hx
        rw [Set.range_const, Submodule.mem_span_singleton] at hx'
        obtain ⟨a, rfl⟩ := hx'
        rw [map_smul, smul_eq_mul] at h1
        rw [(mul_eq_zero.1 h1).resolve_right hK.ne', zero_smul]
    have h := li2.fintype_card_le_finrank
    simpa [Nat.card_eq_fintype_card] using h
