import OMAStatements.S_mo_356850
import Mathlib

open OMA.S_mo_356850 MvPolynomial

namespace OMA.A356850

variable {n b : ℕ}

/-- Every point of affine space lifts to the cone. -/
theorem lift (F : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin (n + 1) → ℂ) (hx : x ≠ 0) :
    ∃ w : ℂ, (x, w) ∈ cover F := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (eval x F) (n := 2) two_pos
  exact ⟨w, fun h => hx (congrArg Prod.fst h), hw⟩

/-- Sections of negative degree vanish. -/
theorem neg_section {Z : Set (Pt n)} {m : ℤ} (hm : m < 0) {s : Pt n → ℂ} (h : IsSection b Z m s) :
    ∀ p ∈ Z, s p = 0 := by
  obtain ⟨G, hG, hs⟩ := h
  have : G = 0 := by
    rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro d hd
    have h1 := hG d hd
    have h2 : 0 ≤ (b : ℤ) * d none + ∑ i, (d (some i) : ℤ) :=
      add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
    omega
  intro p hp
  rw [hs p hp, this, map_zero]

/-- Sections of degree zero are constant. -/
theorem zero_section {Z : Set (Pt n)} (hb : 1 ≤ b) {s : Pt n → ℂ} (h : IsSection b Z 0 s) :
    ∃ c : ℂ, ∀ p ∈ Z, s p = c := by
  obtain ⟨G, hG, hs⟩ := h
  refine ⟨coeff 0 G, fun p hp => ?_⟩
  have : G = C (coeff 0 G) := by
    ext d
    rw [coeff_C]
    split_ifs with h
    · rw [h]
    · by_contra hd
      have h1 := hG d (mem_support_iff.2 hd)
      have h2 : 0 ≤ (b : ℤ) * d none := by positivity
      have h3 : ∀ i ∈ Finset.univ, 0 ≤ (d (some i) : ℤ) := fun i _ => by positivity
      have h4 := Finset.sum_nonneg h3
      have h5 : ∑ i, (d (some i) : ℤ) = 0 := by omega
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg h3).1 h5
      have h7 : (b : ℤ) * d none = 0 := by omega
      apply h
      ext o
      rcases o with _ | i
      · have hb' : (b : ℤ) ≠ 0 := by omega
        have := (mul_eq_zero.1 h7).resolve_left hb'
        rw [Finsupp.zero_apply]
        exact_mod_cast this.symm
      · have := h6 i (Finset.mem_univ i)
        rw [Finsupp.zero_apply]
        exact_mod_cast this.symm
  rw [hs p hp]
  conv_lhs => rw [this]
  rw [eval_C]

theorem stable (hb : 1 ≤ b) (F : MvPolynomial (Fin (n + 1)) ℂ) : KStable n b (cover F) := by
  intro r m c hr hc hne
  have hm : 1 ≤ m := by
    by_contra hm
    obtain ⟨I, p, hp, hI⟩ := hne
    rcases lt_or_eq_of_le (show m ≤ 0 by omega) with h | h
    · exact hI (neg_section h (hc.isSection I) p hp)
    · subst h
      choose k hk using fun I => zero_section hb (hc.isSection I)
      have h1 : k I = 0 := by
        obtain ⟨w, hw⟩ := lift F (Pi.single (I 0) 1) (by
          intro h
          have := congrFun h (I 0)
          simp at this)
        have h2 := hc.contraction (Fin.tail I) _ hw
        have h3 : ∀ j, c (Fin.cons j (Fin.tail I)) (Pi.single (I 0) 1, w) =
            k (Fin.cons j (Fin.tail I)) := fun j => hk _ _ hw
        simp_rw [h3] at h2
        rw [Finset.sum_eq_single (I 0)] at h2
        · rw [Fin.cons_self_tail] at h2
          simpa using h2
        · intro j _ hj
          simp [Pi.single_apply, hj]
        · simp
      exact hI (by rw [hk I p hp, h1])
  have h1 : (0 : ℚ) < r + 1 := by positivity
  have h2 : ((r : ℚ) + 1) < n := by exact_mod_cast hr
  have h3 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have h4 : (0 : ℚ) < n := h1.trans h2
  rw [div_lt_div_iff₀ h1 h4]
  nlinarith

theorem unstable (hn : 2 ≤ n) (F : MvPolynomial (Fin (n + 1)) ℂ) (a : Fin (n + 1) → ℂ) (ha : a ≠ 0) :
    (hyperplane F a).Nonempty ∧ ¬ KSemistable n b (hyperplane F a) := by
  have hne : (hyperplane F a).Nonempty := by
    obtain ⟨x, hx, hax⟩ : ∃ x : Fin (n + 1) → ℂ, x ≠ 0 ∧ ∑ i, a i * x i = 0 := by
      let i0 : Fin (n + 1) := ⟨0, by omega⟩
      let i1 : Fin (n + 1) := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1]
      by_cases h : a i0 = 0
      · refine ⟨Pi.single i0 1, fun h' => ?_, ?_⟩
        · have := congrFun h' i0
          simp at this
        · rw [Finset.sum_eq_single i0]
          · rw [h, zero_mul]
          · intro j _ hj
            simp [Pi.single_apply, hj]
          · simp
      · refine ⟨Pi.single i0 (a i1) - Pi.single i1 (a i0), fun h' => ?_, ?_⟩
        · have := congrFun h' i1
          simp [Pi.single_apply, h01.symm] at this
          exact h this
        · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
          ring
    obtain ⟨w, hw⟩ := lift F x hx
    exact ⟨(x, w), hw, hax⟩
  refine ⟨hne, fun h => ?_⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have h1 := h 0 0 (fun I _ => a (I 0)) (by omega) ⟨?_, ?_, ?_⟩ ⟨fun _ => i, p, hp, hi⟩
  · have h4 : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    have h5 : (-2 : ℚ) / n < 0 := div_neg_of_neg_of_pos (by norm_num) h4
    norm_num at h1
    linarith
  · intro I
    refine ⟨C (a (I 0)), fun d hd => ?_, fun p _ => (eval_C _).symm⟩
    have : d = 0 := by
      by_contra hd0
      rw [mem_support_iff, coeff_C, if_neg (Ne.symm hd0)] at hd
      exact hd rfl
    subst this
    simp
  · intro I e p _
    have : e = 1 := Equiv.ext fun x => Subsingleton.elim (α := Fin 1) _ _
    subst this
    simp
  · intro J p hp
    have := hp.2
    simp only [Fin.cons_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end OMA.A356850

theorem OMA.solution : type_of% @OMA.S_mo_356850.main := fun _ _ hn hb F _ =>
  ⟨OMA.A356850.stable hb F, fun a ha => OMA.A356850.unstable hn F a ha⟩
