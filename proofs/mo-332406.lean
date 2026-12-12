import OMAStatements.S_mo_332406

open Set OMA.S_mo_332406

namespace CrossPolytope

variable {n : ℕ}

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def v (p : Fin n × Bool) : Space n :=
  fun i => if i = p.1 then sign p.2 else 0

private def form (s : Fin n → Bool) : Space n →ₗ[ℝ] ℝ :=
  ∑ i, sign (s i) • (LinearMap.proj i : Space n →ₗ[ℝ] ℝ)

private lemma eval_v (s : Fin n → Bool) (i : Fin n) (b : Bool) :
    form s (v (i, b)) = sign (s i) * sign b := by
  simp [form, LinearMap.sum_apply, v, mul_ite]

private lemma bound (s : Fin n → Bool) :
    convexHull ℝ (range (v (n := n))) ⊆ {x | form s x ≤ 1} := by
  refine convexHull_min ?_ (convex_halfSpace_le (form s).isLinear 1)
  rintro _ ⟨⟨i, b⟩, rfl⟩
  change form s (v (i, b)) ≤ 1
  rw [eval_v]
  cases s i <;> cases b <;> norm_num [sign]

private lemma recover (S : Set (Space n)) (h : S.Finite) :
    convexHull ℝ ((convexHull ℝ S).extremePoints ℝ) = convexHull ℝ S := by
  have hf := h.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  have he := closure_convexHull_extremePoints (h.isCompact_convexHull ℝ)
    (convex_convexHull ℝ S)
  rwa [(hf.isClosed_convexHull ℝ).closure_eq] at he

private lemma positive (hn : 2 ≤ n) (f : Fin n → ℝ) (c : ℝ)
    (hf : ∀ i, f i ≤ c) (hs : ((n : ℝ) - 1) * c < ∑ i, f i) (i : Fin n) :
    0 < f i := by
  have h : (∑ j ∈ Finset.univ.erase i, f j) ≤ ((n : ℝ) - 1) * c := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, c := Finset.sum_le_sum fun j _ => hf j
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)] at hs
  linarith

private lemma lower (hn : 2 ≤ n) (k : ℕ) (a : Fin k → Space n →ₗ[ℝ] ℝ)
    (b : Fin k → ℝ)
    (he : convexHull ℝ (range (v (n := n))) = {x | ∀ j, a j x ≤ b j}) :
    2 ^ n ≤ k := by
  have hd : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hv (i : Fin n) (t : Bool) (j : Fin k) : a j (v (i, t)) ≤ b j := by
    have h := subset_convexHull ℝ (range (v (n := n))) (mem_range_self (i, t))
    rw [he] at h
    exact h j
  have witness (s : Fin n → Bool) : ∃ j, ∀ i, 0 < a j (v (i, s i)) := by
    let x := ((n : ℝ) - 1)⁻¹ • ∑ i, v (i, s i)
    have hout : x ∉ convexHull ℝ (range (v (n := n))) := by
      intro hx
      have h : form s x ≤ 1 := bound s hx
      have hm (i : Fin n) : form s (v (i, s i)) = 1 := by
        rw [eval_v]
        cases s i <;> norm_num [sign]
      simp only [x, map_smul, map_sum, hm, smul_eq_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      rw [inv_mul_le_iff₀ hd] at h
      linarith
    rw [he, mem_setOf_eq] at hout
    push Not at hout
    obtain ⟨j, hj⟩ := hout
    refine ⟨j, positive hn (fun i => a j (v (i, s i))) (b j) (fun i => hv i (s i) j) ?_⟩
    rw [show x = _ from rfl, map_smul, smul_eq_mul, map_sum, lt_inv_mul_iff₀ hd] at hj
    exact hj
  choose J hJ using witness
  have hi : Function.Injective J := by
    intro s t hst
    funext i
    by_contra hne
    have hneg : v (i, s i) = -v (i, t i) := by
      funext l
      by_cases hl : l = i
      · cases hs : s i <;> cases ht : t i <;> simp_all [v, sign]
      · simp [v, hl]
    have hp := hJ s i
    rw [hst, hneg, map_neg] at hp
    linarith [hJ t i]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective J hi

end CrossPolytope

open CrossPolytope

theorem OMA.solution : type_of% @OMA.S_mo_332406.main := by
  intro n hn
  refine ⟨v, v, ?_⟩
  dsimp only
  rw [inter_self]
  have hr := recover _ (finite_range (v (n := n)))
  refine ⟨Subset.rfl, ?_, ?_⟩
  · apply IsCompact.extremePoints_nonempty ((finite_range v).isCompact_convexHull ℝ)
    exact ⟨_, subset_convexHull ℝ _ (mem_range_self (⟨0, by omega⟩, true))⟩
  · rw [hr]
    exact lower hn
