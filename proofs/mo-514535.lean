import OMAStatements.S_mo_514535
import Mathlib

open scoped BoundedContinuousFunction BigOperators Classical
open Filter

namespace PhillipsProof

private def initialBits (x : ℕ → Bool) (k : ℕ) : List Bool :=
  List.ofFn fun i : Fin k => x i

private def code (x : ℕ → Bool) (k : ℕ) : ℕ :=
  Encodable.encode (initialBits x k)

private lemma code_length {x y : ℕ → Bool} {k l : ℕ}
    (h : code x k = code y l) : k = l := by
  have he : initialBits x k = initialBits y l := Encodable.encode_injective h
  simpa [initialBits] using congrArg List.length he

private lemma almostDisjoint {x y : ℕ → Bool} (h : x ≠ y) :
    ∀ᶠ n in atTop, ¬ (n ∈ Set.range (code x) ∧ n ∈ Set.range (code y)) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! h'
    exact h (funext h')
  obtain ⟨N, hN⟩ := (Set.finite_le_nat j |>.image (code x)).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  rintro ⟨⟨k, rfl⟩, ⟨l, hl⟩⟩
  have hk : j < k := by
    by_contra! hle
    exact (not_le_of_gt hn) (hN ⟨k, hle, rfl⟩)
  have heq := code_length hl
  subst l
  have he : initialBits y k = initialBits x k := Encodable.encode_injective hl
  exact hj (Option.some.inj (by
    simpa [initialBits, List.getElem?_eq_getElem, hk] using
      (congrArg (fun l : List Bool => l[j]?) he).symm))

private noncomputable def indicator (s : Set ℕ) : (ℕ →ᵇ ℝ) := by
  classical
  exact BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => if n ∈ s then 1 else 0) 1 (by intro n; split <;> simp)

@[simp] private lemma indicator_apply (s : Set ℕ) (n : ℕ) :
    indicator s n = (if n ∈ s then 1 else 0 : ℝ) := by
  classical
  rfl

private lemma truncate_eq (Q : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ))
    (hQ : ∀ f : (ℕ →ᵇ ℝ), Tendsto f atTop (nhds 0) → Q f = 0)
    (s : Set ℕ) (N : ℕ) :
    Q (indicator {n | n ∈ s ∧ N ≤ n}) = Q (indicator s) := by
  classical
  have ht : Tendsto (⇑(indicator {n | n ∈ s ∧ N ≤ n} - indicator s)) atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [BoundedContinuousFunction.coe_sub, hn]
  exact sub_eq_zero.mp (by simpa only [map_sub] using hQ _ ht)

private lemma sum_apply {α : Type*} (s : Finset α) (f : α → (ℕ →ᵇ ℝ)) (n : ℕ) :
    (∑ x ∈ s, f x) n = ∑ x ∈ s, f x n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert, hx, ih, BoundedContinuousFunction.coe_add]

private lemma finiteLarge (Q : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ))
    (hQ : ∀ f : (ℕ →ᵇ ℝ), Tendsto f atTop (nhds 0) → Q f = 0)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    {x : ℕ → Bool | ε ≤ |Q (indicator (Set.range (code x))) n|}.Finite := by
  classical
  by_contra! hinf
  obtain ⟨m, hm⟩ := exists_nat_gt (‖Q‖ / ε)
  obtain ⟨s, hs, hcard⟩ := (show Set.Infinite _ from hinf).exists_subset_card_eq m
  have he : ∀ᶠ k in atTop, ∀ x ∈ s, ∀ y ∈ s,
      x ≠ y → ¬ (k ∈ Set.range (code x) ∧ k ∈ Set.range (code y)) := by
    apply (eventually_all_finset s).2
    intro x _
    apply (eventually_all_finset s).2
    intro y _
    by_cases h : x = y
    · simp [h]
    · simpa [h] using almostDisjoint h
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let a (x : ℕ → Bool) : ℝ := if 0 ≤ Q (indicator (Set.range (code x))) n then 1 else -1
  let g (x : ℕ → Bool) : (ℕ →ᵇ ℝ) :=
    a x • indicator {k | k ∈ Set.range (code x) ∧ N ≤ k}
  let f : (ℕ →ᵇ ℝ) := ∑ x ∈ s, g x
  have hg (x : ℕ → Bool) (k : ℕ) :
      g x k = if k ∈ Set.range (code x) ∧ N ≤ k then a x else 0 := by
    simp only [g, BoundedContinuousFunction.coe_smul, indicator_apply, Set.mem_ofPred_eq, smul_eq_mul]
    split <;> simp
  have hf : ‖f‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 fun k => by
    change ‖(∑ x ∈ s, g x) k‖ ≤ 1
    rw [sum_apply]
    by_cases h : ∃ x ∈ s, k ∈ Set.range (code x) ∧ N ≤ k
    · obtain ⟨x, hx, hxk⟩ := h
      rw [Finset.sum_eq_single_of_mem x hx]
      · rw [hg, if_pos hxk]
        unfold a
        split <;> norm_num
      · intro y hy hyx
        rw [hg, if_neg]
        intro hyk
        exact hN k hxk.2 y hy x hx hyx ⟨hyk.1, hxk.1⟩
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro x hx
        rw [hg, if_neg (fun hxk => h ⟨x, hx, hxk⟩)]
  have heval (x : ℕ → Bool) : Q (g x) n = |Q (indicator (Set.range (code x))) n| := by
    simp only [g, map_smul, truncate_eq Q hQ, BoundedContinuousFunction.coe_smul, smul_eq_mul]
    unfold a
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hlower : (m : ℝ) * ε ≤ Q f n := by
    change (m : ℝ) * ε ≤ Q (∑ x ∈ s, g x) n
    rw [map_sum, sum_apply]
    simp_rw [heval]
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => hs hx
  have hupper : Q f n ≤ ‖Q‖ := by
    calc
      Q f n ≤ ‖Q f‖ := (le_abs_self _).trans ((Q f).norm_coe_le_norm n)
      _ ≤ ‖Q‖ * ‖f‖ := Q.le_opNorm f
      _ ≤ ‖Q‖ := by simpa using mul_le_mul_of_nonneg_left hf (norm_nonneg Q)
  exact (not_lt_of_ge (hlower.trans hupper)) ((div_lt_iff₀ hε).1 hm)

private lemma existsFixed (Q : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ))
    (hQ : ∀ f : (ℕ →ᵇ ℝ), Tendsto f atTop (nhds 0) → Q f = 0) :
    ∃ x : ℕ → Bool, Q (indicator (Set.range (code x))) = 0 := by
  classical
  let bad (n m : ℕ) : Set (ℕ → Bool) :=
    {x | 1 / ((m : ℝ) + 1) ≤ |Q (indicator (Set.range (code x))) n|}
  have hc : (⋃ n, ⋃ m, bad n m).Countable := by
    apply Set.countable_iUnion
    intro n
    apply Set.countable_iUnion
    intro m
    exact (finiteLarge Q hQ n (by positivity)).countable
  have he : ∃ x, x ∉ ⋃ n, ⋃ m, bad n m := by
    by_contra! h
    haveI : Countable (ℕ → Bool) := Set.countable_univ_iff.1 (hc.mono fun x _ => h x)
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨k, hk⟩ := hf (fun i => !(f i i))
    have hd := congrFun hk k
    cases hb : f k k <;> simp [hb] at hd
  obtain ⟨x, hx⟩ := he
  refine ⟨x, ?_⟩
  ext n
  by_contra! hn
  have hn' : 0 < |Q (indicator (Set.range (code x))) n| := abs_pos.mpr (by simpa using hn)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hn'
  exact hx (Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨m, le_of_lt hm⟩⟩)

private lemma indicator_not_null (x : ℕ → Bool) :
    ¬ Tendsto (⇑(indicator (Set.range (code x)))) atTop (nhds 0) := by
  classical
  intro ht
  have he := (Metric.tendsto_atTop.1 ht) 1 zero_lt_one
  obtain ⟨N, hN⟩ := he
  have hfin : (Set.range (code x)).Finite := by
    refine (Set.finite_le_nat N).subset ?_
    intro n hn
    change n ≤ N
    by_contra! h
    have hh := hN n h.le
    rw [indicator_apply, if_pos hn, Real.dist_eq, sub_zero, abs_one] at hh
    exact (lt_irrefl _ hh)
  exact (Set.infinite_range_of_injective (fun _ _ h => code_length h)) hfin

end PhillipsProof

theorem OMA.solution : type_of% @OMA.S_mo_514535.main := by
  intro ⟨P, hP, hfix⟩
  let Q : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) := P - ContinuousLinearMap.id ℝ _
  have hQ (f : ℕ →ᵇ ℝ) (hf : Tendsto f atTop (nhds 0)) : Q f = 0 := by
    change P f - f = 0
    rw [hfix f hf, sub_self]
  obtain ⟨x, hx⟩ := PhillipsProof.existsFixed Q hQ
  let f := PhillipsProof.indicator (Set.range (PhillipsProof.code x))
  have h : P f = f := sub_eq_zero.mp (show P f - f = 0 from hx)
  apply PhillipsProof.indicator_not_null x
  change Tendsto (⇑f) atTop (nhds 0)
  rw [← h]
  exact hP f
