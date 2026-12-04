import OMAStatements.S_mo_381235
open OMA.S_mo_381235
open Cardinal
open scoped ENNReal

namespace MO381235

abbrev I := Set.Ioo (0 : ℝ) 1
abbrev J := Set.Ioo (0 : ℝ) (1 / 2)

noncomputable def axis (n : ℕ) : H := lp.single 2 n 1

noncomputable def seq (r : I) : H := by
  refine ⟨fun n => (r : ℝ) ^ n, memℓp_gen ?_⟩
  have hpow (x : ℝ) : x ^ (ENNReal.toReal (2 : ENNReal)) = x ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  simp_rw [hpow]
  have hr : 0 ≤ (r : ℝ) := r.2.1.le
  have hh : (r : ℝ) ^ 2 < 1 := by
    nlinarith [r.2.2, mul_pos r.2.1 (sub_pos.mpr r.2.2)]
  convert summable_geometric_of_lt_one (sq_nonneg (r : ℝ)) hh using 1
  funext n
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr _), ← pow_mul, ← pow_mul, Nat.mul_comm]

noncomputable def vectors : ℕ ⊕ I → H := Sum.elim axis seq

def radius : ℕ ⊕ I → ℝ := Sum.elim (fun _ => 0) Subtype.val

def axisIndex : ℕ ⊕ I → ℕ := Sum.elim id (fun _ => 0)

lemma coord_sum {ι : Type} (s : Finset ι) (f : ι → H) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  rw [lp.coeFn_sum, Finset.sum_apply]

lemma independent : LinearIndependent ℝ vectors := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  have eqcoord (n : ℕ) : (∑ j ∈ s, g j * vectors j n) = 0 := by
    have hh := congrArg (fun x : H => x n) hg
    change (∑ j ∈ s, g j • vectors j) n = (0 : H) n at hh
    rw [coord_sum] at hh
    exact hh
  let N := s.sup axisIndex + 1
  have eval_zero (p : Polynomial ℝ) :
      ∑ j ∈ s, (g j * radius j ^ N) * p.eval (radius j) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
    | monomial k a =>
      have he := eqcoord (N + k)
      have ht (j : ℕ ⊕ I) (hj : j ∈ s) :
          g j * vectors j (N + k) = (g j * radius j ^ N) * radius j ^ k := by
        cases j with
        | inl n =>
          have hn : n ≤ s.sup axisIndex := Finset.le_sup (f := axisIndex) hj
          have hne : N + k ≠ n := by dsimp [N]; omega
          simp [vectors, axis, lp.single_apply, Pi.single_eq_of_ne hne, radius, N]
        | inr r =>
          change g (Sum.inr r) * (r : ℝ) ^ (N+k) =
            (g (Sum.inr r) * (r : ℝ) ^ N) * (r : ℝ) ^ k
          rw [pow_add, mul_assoc]
      rw [Finset.sum_congr rfl ht] at he
      simp only [Polynomial.eval_monomial]
      simp_rw [show ∀ x y : ℝ, x * (a * y) = a * (x * y) by intros; ring,
        ← Finset.mul_sum, he, mul_zero]
  have hright (r : I) (hr : Sum.inr r ∈ s) : g (Sum.inr r) = 0 := by
    let i : ℕ ⊕ I := Sum.inr r
    have hn (j : ℕ ⊕ I) (hj : j ≠ i) : radius i - radius j ≠ 0 := by
      cases j with
      | inl n => simpa [i, radius] using r.2.1.ne'
      | inr t =>
        apply sub_ne_zero.mpr
        intro e
        exact hj (congrArg Sum.inr (Subtype.ext e.symm))
    let p : Polynomial ℝ := ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (radius j))
    have ev (j : ℕ ⊕ I) : p.eval (radius j) =
        ∏ l ∈ s.erase i, (radius j - radius l) := by
      simp [p, Polynomial.eval_prod]
    have hz := eval_zero p
    have hs (j : ℕ ⊕ I) (hj : j ∈ s) (hji : j ≠ i) :
        (g j * radius j ^ N) * p.eval (radius j) = 0 := by
      rw [ev, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, hj⟩) (sub_self _), mul_zero]
    have hi : p.eval (radius i) ≠ 0 := by
      rw [ev]
      exact Finset.prod_ne_zero_iff.mpr fun j hj => hn j (Finset.mem_erase.mp hj).1
    rw [Finset.sum_eq_single i (fun j hj hji => hs j hj hji)
      (fun h => False.elim (h hr))] at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hi)).resolve_right
      (pow_ne_zero _ r.2.1.ne')
  intro i hi
  cases i with
  | inr r => exact hright r hi
  | inl n =>
    have hh := eqcoord n
    rw [Finset.sum_eq_single (Sum.inl n) (fun j hj hji => by
      cases j with
      | inl m =>
        have hnm : n ≠ m := fun e => hji (congrArg Sum.inl e.symm)
        simp [vectors, axis, lp.single_apply, Pi.single_eq_of_ne hnm]
      | inr r => simp [hright r hj]) (fun h => False.elim (h hi))] at hh
    simpa [vectors, axis, lp.single_apply] using hh

lemma axis_dense : Dense (Submodule.span ℝ (Set.range axis) : Set H) := by
  intro x
  have hx := lp.hasSum_single (p := (2 : ENNReal)) (by norm_num) x
  apply mem_closure_of_tendsto hx
  apply Filter.Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro n hn
  have he : lp.single 2 n (x n) = x n • axis n := by
    ext k
    by_cases hk : k = n
    · subst k
      simp [axis, lp.single_apply, lp.coeFn_smul, smul_eq_mul]
    · simp [axis, lp.single_apply, lp.coeFn_smul, smul_eq_mul, Pi.single_eq_of_ne hk]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))

lemma extend_values (a : ℕ ⊕ I → ℝ) :
    ∃ f : H →ₗ[ℝ] ℝ, ∀ i, f (vectors i) = a i := by
  let b := Module.Basis.span independent
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (b.constr ℝ a)
  refine ⟨f, fun i => ?_⟩
  have he := LinearMap.congr_fun hf (b i)
  change f (b i : H) = (b.constr ℝ a) (b i) at he
  rw [Module.Basis.constr_basis] at he
  simpa only [b, Module.Basis.span_apply] using he

noncomputable def anchor : I := ⟨1 / 2, by constructor <;> norm_num⟩

def embedJ (r : J) : I :=
  ⟨r, r.2.1, r.2.2.trans (by norm_num)⟩

noncomputable def values (S : Set J) (i : ℕ ⊕ I) : ℝ := by
  classical
  exact match i with
  | .inl _ => 0
  | .inr r => if r = anchor ∨ ∃ t ∈ S, embedJ t = r then 1 else 0

noncomputable def functional (S : Set J) : H →ₗ[ℝ] ℝ :=
  (extend_values (values S)).choose

lemma functional_values (S : Set J) (i : ℕ ⊕ I) :
    functional S (vectors i) = values S i :=
  (extend_values (values S)).choose_spec i

lemma functional_axis (S : Set J) (n : ℕ) : functional S (axis n) = 0 :=
  (extend_values (values S)).choose_spec (Sum.inl n)

lemma functional_anchor (S : Set J) : functional S (seq anchor) = 1 := by
  rw [show seq anchor = vectors (.inr anchor) from rfl,
    functional_values]
  simp [values]

lemma functional_seq (S : Set J) (r : J) :
    functional S (seq (embedJ r)) = 1 ↔ r ∈ S := by
  classical
  rw [show seq (embedJ r) = vectors (.inr (embedJ r)) from rfl,
    functional_values]
  have hn : embedJ r ≠ anchor := by
    intro he
    exact r.2.2.ne (congrArg Subtype.val he)
  have he (t : J) : embedJ t = embedJ r ↔ t = r :=
    ⟨fun h => Subtype.ext (congrArg (fun z : I => (z : ℝ)) h), congrArg embedJ⟩
  simp [values, hn, he]

lemma kernels_injective : Function.Injective (fun S : Set J => LinearMap.ker (functional S)) := by
  intro S T h
  change LinearMap.ker (functional S) = LinearMap.ker (functional T) at h
  have he (x : H) : functional S x = functional T x := by
    have hh : x - functional S x • seq anchor ∈ LinearMap.ker (functional S) := by
      simp [functional_anchor]
    rw [h] at hh
    have hz : functional T x - functional S x = 0 := by
      simpa only [map_sub, map_smul, functional_anchor, smul_eq_mul, mul_one] using
        LinearMap.mem_ker.mp hh
    exact (sub_eq_zero.mp hz).symm
  ext r
  rw [← functional_seq S r, ← functional_seq T r, he]

lemma functional_dense (hd : Dense (Submodule.span ℝ (Set.range axis) : Set H))
    (S : Set J) : IsDenseHyperplane (LinearMap.ker (functional S)) := by
  refine ⟨hd.mono ?_, functional S, ?_, rfl⟩
  · exact Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact functional_axis S n)
  · intro hn
    have hf := functional_anchor S
    rw [hn] at hf
    exact zero_ne_one hf

lemma isometry_cardinal (hd : Dense (Submodule.span ℝ (Set.range axis) : Set H)) :
    #(H ≃ₗᵢ[ℝ] H) ≤ 𝔠 := by
  let code (U : H ≃ₗᵢ[ℝ] H) (n k : ℕ) : ℝ := U (axis n) k
  have hcode : Function.Injective code := by
    intro U V he
    have haxis : Set.EqOn U.toLinearMap V.toLinearMap (Set.range axis) := by
      rintro _ ⟨n, rfl⟩
      ext k
      exact congrFun (congrFun he n) k
    have hclosed : IsClosed {x : H | U x = V x} := isClosed_eq U.continuous V.continuous
    have hh := closure_minimal (LinearMap.eqOn_span' haxis) hclosed
    ext x k
    exact congrArg (fun z : H => z k) (hh (hd x))
  refine (Cardinal.mk_le_of_injective hcode).trans_eq ?_
  simp only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat, Cardinal.mk_real]
  rw [← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0, ← Cardinal.two_power_aleph0,
    ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0, Cardinal.two_power_aleph0]

end MO381235

theorem OMA.solution : type_of% @OMA.S_mo_381235.main := by
  classical
  by_contra hn
  push Not at hn
  have hall (S : Set MO381235.J) :
      ∃ U : H ≃ₗᵢ[ℝ] H, (LinearMap.ker (MO381235.functional ∅)).map U.toLinearMap =
        LinearMap.ker (MO381235.functional S) :=
    hn _ _ (MO381235.functional_dense MO381235.axis_dense ∅)
      (MO381235.functional_dense MO381235.axis_dense S)
  choose U hU using hall
  have hinj : Function.Injective U := by
    intro S T h
    apply MO381235.kernels_injective
    change LinearMap.ker (MO381235.functional S) = LinearMap.ker (MO381235.functional T)
    rw [← hU S, ← hU T, h]
  have hc : #(Set MO381235.J) ≤ 𝔠 :=
    (Cardinal.mk_le_of_injective hinj).trans (MO381235.isometry_cardinal MO381235.axis_dense)
  have hj : #MO381235.J = 𝔠 := Cardinal.mk_Ioo_real (by norm_num)
  rw [Cardinal.mk_set, hj] at hc
  exact (not_le_of_gt (Cardinal.cantor 𝔠)) hc
