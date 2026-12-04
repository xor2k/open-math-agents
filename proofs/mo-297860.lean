import OMAStatements.S_mo_297860

open OMA.S_mo_297860
open Filter
open scoped Topology

namespace OMA.Mo297860Proof

abbrev BoundedSequences := BoundedContinuousFunction ℕ ℝ

abbrev PairEnd (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E × E) →L[ℝ] (E × E)

set_option maxHeartbeats 2000000 in
lemma exists_diagonal :
    ∃ (D : BoundedSequences →L[ℝ] BoundedSequences) (e : ℕ → BoundedSequences),
      Function.Injective D ∧
      (∀ x, ‖D x‖ ≤ ‖x‖) ∧
      ∀ n, ‖e n‖ = 1 ∧ ‖D (e n)‖ ≤ 1 / ((n : ℝ) + 1) := by
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd_pos (n : ℕ) : 0 < d n := by
    dsimp [d]
    positivity
  have hd_le (n : ℕ) : d n ≤ 1 := by
    change 1 / ((n : ℝ) + 1) ≤ 1
    apply (div_le_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).2
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  let w : BoundedSequences :=
    BoundedContinuousFunction.ofNormedAddCommGroup d continuous_of_discreteTopology 1
      (fun n => by
        rw [Real.norm_of_nonneg (hd_pos n).le]
        exact hd_le n)
  let D : BoundedSequences →L[ℝ] BoundedSequences :=
    ContinuousLinearMap.mul ℝ BoundedSequences w
  have hD (x : BoundedSequences) (n : ℕ) : D x n = d n * x n := rfl
  let e (n : ℕ) : BoundedSequences :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun m : ℕ => if m = n then (1 : ℝ) else 0) continuous_of_discreteTopology 1
      (fun m => by by_cases h : m = n <;> simp [h])
  have he (n m : ℕ) : e n m = if m = n then (1 : ℝ) else 0 := rfl
  refine ⟨D, e, ?_, ?_, ?_⟩
  · intro x y h
    apply BoundedContinuousFunction.ext
    intro n
    have hn : d n * x n = d n * y n := by
      simpa only [hD] using congrArg (fun z : BoundedSequences => z n) h
    exact mul_left_cancel₀ (ne_of_gt (hd_pos n)) hn
  · intro x
    refine (BoundedContinuousFunction.norm_le (norm_nonneg x)).2 ?_
    intro n
    rw [hD, norm_mul, Real.norm_of_nonneg (hd_pos n).le]
    calc
      d n * ‖x n‖ ≤ 1 * ‖x n‖ :=
        mul_le_mul_of_nonneg_right (hd_le n) (norm_nonneg _)
      _ ≤ ‖x‖ := by
        simpa only [one_mul] using BoundedContinuousFunction.norm_coe_le_norm x n
  · intro n
    constructor
    · apply le_antisymm
      · refine (BoundedContinuousFunction.norm_le (show (0 : ℝ) ≤ 1 by norm_num)).2 ?_
        intro m
        by_cases h : m = n <;> simp [he, h]
      · simpa [he] using BoundedContinuousFunction.norm_coe_le_norm (e n) n
    · change ‖D (e n)‖ ≤ d n
      refine (BoundedContinuousFunction.norm_le (hd_pos n).le).2 ?_
      intro m
      rw [hD, he]
      by_cases h : m = n
      · subst m
        simp [Real.norm_of_nonneg (hd_pos n).le]
      · simpa only [if_neg h, mul_zero, norm_zero] using (hd_pos n).le

set_option maxHeartbeats 2000000 in
lemma exists_weighted_action {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →L[ℝ] E)
    (horbit : ∀ x : E, x ≠ 0 → ∀ y : E, ∃ B : E →L[ℝ] E, B (D x) = y) :
    ∃ S : NonUnitalSubalgebra ℝ (PairEnd E),
      IsClosed (S : Set (PairEnd E)) ∧
      ∃ act : (↥S) →ₙₐ[ℝ] (E →L[ℝ] E),
        IrreducibleAction (fun a x => act a x) ∧
        ∀ (a : ↥S) (x : E), ‖act a x‖ ≤ ‖a.val‖ * ‖D x‖ := by
  let P (T : PairEnd E) : Prop :=
    (∀ p : E × E, (T p).2 = 0) ∧ (∀ x : E, T (x, 0) = T (0, D x))
  let S : NonUnitalSubalgebra ℝ (PairEnd E) :=
    { carrier := {T | P T}
      zero_mem' := by
        change P 0
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      add_mem' := by
        intro T R hT hR
        change P T at hT
        change P R at hR
        change P (T + R)
        constructor
        · intro p
          change (T p).2 + (R p).2 = 0
          simp only [hT.1 p, hR.1 p, add_zero]
        · intro x
          change T (x, 0) + R (x, 0) = T (0, D x) + R (0, D x)
          rw [hT.2 x, hR.2 x]
      mul_mem' := by
        intro T R hT hR
        change P T at hT
        change P R at hR
        change P (T * R)
        constructor
        · intro p
          exact hT.1 (R p)
        · intro x
          exact congrArg (fun p : E × E => T p) (hR.2 x)
      smul_mem' := by
        intro r T hT
        change P T at hT
        change P (r • T)
        constructor
        · intro p
          change r • (T p).2 = 0
          rw [hT.1 p, smul_zero]
        · intro x
          exact congrArg (fun p : E × E => r • p) (hT.2 x) }
  have hclosed : IsClosed (S : Set (PairEnd E)) := by
    have heval (p : E × E) : Continuous (fun T : PairEnd E => T p) :=
      continuous_id.clm_apply continuous_const
    have hfirst (p : E × E) : IsClosed {T : PairEnd E | (T p).2 = 0} :=
      isClosed_eq (continuous_snd.comp (heval p)) continuous_const
    have hsecond (x : E) : IsClosed {T : PairEnd E | T (x, 0) = T (0, D x)} :=
      isClosed_eq (heval (x, 0)) (heval (0, D x))
    change IsClosed {T : PairEnd E | P T}
    have hset : {T : PairEnd E | P T} =
        (⋂ p : E × E, {T : PairEnd E | (T p).2 = 0}) ∩
          (⋂ x : E, {T : PairEnd E | T (x, 0) = T (0, D x)}) := by
      apply Set.ext
      intro T
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, P]
    rw [hset]
    exact (isClosed_iInter hfirst).inter (isClosed_iInter hsecond)
  have hmem (a : ↥S) : P a.val := a.property
  let act : (↥S) →ₙₐ[ℝ] (E →L[ℝ] E) :=
    { toFun := fun a =>
        (ContinuousLinearMap.fst ℝ E E).comp
          (a.val.comp (ContinuousLinearMap.inl ℝ E E))
      map_zero' := ContinuousLinearMap.ext fun _ => rfl
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
      map_mul' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro x
        change (a.val (b.val (x, 0))).1 = (a.val ((b.val (x, 0)).1, 0)).1
        have hb : b.val (x, 0) = ((b.val (x, 0)).1, 0) :=
          Prod.ext rfl ((hmem b).1 (x, 0))
        exact congrArg (fun p : E × E => (a.val p).1) hb }
  refine ⟨S, hclosed, act, ?_, ?_⟩
  · intro x hx y
    obtain ⟨B, hB⟩ := horbit x hx y
    let T : PairEnd E :=
      (ContinuousLinearMap.inl ℝ E E).comp
        (B.comp (D.comp (ContinuousLinearMap.fst ℝ E E) + ContinuousLinearMap.snd ℝ E E))
    have hT : P T := by
      constructor
      · intro p
        rfl
      · intro z
        change (B (D z + 0), (0 : E)) = (B (D 0 + D z), (0 : E))
        simp only [map_zero, add_zero, zero_add]
    refine ⟨⟨T, hT⟩, ?_⟩
    change B (D x + 0) = y
    simpa only [add_zero] using hB
  · intro a x
    change ‖(a.val (x, 0)).1‖ ≤ ‖a.val‖ * ‖D x‖
    rw [(hmem a).2 x]
    calc
      ‖(a.val (0, D x)).1‖ ≤ ‖a.val (0, D x)‖ := by
        rw [Prod.norm_def]
        exact le_max_left _ _
      _ ≤ ‖a.val‖ * ‖((0, D x) : E × E)‖ := a.val.le_opNorm _
      _ = ‖a.val‖ * ‖D x‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg (D x))]

universe v

lemma exists_large_index {ι : Type v} (U : Ultrafilter ι) (hU : CountablyIncomplete U) :
    ∃ k : ι → ℕ, ∀ N : ℕ, ∀ᶠ i in (U : Filter ι), N ≤ k i := by
  classical
  obtain ⟨s, hs, hnot⟩ := hU
  let k (i : ι) : ℕ := if h : ∃ n, i ∉ s n then Nat.find h else 0
  have hc : (⋂ n, s n)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
  have hc' : ∀ᶠ i in (U : Filter ι), i ∈ (⋂ n, s n)ᶜ := hc
  have hex : ∀ᶠ i in (U : Filter ι), ∃ n, i ∉ s n :=
    hc'.mono fun i hi => by
      simpa only [Set.mem_compl_iff, Set.mem_iInter, not_forall] using hi
  have hinit (N : ℕ) : ∀ᶠ i in (U : Filter ι), ∀ n < N, i ∈ s n := by
    induction N with
    | zero =>
        exact Filter.Eventually.of_forall (by simp)
    | succ N ih =>
        have hN : ∀ᶠ i in (U : Filter ι), i ∈ s N := hs N
        filter_upwards [ih, hN] with i hi hiN
        intro n hn
        by_cases hn' : n < N
        · exact hi n hn'
        · have h : n = N := by omega
          simpa only [h] using hiN
  refine ⟨k, fun N => ?_⟩
  filter_upwards [hex, hinit N] with i hi hiN
  have hki : k i = Nat.find hi := dif_pos hi
  rw [hki]
  exact Nat.le_of_not_gt fun hlt => (Nat.find_spec hi) (hiN _ hlt)

set_option maxHeartbeats 2000000 in
lemma diagonal_ultrapower_obstruction {A E : Type} [Norm A] [NormedAddCommGroup E]
    {ι : Type v} (U : Ultrafilter ι) (hU : CountablyIncomplete U)
    (act : A → E → E) (D : E → E) (e : ℕ → E)
    (he : ∀ n, ‖e n‖ = 1 ∧ ‖D (e n)‖ ≤ 1 / ((n : ℝ) + 1))
    (hact : ∀ a x, ‖act a x‖ ≤ ‖a‖ * ‖D x‖) :
    ¬ IrreducibleUltrapower U act := by
  intro hultra
  obtain ⟨k, hk⟩ := exists_large_index U hU
  let x : ι → E := fun i => e (k i)
  let y : ι → E := fun _ => e 0
  have hx (i : ι) : ‖x i‖ = 1 := (he (k i)).1
  have hy (i : ι) : ‖y i‖ = 1 := (he 0).1
  have hx₀ : ¬ Tendsto (fun i => ‖x i‖) (U : Filter ι) (𝓝 0) := by
    intro ht
    have hlt : ∀ᶠ i in (U : Filter ι), ‖x i‖ < 1 :=
      ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨i, hi⟩ := hlt.exists
    rw [hx i] at hi
    exact (lt_irrefl (1 : ℝ)) hi
  obtain ⟨a, ⟨C, hC⟩, ha⟩ :=
    hultra x ⟨1, fun i => (hx i).le⟩ hx₀ y ⟨1, fun i => (hy i).le⟩
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have haM (i : ι) : ‖a i‖ ≤ M := (hC i).trans (le_max_left C 0)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M)
  have hnear : ∀ᶠ i in (U : Filter ι), ‖act (a i) (x i) - y i‖ < (1 / 2 : ℝ) :=
    ha.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨i, hi, herr⟩ := ((hk N).and hnear).exists
  have hi' : (N : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hi
  have hratio : M * (1 / ((k i : ℝ) + 1)) ≤ (1 / 2 : ℝ) := by
    calc
      M * (1 / ((k i : ℝ) + 1)) = M / ((k i : ℝ) + 1) := by
        simp [div_eq_mul_inv]
      _ ≤ 1 / 2 := by
        apply (div_le_iff₀ (show 0 < (k i : ℝ) + 1 by positivity)).2
        linarith
  have hz : ‖act (a i) (x i)‖ ≤ (1 / 2 : ℝ) := by
    calc
      ‖act (a i) (x i)‖ ≤ ‖a i‖ * ‖D (x i)‖ := hact _ _
      _ ≤ M * ‖D (x i)‖ := mul_le_mul_of_nonneg_right (haM i) (norm_nonneg _)
      _ ≤ M * (1 / ((k i : ℝ) + 1)) := mul_le_mul_of_nonneg_left (he (k i)).2 hM
      _ ≤ 1 / 2 := hratio
  have htriangle := norm_sub_le (act (a i) (x i)) (act (a i) (x i) - y i)
  rw [sub_sub_cancel, hy i] at htriangle
  linarith

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma diagonal_module_counterexample {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (D : E →L[ℝ] E) (e : ℕ → E)
    (hDnorm : ∀ x, ‖D x‖ ≤ ‖x‖)
    (he : ∀ n, ‖e n‖ = 1 ∧ ‖D (e n)‖ ≤ 1 / ((n : ℝ) + 1))
    (horbit : ∀ x : E, x ≠ 0 → ∀ y : E, ∃ B : E →L[ℝ] E, B (D x) = y) :
    ¬ (∀ (A : Type) [NonUnitalNormedRing A] [NormedSpace ℝ A]
      [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
      (act : A →ₙₐ[ℝ] (E →L[ℝ] E)),
      (∃ C : ℝ, ∀ a : A, ∀ x : E, ‖act a x‖ ≤ C * ‖a‖ * ‖x‖) →
      IrreducibleAction (fun a x => act a x) →
      ∃ (ι : Type v) (U : Ultrafilter ι),
        CountablyIncomplete U ∧ IrreducibleUltrapower U (fun a x => act a x)) := by
  intro H
  obtain ⟨S, hclosed, act, hirred, hact⟩ := exists_weighted_action D horbit
  let ringS : NonUnitalNormedRing (↥S) := S.nonUnitalNormedRing
  letI : NonUnitalNormedRing (↥S) := ringS
  let spaceS : NormedSpace ℝ (↥S) :=
    { toModule := NonUnitalSubalgebra.instModule (S := S)
      norm_smul_le := by
        intro r a
        change ‖r • a.val‖ ≤ ‖r‖ * ‖a.val‖
        exact norm_smul_le r a.val }
  have completeS : CompleteSpace (↥S) := hclosed.isComplete.completeSpace_coe
  obtain ⟨ι, U, hU, hultra⟩ :=
    @H (↥S) ringS spaceS
      (NonUnitalSubalgebra.instIsScalarTowerSubtypeMem (S := S))
      (NonUnitalSubalgebra.instSMulCommClass (S := S)) completeS act (by
        refine ⟨1, fun a x => ?_⟩
        change ‖act a x‖ ≤ 1 * ‖a.val‖ * ‖x‖
        rw [one_mul]
        exact (hact a x).trans
          (mul_le_mul_of_nonneg_left (hDnorm x) (norm_nonneg _))) hirred
  refine @diagonal_ultrapower_obstruction (↥S) E ringS.toNorm _ ι U hU
    (fun a x => act a x) (fun x => D x) e he ?_ hultra
  intro a x
  change ‖act a x‖ ≤ ‖a.val‖ * ‖D x‖
  exact hact a x

end OMA.Mo297860Proof

open OMA.Mo297860Proof

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297860.main) := by
  classical
  intro h
  obtain ⟨D, e, hDinj, hDnorm, he⟩ := exists_diagonal
  have horbit : ∀ x : BoundedSequences, x ≠ 0 → ∀ y : BoundedSequences,
      ∃ B : BoundedSequences →L[ℝ] BoundedSequences, B (D x) = y := by
    intro x hx y
    have hDx : D x ≠ 0 := by
      intro hz
      exact hx (hDinj (hz.trans D.map_zero.symm))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, D x n ≠ 0 := by
      by_contra hmissing
      apply hDx
      apply BoundedContinuousFunction.ext
      intro n
      change D x n = 0
      by_contra hne
      exact hmissing ⟨n, hne⟩
    let ev : BoundedSequences →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ n
    refine ⟨ev.smulRight ((D x n)⁻¹ • y), ?_⟩
    change D x n • ((D x n)⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hnontrivial : Nontrivial BoundedSequences := by
    refine ⟨⟨e 0, 0, ?_⟩⟩
    intro hz
    have hn := (he 0).1
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  refine diagonal_module_counterexample D e hDnorm he horbit ?_
  intro A ringA spaceA towerA commA completeA act hbound hirred
  exact @h ℝ A BoundedSequences inferInstance ringA spaceA towerA commA completeA
    inferInstance inferInstance inferInstance hnontrivial act hbound hirred
