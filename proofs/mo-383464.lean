import OMAStatements.S_mo_383464

open Polynomial UniformSpace

-- adapted from `sphereCompletionMap_surjective` in mo-387291.lean
private theorem surjective_of_dense_range_subset {X Y Z : Type*}
    [MetricSpace X] [MetricSpace Y] [CompleteSpace X] {i : X → Y}
    (hi : Isometry i) {d : Z → Y} (hd : DenseRange d)
    (h : ∀ z, d z ∈ Set.range i) : Function.Surjective i :=
  isClosed_property hd hi.isClosedEmbedding.isClosed_range h

/-- Approximating the minimal polynomial of an element gives nearby roots in the
algebraically closed field. -/
private theorem dense_algebraically_closed {K L A B : Type*}
    [Field K] [NormedField L] [Field A] [NormedField B]
    [Algebra K L] [Algebra K A] [Algebra K B] [Algebra L B] [Algebra A B]
    [IsScalarTower K L B] [IsScalarTower K A B]
    [IsAlgClosed A] [Algebra.IsAlgebraic L B]
    (hd : DenseRange (algebraMap K L)) (hi : Isometry (algebraMap L B)) :
    DenseRange (algebraMap A B) := by
  rw [Metric.denseRange_iff]
  intro x δ hδ
  let p := minpoly L x
  have hp : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hx : (p.map (algebraMap L B)).eval x = 0 := by
    rw [eval_map_algebraMap]
    exact minpoly.aeval L x
  have hn : p.natDegree ≠ 0 := by
    intro h
    have h1 : p = 1 := hp.natDegree_eq_zero.mp h
    simp [h1] at hx
  let M := max ‖x‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε := (δ / M) ^ p.natDegree / (p.natDegree + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨q, hq, hdeg, hcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hp hε
  let qA := q.map (algebraMap K A)
  have hsplit : qA.Splits := IsAlgClosed.splits qA
  have hmap : qA.map (algebraMap A B) = (q.map (algebraMap K L)).map (algebraMap L B) := by
    dsimp [qA]
    rw [Polynomial.map_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq K A B,
      ← IsScalarTower.algebraMap_eq K L B]
  have hcoeff' : ∀ n, ‖(qA.map (algebraMap A B)).coeff n -
      (p.map (algebraMap L B)).coeff n‖ < ε := by
    intro n
    simpa only [hmap, coeff_map, ← map_sub, hi.norm_map_of_map_zero (map_zero _)] using hcoeff n
  have hdeg' : (qA.map (algebraMap A B)).natDegree = (p.map (algebraMap L B)).natDegree := by
    simpa [qA] using hdeg.symm
  obtain ⟨b, hb, hbδ⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt hε hx
    (hp.map _) ((hq.map _).map _) hdeg' hcoeff' (hsplit.map _)
  rw [hsplit.roots_map, Multiset.mem_map] at hb
  obtain ⟨a, -, rfl⟩ := hb
  have hbound : ((↑p.natDegree + 1) * ε) ^ (p.natDegree : ℝ)⁻¹ * M = δ := by
    have hn' : (p.natDegree : ℝ) ≠ 0 := by exact_mod_cast hn
    have hcast : (p.natDegree : ℝ) + 1 ≠ 0 := by positivity
    have hmul : ((p.natDegree : ℝ) + 1) * ε = (δ / M) ^ p.natDegree := by
      dsimp [ε]
      field_simp
    rw [hmul, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hδ.le hM.le),
      mul_inv_cancel₀ hn', Real.rpow_one, div_mul_cancel₀ _ hM.ne']
  refine ⟨a, ?_⟩
  rw [dist_eq_norm]
  exact hbδ.trans_eq (by simpa [M] using hbound)

theorem OMA.solution : type_of% @OMA.S_mo_383464.main := by
  constructor
  · intro K L B _ _ _ _ _ _ _ _ _ _ hd hi
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    have hdK : DenseRange (algebraMap K B) :=
      dense_algebraically_closed (A := K) hd hi
    have hsurj := surjective_of_dense_range_subset hi hdK fun a =>
      ⟨algebraMap K L a, (IsScalarTower.algebraMap_apply K L B a).symm⟩
    apply IsAlgClosed.of_exists_root L
    intro p _ hp
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_aeval_eq_zero B p (degree_pos_of_irreducible hp).ne'
    obtain ⟨a, rfl⟩ := hsurj b
    refine ⟨a, hi.injective ?_⟩
    rwa [← aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
  · intro K L A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ hiLB hiAB
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    have hdAB : DenseRange (algebraMap A B) := dense_algebraically_closed hd hiLB
    refine ⟨hdAB, ?_⟩
    let f := hiAB.mapRingHom
    have hf : Isometry f := hiAB.isometry_mapRingHom
    have hd' : DenseRange (fun a : A => (algebraMap A B a : Completion B)) :=
      Completion.denseRange_coe.comp hdAB (Completion.continuous_coe B)
    have hsurj := surjective_of_dense_range_subset hf hd' fun a =>
      ⟨(a : Completion A), hiAB.mapRingHom_coe a⟩
    exact ⟨RingEquiv.ofBijective f ⟨hf.injective, hsurj⟩, hf, hiAB.mapRingHom_coe⟩
