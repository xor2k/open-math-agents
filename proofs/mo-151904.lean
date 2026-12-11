import OMAStatements.S_mo_151904
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.NoncommRing
namespace OMA.S_mo_151904.Proof

private lemma ad_cube {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (G : CominusculeThreeGrading K L) (e : L) (he : e ∈ G.gPos) (z : L) :
    ⁅e, ⁅e, ⁅e, z⁆⁆⁆ = 0 := by
  have hpos : ∀ w ∈ G.gPos, ⁅e, ⁅e, ⁅e, w⁆⁆⁆ = 0 := by
    intro w hw
    simp [G.bracket_pos_pos e he w hw]
  have hstep : ∀ w ∈ G.gZero, ⁅e, w⁆ ∈ G.gPos := by
    intro w hw
    rw [← lie_skew e w]
    exact G.gPos.neg_mem (G.bracket_zero_pos w hw e he)
  have hzero : ∀ w ∈ G.gZero, ⁅e, ⁅e, ⁅e, w⁆⁆⁆ = 0 := by
    intro w hw
    simp [G.bracket_pos_pos e he _ (hstep w hw)]
  have hneg : ∀ w ∈ G.gNeg, ⁅e, ⁅e, ⁅e, w⁆⁆⁆ = 0 := by
    intro w hw
    exact G.bracket_pos_pos e he _ (hstep _ (G.bracket_pos_neg e he w hw))
  have hz : z ∈ G.gNeg ⊔ G.gZero ⊔ G.gPos := by simp [G.span_eq_top]
  rcases Submodule.mem_sup.mp hz with ⟨u, hu, p, hp, rfl⟩
  rcases Submodule.mem_sup.mp hu with ⟨m, hm, o, ho, rfl⟩
  simp only [lie_add, hneg m hm, hzero o ho, hpos p hp, add_zero]

private lemma radical_mul {K : Type*} [Field K] {n k : ℕ}
    {A B : Matrix (Fin n) (Fin n) K}
    (hA : IsTypeACominusculeNilradical n k A)
    (hB : IsTypeACominusculeNilradical n k B) :
    A * B = 0 := by
  ext i l
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val < k
  · rw [hA i j (fun ⟨_, h⟩ => Nat.not_le_of_lt hj h), zero_mul]
  · rw [hB j l (fun ⟨h, _⟩ => hj h), mul_zero]

private def conjugate {K : Type*} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  (g : Matrix (Fin n) (Fin n) K) * X * (↑(g⁻¹) : Matrix (Fin n) (Fin n) K)

private lemma square_zero_of_conjugate {K : Type*} [Field K] {n k : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) K} {X : Matrix (Fin n) (Fin n) K}
    (h : IsTypeACominusculeNilradical n k (conjugate g X)) :
    X * X = 0 := by
  have hmul : conjugate g X * conjugate g X = conjugate g (X * X) := by
    unfold conjugate
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  have hz := radical_mul h h
  rw [hmul] at hz
  unfold conjugate at hz
  rw [← zero_mul (↑(g⁻¹) : Matrix (Fin n) (Fin n) K), Units.mul_left_inj,
    ← mul_zero (↑g : Matrix (Fin n) (Fin n) K), Units.mul_right_inj] at hz
  exact hz

private def pad {K : Type*} [Field K] {n k : ℕ} : (Fin k → K) →ₗ[K] (Fin n → K) where
  toFun x i := if h : i.val < k then x ⟨i.val, h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : i.val < k <;> simp [h]
  map_smul' c x := by
    funext i
    by_cases h : i.val < k <;> simp [h]

private lemma mem_pad {K : Type*} [Field K] {n k : ℕ} {x : Fin n → K} :
    x ∈ LinearMap.range (pad (K := K) (n := n) (k := k)) ↔
      ∀ i : Fin n, k ≤ i.val → x i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    simp [pad, Nat.not_lt_of_ge hi]
  · intro hx
    refine ⟨fun i => if h : i.val < n then x ⟨i.val, h⟩ else 0, ?_⟩
    funext i
    by_cases hi : i.val < k
    · simp [pad, hi, i.isLt]
    · simpa [pad, hi] using (hx i (Nat.le_of_not_lt hi)).symm

private lemma finrank_pad {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n) :
    Module.finrank K (LinearMap.range (pad (K := K) (n := n) (k := k))) = k := by
  rw [LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro x y he
  funext i
  have ei := congrFun he (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n)
  simpa [pad, i.isLt] using ei

private lemma radical_iff {K : Type*} [Field K] {n k : ℕ} {Y : Matrix (Fin n) (Fin n) K} :
    IsTypeACominusculeNilradical n k Y ↔
      LinearMap.range Y.mulVecLin ≤ LinearMap.range (pad (k := k)) ∧
      LinearMap.range (pad (k := k)) ≤ LinearMap.ker Y.mulVecLin := by
  constructor
  · intro hY
    constructor
    · rintro _ ⟨v, rfl⟩
      apply mem_pad.mpr
      intro i hi
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      rw [hY i j (by omega), zero_mul]
    · intro v hv
      rw [LinearMap.mem_ker]
      funext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val < k
      · rw [hY i j (by omega), zero_mul]
      · rw [mem_pad.mp hv j (Nat.le_of_not_lt hj), mul_zero]
  · rintro ⟨hR, hW⟩ i j hij
    let v : Fin n → K := Pi.single j 1
    have hv : Y.mulVecLin v = Y.col j := Matrix.mulVec_single_one Y j
    by_cases hi : k ≤ i.val
    · have hmem := hR (show Y.mulVecLin v ∈ LinearMap.range Y.mulVecLin from ⟨v, rfl⟩)
      rw [hv] at hmem
      exact mem_pad.mp hmem i hi
    · have hj : j.val < k := by omega
      have hvU : v ∈ LinearMap.range (pad (k := k)) := by
        apply mem_pad.mpr
        intro l hl
        have hlj : l ≠ j := by
          intro h
          subst l
          omega
        simp [v, hlj]
      have h := LinearMap.mem_ker.mp (hW hvU)
      rw [hv] at h
      exact congrFun h i

private lemma exists_intermediate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {R W : Submodule K V} (hRW : R ≤ W) {k : ℕ}
    (hr : Module.finrank K R ≤ k) (hw : k ≤ Module.finrank K W) :
    ∃ U : Submodule K V, R ≤ U ∧ U ≤ W ∧ Module.finrank K U = k := by
  let R' := R.comap W.subtype
  have hr' : Module.finrank K R' = Module.finrank K R :=
    (Submodule.comapSubtypeEquivOfLe hRW).finrank_eq
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl R'
  have hdim := Submodule.finrank_add_eq_of_isCompl hC
  have hle : Module.finrank K (Fin (k - Module.finrank K R) → K) ≤ Module.finrank K C := by
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hle
  let Q := (LinearMap.range f).map C.subtype
  have hQC : Q ≤ C := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hQ : Module.finrank K Q = k - Module.finrank K R := by
    rw [Submodule.finrank_map_subtype_eq, LinearMap.finrank_range_of_inj hf,
      Module.finrank_fin_fun]
  have hdis : Disjoint R' Q := hC.disjoint.mono_right hQC
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq R' Q
  rw [hdis.eq_bot, finrank_bot, add_zero, hr', hQ] at hsum
  refine ⟨(R' ⊔ Q).map W.subtype, ?_, ?_, ?_⟩
  · have hm : R'.map W.subtype = R := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hRW]
    rw [← hm]
    exact Submodule.map_mono le_sup_left
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rw [Submodule.finrank_map_subtype_eq, hsum]
    omega

private lemma conjugate_lin {K : Type*} [Field K] {n : ℕ}
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (X : Matrix (Fin n) (Fin n) K)
    (g : Matrix.GeneralLinearGroup (Fin n) K)
    (hg : Matrix.GeneralLinearGroup.toLin g = LinearMap.GeneralLinearGroup.ofLinearEquiv e) :
    (conjugate g X).mulVecLin = e.toLinearMap.comp (X.mulVecLin.comp e.symm.toLinearMap) := by
  have hgi : Matrix.GeneralLinearGroup.toLin g⁻¹ =
      LinearMap.GeneralLinearGroup.ofLinearEquiv e.symm := by
    rw [map_inv, hg]
    rfl
  have h₁ : (↑g : Matrix (Fin n) (Fin n) K).mulVecLin = e.toLinearMap := by
    apply LinearMap.ext
    intro v
    rw [← Matrix.GeneralLinearGroup.toLin_apply, hg]
    rfl
  have h₂ : (↑(g⁻¹) : Matrix (Fin n) (Fin n) K).mulVecLin = e.symm.toLinearMap := by
    apply LinearMap.ext
    intro v
    rw [← Matrix.GeneralLinearGroup.toLin_apply, hgi]
    rfl
  simp only [conjugate, Matrix.mulVecLin_mul, h₁, h₂, LinearMap.comp_assoc]

private lemma radical_conjugacy {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n)
    (X : Matrix (Fin n) (Fin n) K) :
    (∃ g : Matrix.GeneralLinearGroup (Fin n) K,
      IsTypeACominusculeNilradical n k (conjugate g X)) ↔
      X * X = 0 ∧ Module.finrank K (LinearMap.range X.mulVecLin) ≤ min k (n - k) := by
  let T := LinearMap.range (pad (K := K) (n := n) (k := k))
  have hT : Module.finrank K T = k := finrank_pad hk
  constructor
  · rintro ⟨g, hg⟩
    have hsq := square_zero_of_conjugate hg
    let Y := conjugate g X
    have hrank : Y.rank = X.rank := by
      unfold Y conjugate
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units g⁻¹),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units g)]
    obtain ⟨hRT, hTW⟩ := radical_iff.mp hg
    have hR := Submodule.finrank_mono hRT
    have hW := Submodule.finrank_mono hTW
    have hn := Y.mulVecLin.finrank_range_add_finrank_ker
    change Module.finrank K T ≤ Module.finrank K (LinearMap.ker Y.mulVecLin) at hW
    change Module.finrank K (LinearMap.range Y.mulVecLin) ≤ Module.finrank K T at hR
    rw [hT] at hW hR
    rw [Module.finrank_fin_fun] at hn
    change Module.finrank K _ = Module.finrank K _ at hrank
    refine ⟨hsq, le_min (hrank ▸ hR) ?_⟩
    omega
  · rintro ⟨hsq, hr⟩
    have hRW : LinearMap.range X.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
      rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hsq, Matrix.mulVecLin_zero]
    have hn := X.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hn
    obtain ⟨U, hRU, hUW, hU⟩ := exists_intermediate hRW
      (le_trans hr (min_le_left _ _)) (by have := le_trans hr (min_le_right _ _); omega)
    let eU : U ≃ₗ[K] T := LinearEquiv.ofFinrankEq U T (hU.trans hT.symm)
    obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq eU
    have heU (v : Fin n → K) : e v ∈ T ↔ v ∈ U := by
      constructor
      · intro hv
        let y : T := ⟨e v, hv⟩
        have h := he (eU.symm y)
        rw [eU.apply_symm_apply] at h
        have hv' : (↑(eU.symm y) : Fin n → K) = v := e.injective h.symm
        rw [← hv']
        exact (eU.symm y).property
      · intro hv
        rw [← he ⟨v, hv⟩]
        exact (eU ⟨v, hv⟩).property
    let g : Matrix.GeneralLinearGroup (Fin n) K :=
      Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
    refine ⟨g, radical_iff.mpr ?_⟩
    change LinearMap.range (conjugate g X).mulVecLin ≤ T ∧
      T ≤ LinearMap.ker (conjugate g X).mulVecLin
    rw [conjugate_lin e X g (Matrix.GeneralLinearGroup.toLin.apply_symm_apply _)]
    constructor
    · rintro _ ⟨v, rfl⟩
      exact (heU _).mpr (hRU ⟨e.symm v, rfl⟩)
    · intro v hv
      have hx : e.symm v ∈ U := (heU _).mp (by simpa only [e.apply_symm_apply] using hv)
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.mem_ker.mp (hUW hx), map_zero]

private lemma jordan_properties {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    (jordan3Matrix K n) ^ 3 = 0 ∧ Matrix.trace (jordan3Matrix K n) = 0 ∧
    jordan3Matrix K n * jordan3Matrix K n ≠ 0 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hba : b ≠ a := by simp [Fin.ext_iff, b, a]
  have hca : c ≠ a := by simp [Fin.ext_iff, c, a]
  have hcb : c ≠ b := by simp [Fin.ext_iff, c, b]
  have hJ : jordan3Matrix K n = Matrix.single a b 1 + Matrix.single b c 1 := by
    ext i j
    simp only [jordan3Matrix, Matrix.add_apply, Matrix.single, Matrix.of_apply, Fin.ext_iff,
      a, b, c]
    split_ifs <;> first | omega | simp only [add_zero, zero_add]
  have hsq : jordan3Matrix K n * jordan3Matrix K n = Matrix.single a c 1 := by
    rw [hJ, add_mul, mul_add, mul_add]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hba, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hca, Matrix.single_mul_single_of_ne _ _ _ _ hcb]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_succ, pow_two, hsq, hJ, mul_add,
      Matrix.single_mul_single_of_ne _ _ _ _ hca, Matrix.single_mul_single_of_ne _ _ _ _ hcb,
      add_zero]
  · rw [hJ, Matrix.trace_add, Matrix.trace_single_eq_of_ne _ _ _ hba.symm,
      Matrix.trace_single_eq_of_ne _ _ _ hcb.symm, add_zero]
  · intro hz
    rw [hsq] at hz
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) K => M a c) hz
    exact one_ne_zero (by simpa only [Matrix.single_apply_same, Matrix.zero_apply] using h)

private lemma block_mul {K : Type*} [CommRing K] {n : ℕ}
    (B C : Matrix (Fin n) (Fin n) K) :
    blockUpperMatrix B * blockUpperMatrix C = 0 := by
  simp only [blockUpperMatrix, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, Matrix.fromBlocks_zero]

private lemma commutator_cube {R : Type*} [Ring R] {X : R} (hX : X * X = 0) (Z : R) :
    X * (X * (X * Z - Z * X) - (X * Z - Z * X) * X) -
      (X * (X * Z - Z * X) - (X * Z - Z * X) * X) * X = 0 := by
  calc
    _ = (X * X) * (X * Z - 3 * (Z * X)) + (3 * (X * Z) - Z * X) * (X * X) := by
      noncomm_ring
    _ = 0 := by simp [hX]

end OMA.S_mo_151904.Proof

open OMA.S_mo_151904 OMA.S_mo_151904.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_151904.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ G
    constructor
    · intro α e he z
      simpa only [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero] using
        congrArg α (ad_cube G e he (α.symm z))
    · intro x hx z hz y _
      calc
        ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ := by
          rw [leibniz_lie, G.bracket_pos_pos x hx z hz, lie_zero, add_zero]
        _ = ⁅⁅z, y⁆, x⁆ := by
          rw [← lie_skew y z, lie_neg, lie_skew ⁅z, y⁆ x]
  · intro K _ n k hk
    refine ⟨fun _ _ => radical_mul, radical_conjugacy hk, ?_⟩
    intro X
    change (∃ g, IsTypeACominusculeNilradical n k (conjugate g X)) ↔
      (∃ g, IsTypeACominusculeNilradical n (n - k) (conjugate g X))
    rw [radical_conjugacy hk, radical_conjugacy (Nat.sub_le n k)]
    rw [Nat.sub_sub_self hk, min_comm k (n - k)]
  · intro K _ n hn
    obtain ⟨hc, ht, hsq⟩ := jordan_properties (K := K) hn
    refine ⟨hc, ht, hsq, ?_⟩
    rintro k _ ⟨g, hg⟩
    exact hsq (square_zero_of_conjugate (g := g) hg)
  · intro K _ n S₁ S₂ A₁ A₂ hS₁ _ hA₁ _
    refine ⟨⟨?_, block_mul S₁ S₂, commutator_cube (block_mul S₁ S₁)⟩,
      ⟨?_, block_mul A₁ A₂, commutator_cube (block_mul A₁ A₁)⟩⟩
    · simp only [blockUpperMatrix, symplecticFormMatrix, Matrix.fromBlocks_transpose,
        Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.mul_one, neg_one_mul, add_zero, Matrix.fromBlocks_add, hS₁,
        add_neg_cancel, Matrix.fromBlocks_zero]
    · simp only [blockUpperMatrix, splitOrthogonalFormMatrix, Matrix.fromBlocks_transpose,
        Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.mul_one, Matrix.one_mul, add_zero, Matrix.fromBlocks_add, hA₁,
        neg_add_cancel, Matrix.fromBlocks_zero]
