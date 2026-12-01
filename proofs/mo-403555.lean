import OMAStatements.S_mo_403555

namespace OMA_mo_403555

open Matrix SimpleGraph
open scoped BigOperators

private theorem mul_self_eq_smul_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) :
    A * A = c • A ↔ ∀ i, hA.eigenvalues i * hA.eigenvalues i = c * hA.eigenvalues i := by
  let U := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
  have hD : A = U (diagonal hA.eigenvalues) := by
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hA.spectral_theorem
  conv_lhs => rw [hD]
  have hU : Function.Injective (fun M => U M) := U.injective
  rw [← map_mul, ← map_smul, hU.eq_iff, diagonal_mul_diagonal, ← diagonal_smul]
  constructor
  · intro he i
    simpa using congrArg (fun M : Matrix V V ℝ => M i i) he
  · intro he
    congr 1
    funext i
    exact he i

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Zero eigenvectors of a connected graph are constant, so at most one basis vector has
eigenvalue zero. -/
private theorem lap_eigenvalues_zero_unique (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {i j : V} (hi : (G.isHermitian_lapMatrix ℝ).eigenvalues i = 0)
    (hj : (G.isHermitian_lapMatrix ℝ).eigenvalues j = 0) : i = j := by
  let H := G.isHermitian_lapMatrix ℝ
  let b := H.eigenvectorBasis.toBasis
  let v := hc.nonempty.some
  have hconst (k : V) (hk : H.eigenvalues k = 0) (w : V) :
      (b k).ofLp w = (b k).ofLp v := by
    have hz : G.lapMatrix ℝ *ᵥ (b k).ofLp = 0 := by
      simpa only [b, OrthonormalBasis.coe_toBasis, hk, zero_smul] using H.mulVec_eigenvectorBasis k
    exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hz) w v (hc w v)
  have hn : (b j).ofLp v ≠ 0 := by
    intro hz
    have hv : (b j).ofLp = 0 := funext fun w => (hconst j hj w).trans hz
    exact b.ne_zero j (by simpa using hv)
  have hprop : b i = ((b i).ofLp v / (b j).ofLp v) • b j := by
    apply WithLp.ofLp_injective
    funext w
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hconst i hi w, hconst j hj w,
      div_mul_cancel₀ _ hn]
  by_contra hne
  have hr := congrArg (fun x => b.repr x i) hprop
  simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne] at hr

private theorem lap_eigenvalues₀_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (i : Fin (Fintype.card V)) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i = 0 ↔ i.val = Fintype.card V - 1 := by
  let H := G.isHermitian_lapMatrix ℝ
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he (k : Fin (Fintype.card V)) : H.eigenvalues (e k) = H.eigenvalues₀ k := by
    change H.eigenvalues₀ (e.symm (e k)) = _
    rw [e.symm_apply_apply]
  have hnonneg (k : Fin (Fintype.card V)) : 0 ≤ H.eigenvalues₀ k := by
    rw [← he]
    exact (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg _
  have : Nonempty V := hc.nonempty
  have hprod : ∏ k, H.eigenvalues k = 0 := by
    simpa only [G.det_lapMatrix_eq_zero, RCLike.ofReal_real_eq_id, id_eq] using
      H.det_eq_prod_eigenvalues.symm
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hk' : H.eigenvalues₀ (e.symm k) = 0 := by simpa only [← he, e.apply_symm_apply] using hk
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by have := i.isLt; omega⟩
  have hlast : H.eigenvalues₀ last = 0 :=
    le_antisymm ((H.eigenvalues₀_antitone (show e.symm k ≤ last from by
      have := (e.symm k).isLt
      change (e.symm k).val ≤ Fintype.card V - 1
      omega)).trans_eq hk') (hnonneg last)
  change H.eigenvalues₀ i = 0 ↔ i.val = last.val
  refine ⟨fun hi => congrArg Fin.val (e.injective ?_), fun hi => (Fin.ext hi : i = last) ▸ hlast⟩
  exact lap_eigenvalues_zero_unique G hc ((he i).trans hi) ((he last).trans hlast)

/-- The complete graph has Laplacian `n • I - J`, where every entry of `J` is one. -/
private theorem complete_lap_mul_self (hn : 2 ≤ Fintype.card V) :
    let L := (⊤ : SimpleGraph V).lapMatrix ℝ
    L * L = (Fintype.card V : ℝ) • L := by
  let c : ℝ := Fintype.card V
  let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
  have hL : (⊤ : SimpleGraph V).lapMatrix ℝ = c • (1 : Matrix V V ℝ) - J := by
    have hcard : ((Fintype.card V - 1 : ℕ) : ℝ) = c - 1 := by
      dsimp [c]
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.complete_graph_degree, J,
        hcard]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij, J]
  have hJ : J * J = c • J := by
    ext i j
    simp [J, c, Matrix.mul_apply]
  change (⊤ : SimpleGraph V).lapMatrix ℝ * (⊤ : SimpleGraph V).lapMatrix ℝ =
    c • (⊤ : SimpleGraph V).lapMatrix ℝ
  rw [hL, mul_sub, sub_mul, sub_mul]
  simp [hJ, smul_sub]

private theorem complete_of_lap_mul_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {c : ℝ} (hL : G.lapMatrix ℝ * G.lapMatrix ℝ = c • G.lapMatrix ℝ) :
    G = ⊤ := by
  -- For nonadjacent endpoints the corresponding entry of the Laplacian square counts
  -- common neighbors.
  have hstep {a b d : V} (hab : G.Adj a b) (hbd : G.Adj b d) (had : a ≠ d) :
      G.Adj a d := by
    by_contra hnad
    have hz : (G.adjMatrix ℝ * G.adjMatrix ℝ) a d = 0 := by
      have hh := congrArg (fun M : Matrix V V ℝ => M a d) hL
      simpa only [SimpleGraph.lapMatrix, mul_sub, sub_mul, Matrix.sub_apply,
        SimpleGraph.degMatrix, diagonal_mul_diagonal, diagonal_mul, mul_diagonal,
        diagonal_apply_ne _ had, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
        if_neg hnad, mul_zero, zero_mul, sub_zero, zero_sub, smul_zero, neg_sub,
        zero_add, sub_neg_eq_add, add_zero, diagonal_apply_eq] using hh
    rw [SimpleGraph.adjMatrix_mul_apply] at hz
    have hle : (1 : ℝ) ≤ ∑ u ∈ G.neighborFinset a, G.adjMatrix ℝ u d := by
      have hm := Finset.single_le_sum (f := fun u => G.adjMatrix ℝ u d)
        (fun u _ => show 0 ≤ G.adjMatrix ℝ u d from by simp [SimpleGraph.adjMatrix_apply]; split <;> norm_num)
        (G.mem_neighborFinset a b |>.2 hab)
      simpa only [SimpleGraph.adjMatrix_apply, if_pos hbd] using hm
    linarith
  have hwalk {a d : V} (p : G.Walk a d) : a = d ∨ G.Adj a d := by
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b d hab _ ih =>
      rcases ih with rfl | hbd
      · exact Or.inr hab
      · by_cases had : a = d
        · exact Or.inl had
        · exact Or.inr (hstep hab hbd had)
  refine SimpleGraph.eq_top_iff_forall_ne_adj.mpr fun a d had => ?_
  obtain ⟨p⟩ := hc a d
  exact (hwalk p).resolve_left had

open OMA.S_mo_403555

/-- All eigenvalues before the final zero coincide exactly when the Laplacian square is a
scalar multiple of the Laplacian. -/
private theorem lapSpread_eq_zero_iff (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    letI : DecidableRel G.Adj := Classical.decRel _
    lapSpread G hn = 0 ↔ ∃ c : ℝ, G.lapMatrix ℝ * G.lapMatrix ℝ = c • G.lapMatrix ℝ := by
  let _ : DecidableRel G.Adj := Classical.decRel _
  let H := G.isHermitian_lapMatrix ℝ
  let first : Fin (Fintype.card V) := ⟨0, by omega⟩
  let secondLast : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he (i : Fin (Fintype.card V)) : H.eigenvalues (e i) = H.eigenvalues₀ i := by
    change H.eigenvalues₀ (e.symm (e i)) = _
    rw [e.symm_apply_apply]
  have hz (i : Fin (Fintype.card V)) :
      H.eigenvalues₀ i = 0 ↔ i.val = Fintype.card V - 1 :=
    lap_eigenvalues₀_zero_iff G hc i
  change H.eigenvalues₀ first - H.eigenvalues₀ secondLast = 0 ↔
    ∃ c : ℝ, G.lapMatrix ℝ * G.lapMatrix ℝ = c • G.lapMatrix ℝ
  rw [sub_eq_zero]
  constructor
  · intro hs
    refine ⟨H.eigenvalues₀ first, (mul_self_eq_smul_iff H _).mpr ?_⟩
    intro v
    obtain ⟨i, rfl⟩ := e.surjective v
    rw [he]
    by_cases hi : i.val = Fintype.card V - 1
    · simp [(hz i).mpr hi]
    · have hfirst : first ≤ i := Nat.zero_le _
      have hsecond : i ≤ secondLast := by
        have := i.isLt
        change i.val ≤ Fintype.card V - 2
        omega
      rw [le_antisymm (H.eigenvalues₀_antitone hfirst)
        ((le_of_eq hs).trans (H.eigenvalues₀_antitone hsecond))]
  · rintro ⟨c, hL⟩
    have hc' (i : Fin (Fintype.card V)) (hi : i.val ≠ Fintype.card V - 1) :
        H.eigenvalues₀ i = c := by
      have hh := (mul_self_eq_smul_iff H c).mp hL (e i)
      rw [he] at hh
      exact mul_right_cancel₀ (mt (hz i).mp hi) hh
    exact (hc' first (by change 0 ≠ Fintype.card V - 1; omega)).trans
      (hc' secondLast (by change Fintype.card V - 2 ≠ Fintype.card V - 1; omega)).symm

end OMA_mo_403555

open OMA_mo_403555 OMA.S_mo_403555 in
theorem OMA.solution : type_of% @OMA.S_mo_403555.main := by
  intro V _ _ hn
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · apply (lapSpread_eq_zero_iff ⊤ SimpleGraph.connected_top hn).mpr
    refine ⟨(Fintype.card V : ℝ), ?_⟩
    have hd : Classical.decRel (⊤ : SimpleGraph V).Adj =
        (inferInstance : DecidableRel (⊤ : SimpleGraph V).Adj) := Subsingleton.elim _ _
    rw [hd]
    exact complete_lap_mul_self hn
  · intro G hc
    let _ : DecidableRel G.Adj := Classical.decRel _
    constructor
    · unfold lapSpread
      apply sub_nonneg.mpr
      exact (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone (Nat.zero_le _)
    · intro hz
      obtain ⟨c, hL⟩ := (lapSpread_eq_zero_iff G hc hn).mp hz
      exact complete_of_lap_mul_self G hc hL
