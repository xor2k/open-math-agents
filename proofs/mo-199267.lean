import OMAStatements.S_mo_199267

open Matrix
open scoped BigOperators

namespace OMA.Mo199267Proof

open OMA.S_mo_199267

variable {n : ℕ}

private def indicator (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then 1 else 0

private lemma indicator_dotProduct (S : Finset (Fin n)) (v : Fin n → ℝ) :
    indicator S ⬝ᵥ v = ∑ i ∈ S, v i := by
  simp only [dotProduct, indicator, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma lap_eq_smul (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    lap G d = (d : ℝ)⁻¹ • G.lapMatrix ℝ := by
  have hdeg : G.degMatrix ℝ = (d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases h : i = j <;>
      simp [SimpleGraph.degMatrix, one_apply, h, hreg j]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [lap, SimpleGraph.lapMatrix, hdeg, smul_sub, smul_smul, inv_mul_cancel₀ hd', one_smul]

private lemma indicator_energy (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    indicator S ⬝ᵥ (G.lapMatrix ℝ *ᵥ indicator S) = (cut G S : ℝ) := by
  have hrow (i) (hi : i ∈ S) :
      (G.lapMatrix ℝ *ᵥ indicator S) i =
        ∑ j ∈ Sᶜ, (if G.Adj i j then (1 : ℝ) else 0) := by
    have hinside : ∑ j ∈ G.neighborFinset i, indicator S j =
        ∑ j ∈ S, (if G.Adj i j then (1 : ℝ) else 0) := by
      simp only [indicator, Finset.sum_boole]
      have hfilter : (G.neighborFinset i).filter (· ∈ S) = S.filter (G.Adj i) := by
        ext j
        simp [and_comm]
      rw [hfilter]
    have hsplit := Finset.sum_add_sum_compl S (fun j => if G.Adj i j then (1 : ℝ) else 0)
    rw [G.lapMatrix_mulVec_apply, show indicator S i = 1 by simp [indicator, hi],
      mul_one, G.degree_eq_sum_if_adj, ← hsplit, hinside, add_sub_cancel_left]
  calc
    indicator S ⬝ᵥ (G.lapMatrix ℝ *ᵥ indicator S) =
        ∑ i ∈ S, (G.lapMatrix ℝ *ᵥ indicator S) i := indicator_dotProduct _ _
    _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, (if G.Adj i j then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl hrow
    _ = (cut G S : ℝ) := by
      rw [cut, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      push_cast
      rfl

/-- Keeping the coordinates below the spectral threshold bounds the remaining energy. -/
private lemma spectral_split {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (x : Fin n → ℝ) (lam : ℝ) :
    ∃ w ∈ (⨆ (μ : ℝ) (_ : μ < lam), Module.End.eigenspace A.toLin' μ),
      x ⬝ᵥ w = w ⬝ᵥ w ∧
        lam * (x ⬝ᵥ x - w ⬝ᵥ w) ≤ x ⬝ᵥ (A *ᵥ x) := by
  classical
  let T := A.toEuclideanLin
  have hp : T.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hA
  have hT := hp.isSymmetric
  let B := hT.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  let μ := hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hμ (i) : 0 ≤ μ i :=
    eigenvalue_nonneg_of_nonneg (hT.hasEigenvalue_eigenvalues _ i) hp.re_inner_nonneg_right
  let v := WithLp.toLp 2 x
  let a := WithLp.ofLp (B.repr v)
  let b := fun i => if μ i < lam then a i else 0
  let z := B.repr.symm (WithLp.toLp 2 b)
  let w := WithLp.ofLp z
  have hz (i) : B.repr z i = b i := by simp [z]
  have hdot (y u : EuclideanSpace ℝ (Fin n)) :
      WithLp.ofLp y ⬝ᵥ WithLp.ofLp u = ∑ i, B.repr y i * B.repr u i := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] using
      (B.repr.inner_map_map u y).symm
  have hxx : x ⬝ᵥ x = ∑ i, a i ^ 2 := by
    simpa only [pow_two] using hdot v v
  have hww : w ⬝ᵥ w = ∑ i, b i ^ 2 := by
    simpa only [hz, pow_two] using hdot z z
  have hxw : x ⬝ᵥ w = ∑ i, a i * b i := by
    simpa only [hz] using hdot v z
  have hxL : x ⬝ᵥ (A *ᵥ x) = ∑ i, μ i * a i ^ 2 := by
    change WithLp.ofLp v ⬝ᵥ WithLp.ofLp (T v) = _
    rw [hdot]
    apply Finset.sum_congr rfl
    intro i _
    rw [show B.repr (T v) i = μ i * a i from hT.eigenvectorBasis_apply_self_apply _ v i]
    change a i * (μ i * a i) = μ i * a i ^ 2
    ring
  refine ⟨w, ?_, ?_, ?_⟩
  · have hw : ∑ i, b i • WithLp.ofLp (B i) = w := by
      simpa only [map_sum, map_smul, WithLp.coe_linearEquiv] using
        congrArg (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) (B.sum_repr_symm (WithLp.toLp 2 b))
    rw [← hw]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : μ i < lam
    · apply Submodule.smul_mem
      have hle : Module.End.eigenspace A.toLin' (μ i) ≤
          ⨆ (ν : ℝ) (_ : ν < lam), Module.End.eigenspace A.toLin' ν :=
        le_iSup_of_le (μ i) (le_iSup (fun _ : μ i < lam => Module.End.eigenspace A.toLin' (μ i)) hi)
      apply hle
      apply Module.End.mem_eigenspace_iff.mpr
      exact congrArg WithLp.ofLp (hT.apply_eigenvectorBasis _ i)
    · simp [b, hi]
  · rw [hxw, hww]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : μ i < lam <;> simp [b, hi, pow_two]
  · rw [hxx, hww, hxL, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : μ i < lam
    · simpa [b, hi] using (mul_nonneg (hμ i) (sq_nonneg (a i)))
    · simpa [b, hi] using (mul_le_mul_of_nonneg_right (le_of_not_gt hi) (sq_nonneg (a i)))

private lemma projection_bound (S : Finset (Fin n)) (w : Fin n → ℝ) {C δ : ℝ}
    (hn : 0 < (n : ℝ)) (hC : 0 ≤ C) (hS : (S.card : ℝ) ≤ δ * n)
    (hfour : (∑ i, w i ^ 4) / n ≤ C * ((∑ i, w i ^ 2) / n) ^ 2)
    (hproj : indicator S ⬝ᵥ w = w ⬝ᵥ w) :
    w ⬝ᵥ w ≤ Real.sqrt (C * δ) * S.card := by
  let q := ∑ i, w i ^ 2
  let r := ∑ i ∈ S, w i ^ 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqdot : w ⬝ᵥ w = q := by simp [dotProduct, q, pow_two]
  have hsum : ∑ i ∈ S, w i = q := by
    rw [← indicator_dotProduct, hproj, hqdot]
  have hq_sq : q ^ 2 ≤ S.card * r := by
    rw [← hsum]
    simpa [r] using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w
  have hsize := (div_le_iff₀ hn).mpr hS
  have hδ : 0 ≤ δ := le_trans (by positivity) hsize
  have hfour' : ∑ i, w i ^ 4 ≤ C * q ^ 2 / n := by
    calc
      ∑ i, w i ^ 4 ≤ C * (q / n) ^ 2 * n := (div_le_iff₀ hn).mp hfour
      _ = C * q ^ 2 / n := by field_simp
  have hcs : r ^ 2 ≤ S.card * ∑ i ∈ S, w i ^ 4 := by
    calc
      r ^ 2 ≤ S.card * ∑ i ∈ S, (w i ^ 2) ^ 2 := by
        simpa [r] using
          Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => w i ^ 2)
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => (pow_mul (w i) 2 2).symm
  have hquartic : ∑ i ∈ S, w i ^ 4 ≤ ∑ i, w i ^ 4 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by positivity)
  have hr : r ≤ Real.sqrt (C * δ) * q := by
    apply (sq_le_sq₀ (by dsimp [r]; positivity) (mul_nonneg (Real.sqrt_nonneg _) hq)).mp
    calc
      r ^ 2 ≤ S.card * ∑ i ∈ S, w i ^ 4 := hcs
      _ ≤ S.card * (C * q ^ 2 / n) :=
        mul_le_mul_of_nonneg_left (hquartic.trans hfour') (by positivity)
      _ = (S.card / n) * (C * q ^ 2) := by ring
      _ ≤ δ * (C * q ^ 2) := mul_le_mul_of_nonneg_right hsize (mul_nonneg hC (sq_nonneg q))
      _ = (Real.sqrt (C * δ) * q) ^ 2 := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hC hδ)]; ring
  rw [hqdot]
  rcases hq.eq_or_lt with heq | hpos
  · rw [← heq]
    positivity
  · apply le_of_mul_le_mul_right _ hpos
    calc
      q * q = q ^ 2 := (pow_two _).symm
      _ ≤ S.card * r := hq_sq
      _ ≤ S.card * (Real.sqrt (C * δ) * q) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (Real.sqrt (C * δ) * S.card) * q := by ring

end OMA.Mo199267Proof

open OMA.S_mo_199267 OMA.Mo199267Proof

theorem OMA.solution : type_of% @OMA.S_mo_199267.main := by
  intro n G _ d hd hreg lam C δ hlam _ hmoment S hSne hsize
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcard : (S.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hSpos : 0 < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
  have hn : 0 < (n : ℝ) := hSpos.trans_le hcard
  have hφ : 0 ≤ φ G d S := by
    unfold φ
    exact div_nonneg (by positivity)
      (mul_nonneg hdR.le (le_min hSpos.le (sub_nonneg.mpr hcard)))
  rcases hlam.eq_or_lt with hzero | hlampos
  · rwa [← hzero, zero_mul]
  have hlap := lap_eq_smul G hd hreg
  have hconst : (fun _ : Fin n => (1 : ℝ)) ∈ W G d lam := by
    have hle : Module.End.eigenspace (lap G d).toLin' 0 ≤ W G d lam := by
      unfold W
      exact le_iSup_of_le 0 (le_iSup
        (fun _ : 0 < lam => Module.End.eigenspace (lap G d).toLin' 0) hlampos)
    apply hle
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hlap, smul_mulVec,
      G.lapMatrix_mulVec_const_eq_zero, smul_zero, zero_smul]
  have hC : 1 ≤ C := by
    simpa [hn.ne'] using hmoment (fun _ => 1) hconst
  by_cases hfull : (S.card : ℝ) = n
  · have hδ : 1 ≤ δ := by
      simpa [hfull, hn.ne'] using (div_le_iff₀ hn).mpr hsize
    have hroot : 1 ≤ Real.sqrt (C * δ) := by
      apply Real.le_sqrt_of_sq_le
      calc
        (1 : ℝ) ^ 2 = 1 * 1 := pow_two _
        _ ≤ C * δ := mul_le_mul hC hδ (by norm_num) (by linarith)
    exact (mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hroot)).trans hφ
  have hA : (lap G d).PosSemidef := by
    rw [hlap]
    exact (G.posSemidef_lapMatrix ℝ).smul (inv_nonneg.mpr hdR.le)
  obtain ⟨w, hw, hproj, hspec⟩ := spectral_split hA (indicator S) lam
  have hwbound := projection_bound S w hn (by linarith) hsize (hmoment w hw) hproj
  have hself : indicator S ⬝ᵥ indicator S = (S.card : ℝ) := by
    rw [indicator_dotProduct]
    calc
      ∑ i ∈ S, indicator S i = ∑ _i ∈ S, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi => by simp [indicator, hi]
      _ = S.card := by simp
  have henergy : indicator S ⬝ᵥ (lap G d *ᵥ indicator S) = (cut G S : ℝ) / d := by
    rw [hlap, smul_mulVec, dotProduct_smul, indicator_energy]
    simp [div_eq_mul_inv, mul_comm, smul_eq_mul]
  rw [hself, henergy] at hspec
  calc
    lam * (1 - Real.sqrt (C * δ)) ≤ ((cut G S : ℝ) / d) / S.card := by
      apply (le_div_iff₀ hSpos).mpr
      calc
        lam * (1 - Real.sqrt (C * δ)) * S.card =
            lam * (S.card - Real.sqrt (C * δ) * S.card) := by ring
        _ ≤ lam * (S.card - w ⬝ᵥ w) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hwbound _) hlam
        _ ≤ _ := hspec
    _ = (cut G S : ℝ) / (d * S.card) := div_div _ _ _
    _ ≤ φ G d S := by
      unfold φ
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos hdR (lt_min hSpos (sub_pos.mpr (lt_of_le_of_ne hcard hfull))))
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hdR.le)
