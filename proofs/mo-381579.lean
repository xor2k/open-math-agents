import OMAStatements.S_mo_381579

open Matrix
open scoped InnerProductSpace

-- A zero residual allows any unit vector in the remaining orthogonal complement.
private lemma extendOrthonormal {n k : ℕ} (hk : k < n)
    {u : Fin k → EuclideanSpace ℝ (Fin n)} (hu : Orthonormal ℝ u)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y ∈ (Submodule.span ℝ (Set.range u))ᗮ,
      Orthonormal ℝ (Fin.snoc u y) ∧ x ∈ Submodule.span ℝ (Set.range (Fin.snoc u y)) := by
  let K := Submodule.span ℝ (Set.range u)
  have hK : K ≠ ⊤ := by
    have hdim : Module.finrank ℝ K = k := by
      simpa [K] using finrank_span_eq_card hu.linearIndependent
    intro h
    rw [h, finrank_top, finrank_euclideanSpace_fin] at hdim
    exact hk.ne hdim.symm
  obtain ⟨p, hp, w, hw, hx⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) x
  obtain ⟨z, hz, hz₀, hwz⟩ :
      ∃ z ∈ Kᗮ, z ≠ 0 ∧ w ∈ Submodule.span ℝ ({z} : Set _) := by
    by_cases hw₀ : w = 0
    · obtain ⟨z, hz, hz₀⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (mt K.orthogonal_eq_bot_iff.mp hK)
      exact ⟨z, hz, hz₀, by simp [hw₀]⟩
    · exact ⟨w, hw, hw₀, Submodule.mem_span_singleton_self w⟩
  let y := (‖z‖⁻¹ : ℝ) • z
  have hy : y ∈ Kᗮ := Kᗮ.smul_mem _ hz
  have hy₁ : ‖y‖ = 1 := norm_smul_inv_norm hz₀
  refine ⟨y, hy, ?_, ?_⟩
  · have huy (i : Fin k) : ⟪u i, y⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span ⟨i, rfl⟩ : u i ∈ K) hy
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa only [Fin.snoc_last] using hy₁
      · simpa only [Fin.snoc_castSucc] using hu.norm_eq_one i
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · refine Fin.lastCases (fun h => (h rfl).elim) (fun j _ => ?_) j
        simpa only [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm y (u j)] using huy j
      · refine Fin.lastCases (fun _ => ?_) (fun j hij => ?_) j
        · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using huy i
        · simpa only [Fin.snoc_castSucc] using hu.inner_eq_zero (fun h => hij (congrArg _ h))
  · let L := Submodule.span ℝ (Set.range (Fin.snoc u y))
    have hKL : K ≤ L := Submodule.span_mono (by rw [Fin.range_snoc]; exact Set.subset_insert _ _)
    have hyL : y ∈ L := Submodule.subset_span ⟨Fin.last k, Fin.snoc_last _ _⟩
    have hzL : z ∈ L := by
      have h := L.smul_mem ‖z‖ hyL
      rwa [show ‖z‖ • y = z from smul_inv_smul₀ (norm_ne_zero_iff.mpr hz₀) _] at h
    have hwL : w ∈ L := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzL)) hwz
    rw [hx]
    exact L.add_mem (hKL hp) hwL

-- Each processed column lies in the span of the vectors chosen so far.
private lemma orthonormalPrefix {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (hk : k ≤ n) :
    ∃ u : Fin k → EuclideanSpace ℝ (Fin n), Orthonormal ℝ u ∧
      (∀ j : Fin n, j.val < k → v j ∈ Submodule.span ℝ (Set.range u)) ∧
      (∀ (i : Fin k) (j : Fin n), j.val < i.val → ⟪u i, v j⟫_ℝ = 0) := by
  induction k with
  | zero =>
      refine ⟨Fin.elim0, Orthonormal.of_isEmpty _, fun _ h => (Nat.not_lt_zero _ h).elim, ?_⟩
      intro i
      exact i.elim0
  | succ k ih =>
      have hklt : k < n := hk
      obtain ⟨u, hu, hspan, htri⟩ := ih hklt.le
      let j₀ : Fin n := ⟨k, hklt⟩
      obtain ⟨y, hy, huy, hj₀⟩ := extendOrthonormal hklt hu (v j₀)
      refine ⟨Fin.snoc u y, huy, ?_, ?_⟩
      · intro j hj
        by_cases hjk : j.val < k
        · exact Submodule.span_mono (by rw [Fin.range_snoc]; exact Set.subset_insert _ _)
            (hspan j hjk)
        · have hj_eq : j = j₀ := Fin.ext (by change j.val = k; omega)
          simpa only [hj_eq] using hj₀
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · intro j hj
          rw [Fin.snoc_last]
          exact Submodule.inner_left_of_mem_orthogonal (hspan j hj) hy
        · intro j hj
          rw [Fin.snoc_castSucc]
          exact htri i j hj

theorem OMA.solution : type_of% @OMA.S_mo_381579.main := by
  intro n A σ
  let B := A * σ.permMatrix ℝ
  let v (j : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => B i j)
  obtain ⟨u, hu, _, htri⟩ := orthonormalPrefix v n le_rfl
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => u j i)
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, Q, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, mul_comm] using (orthonormal_iff_ite.mp hu i j)
  refine ⟨Q, Qᵀ * B, hQ, ?_, ?_⟩
  · intro i j hij
    simpa [Matrix.mul_apply, Q, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      mul_comm] using htri i j hij
  · change B = Q * (Qᵀ * B)
    rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hQ, Matrix.one_mul]
