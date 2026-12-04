import OMAStatements.S_mo_244054
open OMA.S_mo_244054
open Matrix

lemma mo244054_edges (p : Fin 3 → Plane) (w : Plane) (i : Fin 2) :
    (edges p *ᵥ w) i = p i.succ ⬝ᵥ w - p 0 ⬝ᵥ w := by
  simp [mulVec, edges, dotProduct, sub_mul, Finset.sum_sub_distrib]

lemma mo244054_cancel (J : Matrix (Fin 2) (Fin 2) ℝ) (hJ : J.det ≠ 0) (w : Plane) :
    J⁻¹ *ᵥ (J *ᵥ w) = w := by
  have hd : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec]

lemma mo244054_cancel_rev (J : Matrix (Fin 2) (Fin 2) ℝ) (hJ : J.det ≠ 0) (w : Plane) :
    J *ᵥ (J⁻¹ *ᵥ w) = w := by
  have hd : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec]

lemma mo244054_dot {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℝ) (u : ι → ℝ) :
    u ⬝ᵥ ((Bᵀ * B) *ᵥ u) = (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma mo244054_zero {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hx : x ⬝ᵥ x = 0) : x = 0 := by
  classical
  funext i
  have hi : x i * x i ≤ ∑ j, x j * x j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  change (∑ j, x j * x j) = 0 at hx
  rw [hx] at hi
  exact mul_self_eq_zero.mp (le_antisymm hi (mul_self_nonneg _))

theorem OMA.solution : type_of% @OMA.S_mo_244054.main := by
  constructor
  · intro p hp d ν _ _ flux
    constructor
    · rintro ⟨c, w, hw, hf⟩
      have h : edges p *ᵥ w = differences d := by
        funext i
        rw [mo244054_edges]
        change _ = d i.succ - d 0
        linarith [hw i.succ, hw 0]
      rw [← h, mo244054_cancel _ hp]
      exact hf
    · intro hf
      let w := (edges p)⁻¹ *ᵥ differences d
      have h : edges p *ᵥ w = differences d := mo244054_cancel_rev _ hp _
      refine ⟨d 0 - p 0 ⬝ᵥ w, w, ?_, hf⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · ring
      · have hj := congrFun h j
        rw [mo244054_edges] at hj
        change _ = d j.succ - d 0 at hj
        linarith
  · intro n m p v hp hc D hD
    classical
    let B := LinearMap.toMatrix' (weightedGradient p v D)
    change ∀ rhs : Free D → ℝ, ∃! u : Free D → ℝ, (Bᵀ * B) *ᵥ u = rhs
    have hker : ∀ u : Free D → ℝ, (Bᵀ * B) *ᵥ u = 0 → u = 0 := by
      intro u hu
      have hdot := mo244054_dot B u
      rw [hu, dotProduct_zero] at hdot
      have hB := mo244054_zero (B *ᵥ u) hdot.symm
      change LinearMap.toMatrix' (weightedGradient p v D) *ᵥ u = 0 at hB
      rw [LinearMap.toMatrix'_mulVec] at hB
      let U : Fin n → ℝ := fun a => valueAt D a u
      have flat (t : Fin m) (i : Fin 3) : U (v t i) = U (v t 0) := by
        let J := edges (p ∘ v t)
        let δ : Plane := fun j => U (v t j.succ) - U (v t 0)
        have hJ : J.det ≠ 0 := hp t
        have hpos : 0 < Real.sqrt (|J.det| / 2) :=
          Real.sqrt_pos.2 (div_pos (abs_pos.2 hJ) (by norm_num))
        have hz : J⁻¹ *ᵥ δ = 0 := by
          funext j
          have hj := congrFun hB (t, j)
          have hmul : Real.sqrt (|J.det| / 2) * (J⁻¹ *ᵥ δ) j = 0 := by
            simpa [weightedGradient, J, δ, U, LinearMap.sub_apply] using hj
          exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
        have hd : δ = 0 := by
          rw [← mo244054_cancel_rev J hJ δ, hz, mulVec_zero]
        refine Fin.cases rfl (fun j => ?_) i
        exact sub_eq_zero.mp (congrFun hd j)
      have step {a b : Fin n} (hab : adjacent v a b) : U a = U b := by
        obtain ⟨t, i, j, rfl, rfl⟩ := hab
        exact (flat t i).trans (flat t j).symm
      obtain ⟨a, ha⟩ := hD
      have ha0 : U a = 0 := by
        simp [U, valueAt, ha]
      have hall (b : Fin n) : U a = U b := by
        induction hc a b with
        | refl => rfl
        | tail _ hab ih => exact ih.trans (step hab)
      funext i
      simpa [U, valueAt, i.property] using (hall i.val).symm.trans ha0
    let L := (Bᵀ * B).mulVecLin
    have hL : Function.Injective L := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply hker
      change L (x - y) = 0
      rw [map_sub, hxy, sub_self]
    intro rhs
    obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hL rhs
    exact ⟨u, hu, fun y hy => hL (hy.trans hu.symm)⟩
