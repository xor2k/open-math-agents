import OMAStatements.S_mo_59284
import Mathlib

namespace OMA_Helpers

lemma pow_ne {K : Type} [Field K] (s : K →+* K) {m : ℕ} (x : Matrix (Fin m) (Fin m) K)
    (hx : x.map s = x) (k : ℕ) : ∀ (v : Fin m → K) (c : K), v ≠ 0 → c ≠ 0 →
    x.mulVec v = c • (fun i => s (v i)) → (x ^ k).mulVec v ≠ 0 := by
  induction k with
  | zero => intro v c hv _ _; simpa using hv
  | succ k ih =>
    intro v c hv hc h
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]
    refine smul_ne_zero hc (ih _ (s c) ?_ ?_ ?_)
    · intro h0
      apply hv
      funext i
      have := congrFun h0 i
      simpa using this
    · simpa using hc
    · funext i
      have h1 := congrArg s (congrFun h i)
      have h2 : ∀ a b, s (x a b) = x a b := fun a b => congrFun (congrFun hx a) b
      simpa [Matrix.mulVec, dotProduct, map_sum, h2] using h1

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_59284.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ s n x g hx hnil hg
    have hgs : IsUnit (g.map s).det := by
      have : (g.map s).det = s g.det := (RingHom.map_det s g).symm
      rw [this]
      exact hg.map s
    have hcol : ∀ i, ((g.map s)⁻¹ * x * g) i 0
        = ((g.map s)⁻¹).mulVec (x.mulVec (fun i => g i 0)) i := by
      intro i
      rw [Matrix.mulVec_mulVec]
      rfl
    constructor
    · intro h
      by_contra hne
      set v : Fin (n+1) → K := fun i => g i 0 with hv
      set w := ((g.map s)⁻¹).mulVec (x.mulVec v) with hw
      have hxw : x.mulVec v = (g.map s).mulVec w := by
        rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hgs, Matrix.one_mulVec]
      have hxv : x.mulVec v = w 0 • (fun i => s (v i)) := by
        rw [hxw]
        funext i
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
        · simp [hv, mul_comm]
        · intro j _ hj
          rw [← hcol j, h j hj, mul_zero]
        · simp
      have hc : w 0 ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hxv
        exact hne hxv
      have hv0 : v ≠ 0 := by
        intro h0
        exact hne (by rw [h0, Matrix.mulVec_zero])
      obtain ⟨k, hk⟩ := hnil
      exact OMA_Helpers.pow_ne s x hx k v (w 0) hv0 hc hxv (by rw [hk, Matrix.zero_mulVec])
    · intro h i _
      rw [hcol, h, Matrix.mulVec_zero]
      rfl
  · intro R _ q t
    simp [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, pow_succ]
  · intro R _ _ q t
    simp [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
