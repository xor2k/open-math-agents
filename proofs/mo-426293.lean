import OMAStatements.S_mo_426293
import Mathlib.Tactic.Linarith

namespace OMA.Mo426293

open OMA.S_mo_426293

variable {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
variable (H : HypercomplexSpace F V)

private lemma ji (u : V) : H.J (H.I u) = -H.K u := by
  calc
    H.J (H.I u) = H.J (H.J (H.K u)) := by rw [H.JK_eq_I]
    _ = -H.K u := H.J_sq _

private lemma kj (u : V) : H.K (H.J u) = -H.I u := by
  calc
    H.K (H.J u) = H.K (H.K (H.I u)) := by rw [H.KI_eq_J]
    _ = -H.I u := H.K_sq _

private lemma ik (u : V) : H.I (H.K u) = -H.J u := by
  calc
    H.I (H.K u) = H.I (H.I (H.J u)) := by rw [H.IJ_eq_K]
    _ = -H.J u := H.I_sq _

variable [LinearOrder F] [IsOrderedRing F]
variable (g : PosDefForm F V)

private lemma eval_neg_left (u v : V) : g.eval (-u) v = -g.eval u v := by
  rw [← neg_one_smul F u, g.smul_left, neg_one_mul]

private lemma eval_neg_right (u v : V) : g.eval u (-v) = -g.eval u v := by
  rw [g.symm, eval_neg_left, g.symm]

private lemma eval_nonneg (v : V) : 0 ≤ g.eval v v := by
  by_cases hv : v = 0
  · subst v
    have h0 := g.smul_left 0 (0 : V) (0 : V)
    simpa using h0.ge
  · exact le_of_lt (g.pos_def v hv)

private lemma avg_symm (u v : V) : quatAvg H g u v = quatAvg H g v u := by
  unfold quatAvg
  rw [g.symm u v, g.symm (H.I u) (H.I v), g.symm (H.J u) (H.J v),
    g.symm (H.K u) (H.K v)]

private lemma avg_pos (v : V) (hv : v ≠ 0) : 0 < quatAvg H g v v := by
  unfold quatAvg
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (g.pos_def v hv) (eval_nonneg g (H.I v)))
      (eval_nonneg g (H.J v)))
    (eval_nonneg g (H.K v))

private lemma avg_neg_left (u v : V) : quatAvg H g (-u) v = -quatAvg H g u v := by
  have i_neg : H.I (-u) = -H.I u := by
    rw [← neg_one_smul F u, H.I_smul, neg_one_smul]
  have j_neg : H.J (-u) = -H.J u := by
    rw [← neg_one_smul F u, H.J_smul, neg_one_smul]
  have k_neg : H.K (-u) = -H.K u := by
    rw [← neg_one_smul F u, H.K_smul, neg_one_smul]
  simp only [quatAvg, i_neg, j_neg, k_neg, eval_neg_left]
  ring

private lemma avg_neg_right (u v : V) : quatAvg H g u (-v) = -quatAvg H g u v := by
  rw [avg_symm, avg_neg_left, avg_symm]

private lemma avg_i (u v : V) : quatAvg H g (H.I u) (H.I v) = quatAvg H g u v := by
  simp only [quatAvg, H.I_sq, ji, H.KI_eq_J, eval_neg_left, eval_neg_right, neg_neg]
  ring

private lemma avg_j (u v : V) : quatAvg H g (H.J u) (H.J v) = quatAvg H g u v := by
  simp only [quatAvg, H.IJ_eq_K, H.J_sq, kj, eval_neg_left, eval_neg_right, neg_neg]
  ring

private lemma avg_k (u v : V) : quatAvg H g (H.K u) (H.K v) = quatAvg H g u v := by
  simp only [quatAvg, ik, H.JK_eq_I, H.K_sq, eval_neg_left, eval_neg_right, neg_neg]
  ring

private lemma avg_skew (A : V → V) (sq : ∀ u, A (A u) = -u)
    (inv : ∀ u v, quatAvg H g (A u) (A v) = quatAvg H g u v) (u v : V) :
    quatAvg H g (A u) v = -quatAvg H g (A v) u := by
  calc
    quatAvg H g (A u) v = quatAvg H g (A (A u)) (A v) := (inv (A u) v).symm
    _ = -quatAvg H g (A v) u := by
      rw [sq, avg_neg_left, avg_symm H g u (A v)]

private def integerHypercomplex : HypercomplexSpace ℤ (ℤ × ℤ × ℤ × ℤ) where
  I x := (-x.2.1, x.1, -x.2.2.2, x.2.2.1)
  J x := (-x.2.2.1, x.2.2.2, x.1, -x.2.1)
  K x := (-x.2.2.2, -x.2.2.1, x.2.1, x.1)
  I_add u v := by ext <;> simp [add_comm]
  J_add u v := by ext <;> simp [add_comm]
  K_add u v := by ext <;> simp [add_comm]
  I_smul a v := by ext <;> simp
  J_smul a v := by ext <;> simp
  K_smul a v := by ext <;> simp
  I_sq v := by ext <;> simp
  J_sq v := by ext <;> simp
  K_sq v := by ext <;> simp
  IJ_eq_K v := by ext <;> simp
  JK_eq_I v := by ext <;> simp
  KI_eq_J v := by ext <;> simp

private def integerDot : PosDefForm ℤ (ℤ × ℤ × ℤ × ℤ) where
  eval u v := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2
  symm u v := by ring
  add_left u₁ u₂ v := by simp; ring
  smul_left a u v := by simp; ring
  pos_def v hv := by
    rcases v with ⟨a, b, c, d⟩
    have ha₀ := mul_self_nonneg a
    have hb₀ := mul_self_nonneg b
    have hc₀ := mul_self_nonneg c
    have hd₀ := mul_self_nonneg d
    by_contra hle
    have ha : a * a = 0 := by linarith
    have hb : b * b = 0 := by linarith
    have hc : c * c = 0 := by linarith
    have hd : d * d = 0 := by linarith
    simp only [mul_self_eq_zero] at ha hb hc hd
    exact hv (by simp [ha, hb, hc, hd])

end OMA.Mo426293

open OMA.S_mo_426293 OMA.Mo426293 in
theorem OMA.solution : type_of% @OMA.S_mo_426293.main := by
  refine ⟨?_, ?_, ⟨integerHypercomplex, integerDot⟩⟩
  · intro F V _ _ _ _ _ H g
    refine ⟨avg_symm H g, avg_pos H g, ?_, ?_, ?_, ?_⟩
    · intro u v
      exact ⟨avg_i H g u v, avg_j H g u v, avg_k H g u v⟩
    · intro u v
      exact ⟨avg_skew H g H.I H.I_sq (avg_i H g) u v,
        avg_skew H g H.J H.J_sq (avg_j H g) u v,
        avg_skew H g H.K H.K_sq (avg_k H g) u v⟩
    · intro u v
      unfold omegaJ omegaK
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ji, avg_neg_left]
      · rw [H.KI_eq_J]
      · calc
          quatAvg H g (H.J u) (H.I v) =
              quatAvg H g (H.I (H.J u)) (H.I (H.I v)) :=
            (avg_i H g (H.J u) (H.I v)).symm
          _ = -quatAvg H g (H.K u) v := by
            rw [H.IJ_eq_K, H.I_sq, avg_neg_right]
      · calc
          quatAvg H g (H.K u) (H.I v) =
              quatAvg H g (H.I (H.K u)) (H.I (H.I v)) :=
            (avg_i H g (H.K u) (H.I v)).symm
          _ = quatAvg H g (H.J u) v := by
            rw [ik, H.I_sq, avg_neg_left, avg_neg_right, neg_neg]
    · intro u hu
      unfold omegaJ
      rw [avg_j]
      exact avg_pos H g u hu
  · intro H _ c₀ n
    have hsum : detDeg (dualBundle (twistorNormal n)) = -(2 * (n : ℤ)) := by
      simp [detDeg, dualBundle, twistorNormal]
    have h₂ : (twistorCanonicalClass c₀ n).2 = -(2 * (n : ℤ)) - 2 := by
      simp [twistorCanonicalClass, twistorPullback, hsum, sub_eq_add_neg]
    refine ⟨h₂, ?_, ?_⟩
    · intro h₀
      have h₂₀ : (twistorCanonicalClass c₀ n).2 = 0 := by rw [h₀]; rfl
      linarith [Int.natCast_nonneg n]
    · simp [twistorCanonicalClass, twistorPullback, hsum, sub_eq_add_neg]
