import OMAStatements.S_mo_444249

open OMA.S_mo_444249
open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module

lemma second_deriv_nonpos {f f' : ℝ → ℝ} {s : ℝ} (h1 : ∀ t, HasDerivAt f (f' t) t)
    (h2 : HasDerivAt f' s 0) (hm : ∀ t, f t ≤ f 0) : f' 0 = 0 ∧ s ≤ 0 := by
  have hmax : IsLocalMax f 0 := Filter.Eventually.of_forall hm
  have h0 : f' 0 = 0 := hmax.hasDerivAt_eq_zero (h1 0)
  refine ⟨h0, ?_⟩
  by_contra hs
  push Not at hs
  have hd : deriv f = f' := funext fun t => (h1 t).deriv
  have hmin : IsLocalMin f 0 := by
    apply isLocalMin_of_deriv_deriv_pos
    · rw [hd, h2.deriv]; exact hs
    · rw [hd, h0]
    · exact (h1 0).continuousAt
  have he : f =ᶠ[nhds 0] fun _ => f 0 := by
    filter_upwards [hmin] with t ht
    exact le_antisymm (hm t) ht
  have h3 := he.deriv.deriv_eq
  rw [hd, h2.deriv] at h3
  simp at h3
  exact hs.ne' h3

lemma poly_nonneg {a b c d : ℝ} (h : ∀ t : ℝ, 0 ≤ a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4) :
    a = 0 ∧ 0 ≤ b := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4))
      (-(a + 2 * b * t + 3 * c * t ^ 2 + 4 * d * t ^ 3)) t := by
    intro t
    have := ((((hasDerivAt_id t).const_mul a).add ((hasDerivAt_pow 2 t).const_mul b)).add
      ((hasDerivAt_pow 3 t).const_mul c)).add ((hasDerivAt_pow 4 t).const_mul d)
    refine HasDerivAt.congr_deriv (this.neg) ?_
    push_cast
    ring
  have h2 : HasDerivAt (fun t : ℝ => -(a + 2 * b * t + 3 * c * t ^ 2 + 4 * d * t ^ 3))
      (-(2 * b)) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * b)).const_add a).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * c))).add
        ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 * d))
    refine HasDerivAt.congr_deriv (this.neg) ?_
    simp
  have := second_deriv_nonpos h1 h2 (fun t => by have := h t; simp; linarith)
  constructor
  · have := this.1; simp at this; exact this
  · linarith [this.2]

section core
variable {W F : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma line (w z : W) (t : ℝ) : HasDerivAt (fun t : ℝ => w + t • z) z t := by
  simpa using ((hasDerivAt_id t).smul_const z).const_add w

lemma normsq_line (w z : W) (t : ℝ) :
    ‖w + t • z‖ ^ 2 = ‖w‖ ^ 2 + 2 * t * ⟪w, z⟫ + t ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma q_line (w z : W) : HasDerivAt (fun t : ℝ => ‖w + t • z‖ ^ 2 + 4) (2 * ⟪w, z⟫) 0 := by
  have h : (fun t : ℝ => ‖w + t • z‖ ^ 2 + 4)
      = fun t : ℝ => (‖w‖ ^ 2 + (2 * ⟪w, z⟫) * t + ‖z‖ ^ 2 * t ^ 2) + 4 := by
    funext t; rw [normsq_line]; ring
  rw [h]
  have := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪w, z⟫)).const_add (‖w‖ ^ 2)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖z‖ ^ 2))).add_const 4
  refine HasDerivAt.congr_deriv (this) ?_
  simp

lemma lam_line (w z : W) : HasDerivAt (fun t : ℝ => 16 / (‖w + t • z‖ ^ 2 + 4) ^ 2)
    (-64 * ⟪w, z⟫ / (‖w‖ ^ 2 + 4) ^ 3) 0 := by
  have hq : (‖w‖ ^ 2 + 4 : ℝ) ≠ 0 := by positivity
  have h := (((q_line w z).pow 2).inv (by simpa using pow_ne_zero 2 hq)).const_mul 16
  refine HasDerivAt.congr_deriv (h) ?_
  simp
  field_simp
  ring

lemma lam2 (a b : ℝ) (hb : 0 ≤ b) :
    HasDerivAt (fun t : ℝ => a * t / (t ^ 2 * b + 4) ^ 3) (a / 64) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (t ^ 2 * b + 4) ^ 3) 0 0 := by
    have := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const b).add_const 4).pow 3
    refine HasDerivAt.congr_deriv (this) ?_
    simp
  have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul a).div h1 (by simp)
  refine HasDerivAt.congr_deriv (h2) ?_
  simp
  field_simp
  norm_num

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ F]

set_option maxHeartbeats 2000000 in
lemma core (G : W → F) (hG : ContDiff ℝ 3 G)
    (hiso : ∀ w u, ‖fderiv ℝ G w u‖ ^ 2 = 16 / (‖w‖ ^ 2 + 4) ^ 2 * ‖u‖ ^ 2)
    (c : F) (r : ℝ) (hr : r < 1) (h0 : ‖G 0 - c‖ ≤ r)
    (hmax : ∀ w, ‖G w - c‖ ≤ ‖G 0 - c‖) (hd : 1 ≤ finrank ℝ W) :
    2 * finrank ℝ W ≤ finrank ℝ F := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = fderiv ℝ G := ⟨_, rfl⟩
  have hP : ContDiff ℝ 2 P := by rw [hPdef]; exact hG.fderiv_right (by norm_num)
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = fderiv ℝ P := ⟨_, rfl⟩
  have hQ : ContDiff ℝ 1 Q := by rw [hQdef]; exact hP.fderiv_right (by norm_num)
  obtain ⟨R, hRdef⟩ : ∃ R, R = fderiv ℝ Q 0 := ⟨_, rfl⟩
  have dG : ∀ w, HasFDerivAt G (P w) w := fun w => by
    rw [hPdef]; exact (hG.differentiable (by norm_num) w).hasFDerivAt
  have dP : ∀ w, HasFDerivAt P (Q w) w := fun w => by
    rw [hQdef]; exact (hP.differentiable (by norm_num) w).hasFDerivAt
  have dQ : HasFDerivAt Q R 0 := by
    rw [hRdef]; exact (hQ.differentiable (by norm_num) 0).hasFDerivAt
  rw [← hPdef] at hiso
  have symQ : ∀ w z u, Q w z u = Q w u z := fun w z u => second_derivative_symmetric dG (dP w) z u
  have symR : ∀ z u, R z u = R u z := fun z u => second_derivative_symmetric dP dQ z u
  have pol : ∀ w u v, ⟪P w u, P w v⟫ = 16 / (‖w‖ ^ 2 + 4) ^ 2 * ⟪u, v⟫ := by
    intro w u v
    have h1 := hiso w (u + v)
    rw [map_add, norm_add_sq_real, norm_add_sq_real, hiso, hiso] at h1
    linarith
  -- derivatives along lines
  have lP : ∀ w z u, HasDerivAt (fun t : ℝ => P (w + t • z) u) (Q w z u) 0 := by
    intro w z u
    have h1 : HasFDerivAt P (Q w) (w + (0 : ℝ) • z) := by simpa using dP w
    have h2 := h1.comp_hasDerivAt (0 : ℝ) (line w z 0)
    simpa using h2.clm_apply (hasDerivAt_const (0 : ℝ) u)
  have lQ : ∀ z u v, HasDerivAt (fun t : ℝ => Q (t • z) u v) (R z u v) 0 := by
    intro z u v
    have h1 := (dQ.clm_apply (hasFDerivAt_const u 0)).clm_apply (hasFDerivAt_const v 0)
    have h2 := h1.comp_hasDerivAt_of_eq (0 : ℝ) (line (0 : W) z 0) (by simp)
    simpa [Function.comp_def] using h2
  have lP0 : ∀ z u, HasDerivAt (fun t : ℝ => P (t • z) u) (Q 0 z u) 0 := by
    intro z u; simpa using lP 0 z u
  have I : ∀ w z u v, ⟪P w u, Q w z v⟫ + ⟪Q w z u, P w v⟫
      = -64 * ⟪w, z⟫ / (‖w‖ ^ 2 + 4) ^ 3 * ⟪u, v⟫ := by
    intro w z u v
    have h1 := (lP w z u).inner ℝ (lP w z v)
    have h2 := (lam_line w z).mul_const ⟪u, v⟫
    have h3 : (fun t : ℝ => ⟪P (w + t • z) u, P (w + t • z) v⟫)
        = fun t : ℝ => 16 / (‖w + t • z‖ ^ 2 + 4) ^ 2 * ⟪u, v⟫ := funext fun t => pol _ _ _
    rw [h3] at h1
    have := h1.unique h2
    simpa using this
  have normal : ∀ u v z, ⟪Q 0 u v, P 0 z⟫ = 0 := by
    intro u v z
    have e1 := I 0 u v z
    have e2 := I 0 v u z
    have e3 := I 0 z u v
    simp only [inner_zero_left, mul_zero, zero_div, zero_mul] at e1 e2 e3
    rw [symQ 0 u z, real_inner_comm] at e1
    rw [symQ 0 v z, symQ 0 v u, real_inner_comm] at e2
    rw [real_inner_comm] at e3
    linarith
  have hfun : ∀ w u v, ⟪u, v⟫ = 0 →
      ⟪Q w u u, P w v⟫ = 32 * ⟪w, v⟫ / (‖w‖ ^ 2 + 4) ^ 3 * ‖u‖ ^ 2 := by
    intro w u v huv
    have e1 := I w u u v
    have e2 := I w v u u
    rw [huv, symQ w u v] at e1
    rw [real_inner_comm (P w u) (Q w v u), real_inner_self_eq_norm_sq] at e2
    rw [show 32 * ⟪w, v⟫ / (‖w‖ ^ 2 + 4) ^ 3 * ‖u‖ ^ 2
      = -(1 / 2) * (-64 * ⟪w, v⟫ / (‖w‖ ^ 2 + 4) ^ 3 * ‖u‖ ^ 2) by ring, ← e2]
    linarith
  have kfun : ∀ w u v, ⟪Q w v u, P w v⟫ = -32 * ⟪w, u⟫ / (‖w‖ ^ 2 + 4) ^ 3 * ‖v‖ ^ 2 := by
    intro w u v
    have e2 := I w u v v
    rw [real_inner_self_eq_norm_sq] at e2
    rw [show -32 * ⟪w, u⟫ / (‖w‖ ^ 2 + 4) ^ 3 * ‖v‖ ^ 2
      = (1 / 2) * (-64 * ⟪w, u⟫ / (‖w‖ ^ 2 + 4) ^ 3 * ‖v‖ ^ 2) by ring, ← e2, symQ w v u]
    linarith [real_inner_comm (P w v) (Q w u v)]
  have gauss : ∀ u v, ⟪u, v⟫ = 0 →
      ⟪Q 0 u u, Q 0 v v⟫ - ‖Q 0 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    intro u v huv
    have a1 := (lQ v u u).inner ℝ (lP0 v v)
    have a2 : (fun t : ℝ => ⟪Q (t • v) u u, P (t • v) v⟫)
        = fun t : ℝ => (32 * ‖v‖ ^ 2 * ‖u‖ ^ 2) * t / (t ^ 2 * ‖v‖ ^ 2 + 4) ^ 3 := by
      funext t
      rw [hfun _ _ _ huv, inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      simp; ring
    rw [a2] at a1
    have a3 := a1.unique (lam2 _ _ (by positivity))
    have b1 := (lQ u v u).inner ℝ (lP0 u v)
    have b2 : (fun t : ℝ => ⟪Q (t • u) v u, P (t • u) v⟫)
        = fun t : ℝ => (-32 * ‖v‖ ^ 2 * ‖u‖ ^ 2) * t / (t ^ 2 * ‖u‖ ^ 2 + 4) ^ 3 := by
      funext t
      rw [kfun, inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      simp; ring
    rw [b2] at b1
    have b3 := b1.unique (lam2 _ _ (by positivity))
    simp only [zero_smul] at a3 b3
    rw [symR u v, symQ 0 v u, real_inner_self_eq_norm_sq] at b3
    linarith
  have hiso0 : ∀ u, ‖P 0 u‖ ^ 2 = ‖u‖ ^ 2 := by
    intro u; rw [hiso]; norm_num
  have far : ∀ u, ⟪G 0 - c, Q 0 u u⟫ + ‖u‖ ^ 2 ≤ 0 := by
    intro u
    have g1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G (t • u) - c) (P (t • u) u) t := by
      intro t
      have h1 : HasFDerivAt G (P (t • u)) ((0 : W) + t • u) := by simpa using dG (t • u)
      have h2 := (h1.comp_hasDerivAt t (line (0 : W) u t)).sub_const c
      simpa [Function.comp_def] using h2
    have g2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ⟪G (t • u) - c, G (t • u) - c⟫)
        (2 * ⟪G (t • u) - c, P (t • u) u⟫) t := by
      intro t
      refine HasDerivAt.congr_deriv ((g1 t).inner ℝ (g1 t)) ?_
      have := real_inner_comm (G (t • u) - c) (P (t • u) u)
      linarith
    have g3 := ((g1 0).inner ℝ (lP0 u u)).const_mul 2
    have g4 := second_deriv_nonpos g2 g3 (fun t => by
      simp only [real_inner_self_eq_norm_sq, zero_smul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hmax _) 2)
    have := g4.2
    simp only [zero_smul, real_inner_self_eq_norm_sq, hiso0] at this
    linarith
  have big : ∀ u, ‖u‖ ^ 2 ≤ r * ‖Q 0 u u‖ := by
    intro u
    have h1 := far u
    have h2 := abs_le.1 (abs_real_inner_le_norm (G 0 - c) (Q 0 u u))
    have h3 := mul_le_mul_of_nonneg_right h0 (norm_nonneg (Q 0 u u))
    linarith [h2.1]
  -- Otsuki argument
  by_contra hcon
  push Not at hcon
  have : Nontrivial W := (Module.finrank_pos_iff (R := ℝ)).1 (by omega)
  have hcB : Continuous fun u : W => ‖Q 0 u u‖ :=
    (((Q 0).continuous).clm_apply continuous_id).norm
  obtain ⟨x, hx, hxm⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcB.continuousOn
  have hx1 : ‖x‖ = 1 := by simpa using hx
  have hmin : ∀ y, ‖Q 0 x x‖ * ‖y‖ ^ 2 ≤ ‖Q 0 y y‖ := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 : ‖y‖⁻¹ • y ∈ sphere (0 : W) 1 := by
      simp [norm_smul, hy'.ne']
    have h2 := hxm h1
    simp only [Set.mem_ofPred_eq, map_smul, smul_apply, norm_smul, norm_inv,
      norm_norm] at h2
    calc ‖Q 0 x x‖ * ‖y‖ ^ 2 ≤ (‖y‖⁻¹ * (‖y‖⁻¹ * ‖Q 0 y y‖)) * ‖y‖ ^ 2 := by gcongr
      _ = ‖Q 0 y y‖ := by field_simp
  -- kernel
  obtain ⟨y, hy0, hy⟩ : ∃ y : W, y ≠ 0 ∧ Q 0 x y = 0 := by
    let N : Submodule ℝ F := ((P 0 : W →ₗ[ℝ] F).range)ᗮ
    let T : W →ₗ[ℝ] N := (Q 0 x : W →ₗ[ℝ] F).codRestrict N (by
      intro v
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨z, rfl⟩
      rw [real_inner_comm]
      exact normal x v z)
    have hinj : Function.Injective (P 0 : W →ₗ[ℝ] F) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have h1 := hiso0 a
      have h2 : P 0 a = 0 := ha
      rw [h2] at h1
      simpa using h1.symm
    have hN := Submodule.finrank_add_finrank_orthogonal ((P 0 : W →ₗ[ℝ] F).range)
    rw [LinearMap.finrank_range_of_inj hinj] at hN
    have hT : ¬ Function.Injective T := by
      intro hT
      have h1 : finrank ℝ W ≤ finrank ℝ N := LinearMap.finrank_le_finrank_of_injective hT
      have h2 : finrank ℝ W + finrank ℝ N = finrank ℝ F := hN
      have h4 : finrank ℝ W + finrank ℝ W ≤ finrank ℝ F :=
        (Nat.add_le_add_left h1 _).trans h2.le
      omega
    rw [injective_iff_map_eq_zero] at hT
    push Not at hT
    obtain ⟨y, h1, h2⟩ := hT
    exact ⟨y, h2, congrArg Subtype.val h1⟩
  obtain ⟨α, hα⟩ : ∃ α, α = ⟪x, y⟫ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = y - α • x := ⟨_, rfl⟩
  have hxz : ⟪x, z⟫ = 0 := by
    rw [hz, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx1, ← hα]; ring
  have hBxz : Q 0 x z = -(α • Q 0 x x) := by
    rw [hz, map_sub, hy, map_smul, zero_sub]
  have hm1 : 1 ≤ r * ‖Q 0 x x‖ := by simpa [hx1] using big x
  have hm : 1 < ‖Q 0 x x‖ := by
    have h1 : 0 ≤ ‖Q 0 x x‖ := norm_nonneg _
    have h2 : 0 < ‖Q 0 x x‖ := by
      rcases h1.eq_or_lt with h | h
      · rw [← h] at hm1; linarith
      · exact h
    nlinarith
  have hpoly : ∀ t : ℝ, 0 ≤ (4 * ⟪Q 0 x x, Q 0 x z⟫) * t
      + (4 * ‖Q 0 x z‖ ^ 2 + 2 * ⟪Q 0 x x, Q 0 z z⟫ - 2 * ‖Q 0 x x‖ ^ 2 * ‖z‖ ^ 2) * t ^ 2
      + (4 * ⟪Q 0 x z, Q 0 z z⟫) * t ^ 3
      + (‖Q 0 z z‖ ^ 2 - ‖Q 0 x x‖ ^ 2 * ‖z‖ ^ 4) * t ^ 4 := by
    intro t
    have h1 := pow_le_pow_left₀ (by positivity) (hmin (x + t • z)) 2
    have h2 : Q 0 (x + t • z) (x + t • z) = Q 0 x x + ((2 * t) • Q 0 x z + t ^ 2 • Q 0 z z) := by
      simp only [map_add, map_smul, add_apply, smul_apply]
      rw [symQ 0 z x]
      module
    rw [h2, normsq_line, hxz, hx1, norm_add_sq_real, norm_add_sq_real, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right] at h1
    simp only [conj_trivial, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
    nlinarith [h1]
  obtain ⟨k1, k2⟩ := poly_nonneg hpoly
  rw [hBxz, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at k1
  have hα0 : α = 0 := by
    have : α * ‖Q 0 x x‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · have := pow_pos (zero_lt_one.trans hm) 2; linarith
  have hzy : z = y := by rw [hz, hα0]; simp
  have hB0 : Q 0 x z = 0 := by rw [hBxz, hα0]; simp
  have g := gauss x z hxz
  rw [hB0, hx1] at g
  rw [hB0] at k2
  simp only [norm_zero] at g k2
  have hzpos : 0 < ‖z‖ ^ 2 := by rw [hzy]; exact pow_pos (norm_pos_iff.2 hy0) 2
  have : 1 < ‖Q 0 x x‖ ^ 2 := one_lt_pow₀ hm two_ne_zero
  nlinarith
end core

section stereo
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma stereo_metric (v : E) (hv : ‖v‖ = 1) (w u : (ℝ ∙ v)ᗮ) :
    ‖fderiv ℝ (fun w : (ℝ ∙ v)ᗮ => stereoInvFunAux v (w : E)) w u‖ ^ 2
      = 16 / (‖w‖ ^ 2 + 4) ^ 2 * ‖u‖ ^ 2 := by
  have hdiff : Differentiable ℝ (fun w : (ℝ ∙ v)ᗮ => stereoInvFunAux v (w : E)) :=
    ((contDiff_stereoInvFunAux (m := 1) (v := v)).comp
      (ℝ ∙ v)ᗮ.subtypeL.contDiff).differentiable one_ne_zero
  have h1 : HasFDerivAt (fun w : (ℝ ∙ v)ᗮ => stereoInvFunAux v (w : E))
      (fderiv ℝ (fun w : (ℝ ∙ v)ᗮ => stereoInvFunAux v (w : E)) w) (w + (0 : ℝ) • u) := by
    simpa using (hdiff w).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) (line w u 0)
  have hq := q_line w u
  have hq0 : (‖w‖ ^ 2 + 4 : ℝ) ≠ 0 := by positivity
  have hl : HasDerivAt (fun t : ℝ => ((w + t • u : (ℝ ∙ v)ᗮ) : E)) (u : E) 0 := by
    simpa using line (w : E) (u : E) 0
  have h3 := (hq.inv (by simpa using hq0)).smul
    ((hl.const_smul (4 : ℝ)).add ((hq.sub_const 8).smul_const v))
  have h4 : (fun w : (ℝ ∙ v)ᗮ => stereoInvFunAux v (w : E)) ∘ (fun t : ℝ => w + t • u)
      = fun t : ℝ => (‖w + t • u‖ ^ 2 + 4)⁻¹ •
        ((4 : ℝ) • ((w + t • u : (ℝ ∙ v)ᗮ) : E) + (‖w + t • u‖ ^ 2 + 4 - 8) • v) := by
    funext t
    simp only [Function.comp_apply, stereoInvFunAux_apply, Submodule.coe_norm]
    congr 3
    ring
  rw [h4] at h2
  have h5 := h2.unique h3
  rw [h5]
  have hwv : ⟪(w : E), v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2
  have huv : ⟪(u : E), v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 u.2
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = ‖w‖ ^ 2 + 4 := ⟨_, rfl⟩
  have hin : ⟪w, u⟫ = ⟪(w : E), (u : E)⟫ := rfl
  have e : ∀ a b e : ℝ, ‖a • (w : E) + b • (u : E) + e • v‖ ^ 2
      = a ^ 2 * ‖w‖ ^ 2 + 2 * a * b * ⟪w, u⟫ + b ^ 2 * ‖u‖ ^ 2 + e ^ 2 := by
    intro a b e
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
    simp only [inner_smul_left, inner_smul_right, hwv, huv, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, hv, hin, conj_trivial, Submodule.coe_norm]
    ring
  have h6 := e (-(4 * (2 * ⟪w, u⟫)) / q ^ 2) (4 / q) (8 * (2 * ⟪w, u⟫) / q ^ 2)
  have h7 : ((‖w + (0 : ℝ) • u‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • (u : E) + (2 * ⟪w, u⟫) • v) +
      (-(2 * ⟪w, u⟫) / (‖w + (0 : ℝ) • u‖ ^ 2 + 4) ^ 2) •
        ((4 : ℝ) • ((w + (0 : ℝ) • u : (ℝ ∙ v)ᗮ) : E) + (‖w + (0 : ℝ) • u‖ ^ 2 + 4 - 8) • v))
      = (-(4 * (2 * ⟪w, u⟫)) / q ^ 2) • (w : E) + (4 / q) • (u : E)
        + (8 * (2 * ⟪w, u⟫) / q ^ 2) • v := by
    simp only [zero_smul, add_zero, ← hqd]
    rw [← hqd] at hq0
    match_scalars <;> field_simp <;> ring
  refine (congrArg (fun x => ‖x‖ ^ 2) h7).trans (h6.trans ?_)
  rw [← hqd] at hq0 ⊢
  have h8 : ‖w‖ ^ 2 = q - 4 := by rw [hqd]; ring
  rw [h8]
  field_simp
  ring
end stereo

lemma bound (d : ℕ) (hd : 1 ≤ d) (n : ℕ) (f : S d → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 3 f) (hi : IsRoundIsometric f)
    (hr : r < 1) (hb : ∀ p, f p ∈ closedBall c r) : 2 * d ≤ n := by
  have hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (d + 1))
  have hne : Nonempty (S d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨p, -, hp⟩ := (isCompact_univ : IsCompact (Set.univ : Set (S d))).exists_isMaxOn
    Set.univ_nonempty ((hf.continuous.sub continuous_const).norm : Continuous fun p => ‖f p - c‖).continuousOn
  have hp' : ∀ q, ‖f q - c‖ ≤ ‖f p - c‖ := fun q => hp (Set.mem_univ q)
  obtain ⟨v, hvd⟩ : ∃ v : EuclideanSpace ℝ (Fin (d + 1)), v = -(p : EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨_, rfl⟩
  have hv : ‖v‖ = 1 := by rw [hvd, norm_neg]; simpa using p.2
  let φ : (ℝ ∙ v)ᗮ → S d := stereoInvFun hv
  have hφ0 : φ 0 = p := by
    apply Subtype.ext
    show ((stereoInvFun hv 0 : S d) : EuclideanSpace ℝ (Fin (d + 1))) = p
    rw [stereoInvFun_apply, hvd]
    simp
  have hψ : ContDiff ℝ 3 (fun w : (ℝ ∙ v)ᗮ => stereoInvFunAux v (w : EuclideanSpace ℝ (Fin (d + 1)))) :=
    contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff
  have hφ : ContMDiff 𝓘(ℝ, (ℝ ∙ v)ᗮ) (𝓡 d) 3 φ :=
    ContMDiff.codRestrict_sphere (n := d) hψ.contMDiff (fun w => stereoInvFunAux_mem hv w.2)
  have hG : ContDiff ℝ 3 (f ∘ φ) := (hf.comp hφ).contDiff
  have hfr : finrank ℝ (ℝ ∙ v)ᗮ = d := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton (by intro h; rw [h] at hv; simp at hv)] at this
    simp at this
    omega
  have key : ∀ w u, ‖fderiv ℝ (f ∘ φ) w u‖ ^ 2 = 16 / (‖w‖ ^ 2 + 4) ^ 2 * ‖u‖ ^ 2 := by
    intro w u
    rw [← stereo_metric v hv w u]
    have h1 : mfderiv 𝓘(ℝ, (ℝ ∙ v)ᗮ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ φ) w
        = (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f (φ w)).comp
          (mfderiv 𝓘(ℝ, (ℝ ∙ v)ᗮ) (𝓡 d) φ w) :=
      mfderiv_comp w (hf.mdifferentiable (by norm_num) _) (hφ.mdifferentiable (by norm_num) _)
    have h2 : mfderiv 𝓘(ℝ, (ℝ ∙ v)ᗮ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (Subtype.val ∘ φ) w
        = (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
            (Subtype.val : S d → EuclideanSpace ℝ (Fin (d + 1))) (φ w)).comp
          (mfderiv 𝓘(ℝ, (ℝ ∙ v)ᗮ) (𝓡 d) φ w) :=
      mfderiv_comp w ((contMDiff_coe_sphere (m := 1)).mdifferentiable (by norm_num) _)
        (hφ.mdifferentiable (by norm_num) _)
    rw [mfderiv_eq_fderiv] at h1 h2
    have h3 := hi (φ w) (mfderiv 𝓘(ℝ, (ℝ ∙ v)ᗮ) (𝓡 d) φ w u)
    have h4 : fderiv ℝ (f ∘ φ) w u = (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f (φ w)
        (mfderiv 𝓘(ℝ, (ℝ ∙ v)ᗮ) (𝓡 d) φ w u) : EuclideanSpace ℝ (Fin n)) := by
      rw [h1]; rfl
    have h5 : fderiv ℝ (fun w : (ℝ ∙ v)ᗮ => stereoInvFunAux v (w : EuclideanSpace ℝ (Fin (d + 1)))) w u
        = (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
            (Subtype.val : S d → EuclideanSpace ℝ (Fin (d + 1))) (φ w)
        (mfderiv 𝓘(ℝ, (ℝ ∙ v)ᗮ) (𝓡 d) φ w u) : EuclideanSpace ℝ (Fin (d + 1))) :=
      congrArg (fun L => L u) h2
    rw [h4, h5]
    exact congrArg (fun x : ℝ => x ^ 2) h3
  have := core (f ∘ φ) hG key c r hr
    (by simpa [hφ0, dist_eq_norm] using hb p)
    (fun w => by simpa [hφ0] using hp' (φ w)) (by rw [hfr]; exact hd)
  rw [hfr] at this
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_444249.main := by
  intro d hd
  have hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (d + 1))
  refine ⟨fun n f c r => bound d hd n f c r, ?_, ?_⟩
  · intro n h
    obtain ⟨f, h1, h2, -, h4⟩ := h (ball 0 (1 / 2)) isOpen_ball ⟨0, by simp⟩
    exact bound d hd n f 0 (1 / 2) (h1.of_le (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))) h2 (by norm_num)
      fun p => ball_subset_closedBall (h4 ⟨p, rfl⟩)
  · exact ⟨Subtype.val, contMDiff_coe_sphere, fun p v => rfl, fun p => sphere_subset_closedBall p.2⟩
