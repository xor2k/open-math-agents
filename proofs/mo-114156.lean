import OMAStatements.S_mo_114156
import Mathlib

/-!
Essentiality of the pullback (Gleason style argument). Given an odd g with norm attained
at x0 and a small eps, the set U where g is eps-close to g x0 is disjoint from its image
under rho; irreducibility of p gives an open V in K with preimage inside U, and V is
disjoint from sigma V. An Urysohn function phi supported in V with phi k0 = 1 gives the
odd function psi = g x0 (phi - phi o sigma) of norm at least the norm of g, and
2 psi o p - g has norm at most norm g + eps. Hence norm (r g) is at least norm g - eps.
Projectivity of X is not used.
-/

namespace OMA.P_mo_114156

open OMA.S_mo_114156

universe u v w z

section Ess
variable {𝕜 : Type w} [RCLike 𝕜] {X : Type u} {K : Type v}
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace X] [T2Space X]
    [CompactSpace K] [T2Space K]

omit [T2Space X] in
lemma odd_norm_le_of_pointwise {ρ : C(X, X)} (g : odd 𝕜 ρ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖(g : C(X, 𝕜)) x‖ ≤ C) : ‖g‖ ≤ C := by
  rw [Submodule.coe_norm]
  exact (ContinuousMap.norm_le _ hC).mpr h

lemma key (p : C(X, K)) (σ : C(K, K)) (ρ : C(X, X))
    (hirr : ∀ F : Set X, IsClosed F → p '' F = Set.univ → F = Set.univ)
    (hsurj : Function.Surjective p)
    (hσ : Function.Involutive σ)
    (h : ∀ x, p (ρ x) = σ (p x))
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (r : odd 𝕜 ρ →L[𝕜] Z)
    (hr : ‖r‖ ≤ 1) (hI : ∀ f : odd 𝕜 σ, ‖r (pullback 𝕜 p σ ρ h f)‖ = ‖f‖)
    (g : odd 𝕜 ρ) (x0 : X) (hx0 : ∀ x, ‖(g : C(X, 𝕜)) x‖ ≤ ‖(g : C(X, 𝕜)) x0‖)
    (ε : ℝ) (hε : 0 < ε) (hεM : ε < ‖(g : C(X, 𝕜)) x0‖) :
    ‖(g : C(X, 𝕜)) x0‖ - ε ≤ ‖r g‖ := by
  set c := (g : C(X, 𝕜)) x0 with hc
  set M := ‖c‖ with hM
  have godd : ∀ x, (g : C(X, 𝕜)) (ρ x) = - (g : C(X, 𝕜)) x := g.property
  set U : Set X := {x | ‖(g : C(X, 𝕜)) x - c‖ < ε} with hU
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hdisj : ∀ x, x ∈ U → ρ x ∉ U := by
    intro x hx hρx
    simp only [hU, Set.mem_ofPred_eq, godd] at hx hρx
    have : ‖(2:𝕜) * c‖ < 2 * ε := by
      have e : (2:𝕜) * c = -(((g : C(X, 𝕜)) x - c) + (-(g : C(X, 𝕜)) x - c)) := by ring
      rw [e, norm_neg]
      calc _ ≤ ‖(g : C(X, 𝕜)) x - c‖ + ‖-(g : C(X, 𝕜)) x - c‖ := norm_add_le _ _
        _ < ε + ε := add_lt_add hx hρx
        _ = 2 * ε := by ring
    rw [norm_mul, RCLike.norm_two] at this
    linarith
  set F : Set K := p '' Uᶜ with hF
  have hFc : IsClosed F := (hUo.isClosed_compl.isCompact.image p.continuous).isClosed
  have hx0U : x0 ∈ U := by
    show ‖c - c‖ < ε
    simpa using hε
  have hFne : F ≠ Set.univ := by
    intro hFu
    have := hirr _ hUo.isClosed_compl hFu
    have h2 : x0 ∈ Uᶜ := by rw [this]; trivial
    exact h2 hx0U
  obtain ⟨k0, hk0⟩ := (Set.ne_univ_iff_exists_notMem F).mp hFne
  have hVU : ∀ x, p x ∉ F → x ∈ U := by
    intro x hx
    by_contra hxU
    exact hx ⟨x, hxU, rfl⟩
  have hVσ : ∀ y, y ∉ F → σ y ∈ F := by
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    by_contra hσy
    rw [← h] at hσy
    exact hdisj x (hVU x hy) (hVU _ hσy)
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed (s := F) (t := {k0})
    hFc isClosed_singleton (Set.disjoint_singleton_right.mpr hk0)
  have hφF : ∀ y, y ∈ F → φ y = 0 := fun y hy ↦ hφ0 hy
  have hφk : φ k0 = 1 := hφ1 rfl
  let ψ0 : C(K, 𝕜) := ⟨fun y ↦ c * ((φ y : 𝕜) - (φ (σ y) : 𝕜)), by
    have h1 : Continuous fun y ↦ (φ y : 𝕜) := RCLike.continuous_ofReal.comp φ.continuous
    have h2 : Continuous fun y ↦ (φ (σ y) : 𝕜) :=
      RCLike.continuous_ofReal.comp (φ.continuous.comp σ.continuous)
    exact continuous_const.mul (h1.sub h2)⟩
  have hψ0 : ∀ y, ψ0 y = c * ((φ y : 𝕜) - (φ (σ y) : 𝕜)) := fun y ↦ rfl
  have hψodd : ψ0 ∈ odd 𝕜 σ := by
    intro y
    rw [hψ0, hψ0, hσ y]
    ring
  let ψ : odd 𝕜 σ := ⟨ψ0, hψodd⟩
  have hψn : M ≤ ‖ψ‖ := by
    rw [Submodule.coe_norm]
    have := ContinuousMap.norm_coe_le_norm ψ0 k0
    rw [hψ0, hφk, hφF _ (hVσ k0 hk0)] at this
    simpa [hM] using this
  set G := pullback 𝕜 p σ ρ h ψ with hG
  have hGx : ∀ x, (G : C(X, 𝕜)) x = ψ0 (p x) := fun x ↦ rfl
  set D : odd 𝕜 ρ := (2:𝕜) • G - g with hD
  have hDx : ∀ x, (D : C(X, 𝕜)) x = 2 * ψ0 (p x) - (g : C(X, 𝕜)) x := by
    intro x
    simp [hD, hGx]
  have hφb : ∀ y, ‖(2:𝕜) * (φ y : 𝕜) - 1‖ ≤ 1 := by
    intro y
    have e : (2:𝕜) * (φ y : 𝕜) - 1 = ((2 * φ y - 1 : ℝ) : 𝕜) := by push_cast; ring
    rw [e, RCLike.norm_ofReal, abs_le]
    have := hφI y
    constructor <;> linarith [this.1, this.2]
  have case1 : ∀ x, p x ∉ F → ‖(D : C(X, 𝕜)) x‖ ≤ M + ε := by
    intro x hx
    rw [hDx, hψ0, hφF _ (hVσ _ hx)]
    have e : 2 * (c * ((φ (p x) : 𝕜) - ((0:ℝ) : 𝕜))) - (g : C(X, 𝕜)) x =
        c * (2 * (φ (p x) : 𝕜) - 1) - ((g : C(X, 𝕜)) x - c) := by push_cast; ring
    rw [e]
    have hxU := hVU x hx
    simp only [hU, Set.mem_ofPred_eq] at hxU
    calc _ ≤ ‖c * (2 * (φ (p x) : 𝕜) - 1)‖ + ‖(g : C(X, 𝕜)) x - c‖ := norm_sub_le _ _
      _ ≤ M * 1 + ε := by
        rw [norm_mul]
        gcongr
        · exact hφb _
      _ = M + ε := by ring
  have hDodd : ∀ x, (D : C(X, 𝕜)) (ρ x) = - (D : C(X, 𝕜)) x := D.property
  have hDb : ∀ x, ‖(D : C(X, 𝕜)) x‖ ≤ M + ε := by
    intro x
    by_cases h1 : p x ∈ F
    · by_cases h2 : σ (p x) ∈ F
      · rw [hDx, hψ0, hφF _ h1, hφF _ h2]
        simp only [RCLike.ofReal_zero, sub_zero, mul_zero, zero_sub, norm_neg]
        linarith [hx0 x]
      · have h3 : p (ρ x) ∉ F := by rw [h]; exact h2
        have := case1 _ h3
        rwa [hDodd, norm_neg] at this
    · exact case1 x h1
  have hDn : ‖D‖ ≤ M + ε := odd_norm_le_of_pointwise D (by positivity) hDb
  have hrD : ‖r D‖ ≤ M + ε := by
    calc ‖r D‖ ≤ ‖r‖ * ‖D‖ := r.le_opNorm D
      _ ≤ 1 * (M + ε) := by gcongr
      _ = M + ε := one_mul _
  have hrG : ‖r ((2:𝕜) • G)‖ = 2 * ‖ψ‖ := by
    rw [map_smul, norm_smul, RCLike.norm_two, hG, hI]
  have hsplit : r ((2:𝕜) • G) = r D + r g := by
    rw [hD, map_sub]; abel
  have := norm_add_le (r D) (r g)
  rw [← hsplit, hrG] at this
  linarith
end Ess

theorem main_body : ∀ (𝕜 : Type w) [RCLike 𝕜] (X : Type u) (K : Type v)
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace X] [T2Space X]
    [CompactSpace K] [T2Space K] (p : C(X, K)) (σ : C(K, K)) (ρ : C(X, X)),
    IsProjectiveCover p → Function.Involutive σ → (∀ x, σ x ≠ x) →
    Function.Involutive ρ → (∀ x, ρ x ≠ x) → ∀ h : ∀ x, p (ρ x) = σ (p x),
    ∀ (Z : Type z) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (r : odd 𝕜 ρ →L[𝕜] Z),
      ‖r‖ ≤ 1 → Isometry (fun f : odd 𝕜 σ ↦ r (pullback 𝕜 p σ ρ h f)) → Isometry r := by
  intro 𝕜 _ X K _ _ _ _ _ _ p σ ρ hp hσ _ _ _ h Z _ _ r hr hiso
  have hI : ∀ f : odd 𝕜 σ, ‖r (pullback 𝕜 p σ ρ h f)‖ = ‖f‖ :=
    (AddMonoidHomClass.isometry_iff_norm ((r : odd 𝕜 ρ →ₗ[𝕜] Z).comp (pullback 𝕜 p σ ρ h))).mp hiso
  rw [AddMonoidHomClass.isometry_iff_norm]
  intro g
  apply le_antisymm
  · calc ‖r g‖ ≤ ‖r‖ * ‖g‖ := r.le_opNorm g
      _ ≤ 1 * ‖g‖ := by gcongr
      _ = ‖g‖ := one_mul _
  · by_cases hX : Nonempty X
    · obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (show Continuous fun x ↦ ‖(g : C(X, 𝕜)) x‖ by fun_prop).continuousOn
      have hx0' : ∀ x, ‖(g : C(X, 𝕜)) x‖ ≤ ‖(g : C(X, 𝕜)) x0‖ := fun x ↦ hx0 (Set.mem_univ x)
      have hgn : ‖g‖ ≤ ‖(g : C(X, 𝕜)) x0‖ := odd_norm_le_of_pointwise g (norm_nonneg _) hx0'
      by_contra hlt
      push Not at hlt
      set t := ‖r g‖
      have ht : 0 ≤ t := norm_nonneg _
      have := key p σ ρ hp.2.2 hp.2.1 hσ h r hr hI g x0 hx0' ((‖(g : C(X, 𝕜)) x0‖ - t) / 2)
        (by linarith) (by linarith)
      linarith
    · have : ‖g‖ ≤ 0 := odd_norm_le_of_pointwise g le_rfl (fun x ↦ (hX ⟨x⟩).elim)
      linarith [norm_nonneg (r g)]

end OMA.P_mo_114156

theorem OMA.solution : type_of% @OMA.S_mo_114156.main := OMA.P_mo_114156.main_body
