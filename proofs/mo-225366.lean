import OMAStatements.S_mo_225366

open Filter Function
open scoped ContDiff Manifold Topology

namespace OMA.S_mo_225366.Proof

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold 𝓘(ℝ, Euc n) ∞ M]

lemma tensor_congr (a : TensorEval n M) {p q : M} (h : p = q) (w1 w2 : Euc n) :
    a p w1 w2 = a q w1 w2 := by subst h; rfl

lemma mdiff (φ : LocalFlow n M) {t : ℝ} {x : M} (htx : (t, x) ∈ φ.domain) :
    MDifferentiableAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, Euc n) ∞
      (fun p : ℝ × M => φ.toFun p.1 p.2) (t, x) :=
    φ.smooth.contMDiffAt (φ.isOpen_domain.mem_nhds htx)
  have h2 : ContMDiffAt 𝓘(ℝ, Euc n) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc n)) ∞ (fun y : M => (t, y)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact (h1.comp x h2).mdifferentiableAt (by simp)

lemma shift (φ : LocalFlow n M) (a : TensorEval n M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, Euc n) x) {s t : ℝ}
    (h1 : (t, x) ∈ φ.domain) (h2 : (s, φ.toFun t x) ∈ φ.domain) (h3 : (s + t, x) ∈ φ.domain) :
    pullbackAt φ a (φ.toFun t x) (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x u)
      (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x v) s = pullbackAt φ a x u v (s + t) := by
  have hc : ContinuousAt (φ.toFun t) x := (mdiff φ h1).continuousAt
  have e1 : ∀ᶠ y in 𝓝 x, (t, y) ∈ φ.domain :=
    (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually_mem
      (φ.isOpen_domain.mem_nhds h1)
  have e2 : ∀ᶠ y in 𝓝 x, (s, φ.toFun t y) ∈ φ.domain :=
    (continuousAt_const.prodMk hc).eventually_mem (φ.isOpen_domain.mem_nhds h2)
  have e3 : ∀ᶠ y in 𝓝 x, (s + t, y) ∈ φ.domain :=
    (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually_mem
      (φ.isOpen_domain.mem_nhds h3)
  have hev : φ.toFun (s + t) =ᶠ[𝓝 x] φ.toFun s ∘ φ.toFun t := by
    filter_upwards [e1, e2, e3] with y y1 y2 y3
    exact φ.map_add y1 y2 y3
  have hD : mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun (s + t)) x =
      (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun s) (φ.toFun t x)).comp
        (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x) := by
    rw [hev.mfderiv_eq, mfderiv_comp x (mdiff φ h2) (mdiff φ h1)]
  simp only [pullbackAt]
  rw [hD]
  exact tensor_congr a (φ.map_add h1 h2 h3).symm _ _

lemma key (φ : LocalFlow n M) (a : TensorEval n M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, Euc n) x) :
    lieDerivative φ (lieDerivative φ a) x u v = deriv (deriv (pullbackAt φ a x u v)) 0 := by
  have e0 : ∀ᶠ t in 𝓝 (0:ℝ), (t, x) ∈ φ.domain :=
    (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually_mem
      (φ.isOpen_domain.mem_nhds (φ.mem_zero x))
  have hev : pullbackAt φ (lieDerivative φ a) x u v =ᶠ[𝓝 0] deriv (pullbackAt φ a x u v) := by
    filter_upwards [e0] with t ht
    have f1 : ∀ᶠ s in 𝓝 (0:ℝ), (s, φ.toFun t x) ∈ φ.domain :=
      (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually_mem
        (φ.isOpen_domain.mem_nhds (φ.mem_zero _))
    have f2 : ∀ᶠ s in 𝓝 (0:ℝ), (s + t, x) ∈ φ.domain :=
      (Continuous.prodMk (continuous_id.add continuous_const) continuous_const).continuousAt.eventually_mem
        (φ.isOpen_domain.mem_nhds (by simpa using ht))
    have hs : pullbackAt φ a (φ.toFun t x) (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x u)
        (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x v) =ᶠ[𝓝 0]
        fun s => pullbackAt φ a x u v (s + t) := by
      filter_upwards [f1, f2] with s s1 s2
      exact shift φ a x u v ht s1 s2
    show deriv (pullbackAt φ a (φ.toFun t x) (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x u)
        (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x v)) 0 = _
    rw [hs.deriv_eq, deriv_comp_add_const, zero_add]
  exact hev.deriv_eq

end OMA.S_mo_225366.Proof

open OMA.S_mo_225366 in
theorem OMA.solution : type_of% @OMA.S_mo_225366.main := by
  intro n M _ _ _ φ g
  have h1 := fun x u v => OMA.S_mo_225366.Proof.key φ (metricEval g) x u v
  refine ⟨h1, ?_⟩
  simp only [h1]
