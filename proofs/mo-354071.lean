import OMAStatements.S_mo_354071
import Mathlib
open scoped Manifold ContDiff
namespace H354
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev U : TopologicalSpace.Opens ℚ_[p] :=
  ⟨Metric.closedBall 0 1, IsUltrametricDist.isOpen_closedBall _ one_ne_zero⟩
instance : AddCommGroup (U p) :=
  inferInstanceAs (AddCommGroup (IsUltrametricDist.closedBall_openAddSubgroup ℚ_[p] one_pos))
instance : CompactSpace (U p) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℚ_[p]) 1)
lemma sub_comp {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℚ_[p] ℚ_[p]) M] (f : M → U p)
    (h : ContMDiff (𝓘(ℚ_[p], ℚ_[p]).prod 𝓘(ℚ_[p], ℚ_[p])) 𝓘(ℚ_[p], ℚ_[p]) ω (Subtype.val ∘ f)) :
    ContMDiff (𝓘(ℚ_[p], ℚ_[p]).prod 𝓘(ℚ_[p], ℚ_[p])) 𝓘(ℚ_[p], ℚ_[p]) ω f := fun x =>
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f Set.univ x).mp (h x)
instance : LieAddGroup 𝓘(ℚ_[p], ℚ_[p]) ω (U p) where
  contMDiff_add := by
    apply sub_comp
    exact ((contMDiff_subtype_val (U := U p)).comp contMDiff_fst).add ((contMDiff_subtype_val (U := U p)).comp contMDiff_snd)
  contMDiff_neg := fun x =>
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ Set.univ x).mp
     ((ContMDiff.comp (contMDiff_neg (I := 𝓘(ℚ_[p], ℚ_[p])) (n := ω)) (contMDiff_subtype_val (U := U p))) x)
abbrev F0 := Fin 0 → ℚ_[p]
abbrev K := ZMod 2 × ZMod 2
instance : TopologicalSpace K := ⊥
instance : DiscreteTopology K := ⟨rfl⟩
instance : ChartedSpace (F0 p) K := ChartedSpace.ofDiscreteTopology
instance : IsManifold 𝓘(ℚ_[p], F0 p) ω K := IsManifold.of_discreteTopology _
instance : LieAddGroup 𝓘(ℚ_[p], F0 p) ω K where
  contMDiff_add := contMDiff_of_discreteTopology
  contMDiff_neg := contMDiff_of_discreteTopology
abbrev X := U p × K
abbrev G := Multiplicative (X p)
instance : ChartedSpace (ModelProd ℚ_[p] (F0 p)) (G p) := inferInstanceAs (ChartedSpace (ModelProd ℚ_[p] (F0 p)) (X p))
instance : CompactSpace (G p) := inferInstanceAs (CompactSpace (X p))
instance : T2Space (G p) := inferInstanceAs (T2Space (X p))
instance : LieGroup (𝓘(ℚ_[p], ℚ_[p]).prod 𝓘(ℚ_[p], F0 p)) ω (G p) where
  toIsManifold := inferInstanceAs (IsManifold (𝓘(ℚ_[p], ℚ_[p]).prod 𝓘(ℚ_[p], F0 p)) ω (X p))
  contMDiff_mul := (contMDiff_add (𝓘(ℚ_[p], ℚ_[p]).prod 𝓘(ℚ_[p], F0 p)) ω : ContMDiff _ _ ω (fun q : X p × X p => q.1 + q.2))
  contMDiff_inv := (contMDiff_neg (𝓘(ℚ_[p], ℚ_[p]).prod 𝓘(ℚ_[p], F0 p)) ω : ContMDiff _ _ ω (fun q : X p => -q))
lemma gl_ext (g h : Matrix.GeneralLinearGroup (Fin 1) ℚ_[p])
    (e : (g : Matrix (Fin 1) (Fin 1) ℚ_[p]) 0 0 = (h : Matrix (Fin 1) (Fin 1) ℚ_[p]) 0 0) : g = h := by
  ext i j
  fin_cases i; fin_cases j; exact e
lemma gl_neg (g : Matrix.GeneralLinearGroup (Fin 1) ℚ_[p]) (h2 : g * g = 1) (h1 : g ≠ 1) :
    (g : Matrix (Fin 1) (Fin 1) ℚ_[p]) 0 0 = -1 := by
  have h3 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 1) ℚ_[p] => (g : Matrix (Fin 1) (Fin 1) ℚ_[p]) 0 0) h2
  simp [Matrix.mul_apply] at h3
  rcases mul_self_eq_one_iff.mp h3 with h | h
  · exact absurd (gl_ext p g 1 (by simp [h])) h1
  · exact h
lemma not_claim (f : G p →* Multiplicative (Fin 1 → ℚ_[p])) (hf : Function.Injective f) : False := by
  let a : G p := Multiplicative.ofAdd ((0 : U p), ((1 : ZMod 2), (0 : ZMod 2)))
  have ha : a * a = 1 := by
    simp only [a, ← ofAdd_add, ← ofAdd_zero]; exact congrArg _ (Prod.ext (add_zero _) (Prod.ext rfl rfl))
  have ha1 : a ≠ 1 := by
    intro h
    have := congrArg (fun x : G p => (Multiplicative.toAdd x).2.1) h
    simp [a] at this
  apply ha1
  apply hf
  rw [map_one]
  have h2 : f a * f a = 1 := by rw [← map_mul, ha, map_one]
  apply Multiplicative.toAdd.injective
  funext i
  have := congrFun (congrArg Multiplicative.toAdd h2) i
  simp only [toAdd_mul, Pi.add_apply, toAdd_one, Pi.zero_apply] at this ⊢
  have h' : (2 : ℚ_[p]) * (Multiplicative.toAdd (f a)) i = 0 := by rw [two_mul]; exact this
  simpa using h'
lemma not_claim2 (f : G p →* Matrix.GeneralLinearGroup (Fin 1) ℚ_[p]) (hf : Function.Injective f) : False := by
  let a : G p := Multiplicative.ofAdd ((0 : U p), ((1 : ZMod 2), (0 : ZMod 2)))
  let b : G p := Multiplicative.ofAdd ((0 : U p), ((0 : ZMod 2), (1 : ZMod 2)))
  have ha : a * a = 1 := by
    simp only [a, ← ofAdd_add, ← ofAdd_zero]; exact congrArg _ (Prod.ext (add_zero _) (Prod.ext rfl rfl))
  have hb : b * b = 1 := by
    simp only [b, ← ofAdd_add, ← ofAdd_zero]; exact congrArg _ (Prod.ext (add_zero _) (Prod.ext rfl rfl))
  have ha1 : a ≠ 1 := by
    intro h
    have := congrArg (fun x : G p => (Multiplicative.toAdd x).2.1) h
    simp [a, b] at this
  have hb1 : b ≠ 1 := by
    intro h
    have := congrArg (fun x : G p => (Multiplicative.toAdd x).2.2) h
    simp [a, b] at this
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun x : G p => (Multiplicative.toAdd x).2.1) h
    simp [a, b] at this
  have e1 := gl_neg p (f a) (by rw [← map_mul, ha, map_one]) (fun h => ha1 (hf (by rw [h, map_one])))
  have e2 := gl_neg p (f b) (by rw [← map_mul, hb, map_one]) (fun h => hb1 (hf (by rw [h, map_one])))
  exact hab (hf (gl_ext p _ _ (e1.trans e2.symm)))
end
end H354

open H354 in
theorem OMA.solution : type_of% @OMA.S_mo_354071.main := by
  have hp : ∀ (p : ℕ) [Fact p.Prime], ¬ OMA.S_mo_354071.EmbeddingClaim ℚ_[p] 1 := by
    intro p _ h
    let cs : ChartedSpace (ℚ_[p] × F0 p) (G p) :=
      (inferInstance : ChartedSpace (ModelProd ℚ_[p] (F0 p)) (G p))
    have hl : LieGroup 𝓘(ℚ_[p], ℚ_[p] × F0 p) ω (G p) := by
      rw [modelWithCornersSelf_prod]
      exact (inferInstance : LieGroup (𝓘(ℚ_[p], ℚ_[p]).prod 𝓘(ℚ_[p], F0 p)) ω (G p))
    have key := @h (ℚ_[p] × F0 p) _ _ _ (by simp) (G p) _ _ _ _
      cs hl
    rcases key with ⟨f, hf, -⟩ | ⟨f, hf⟩
    · exact not_claim p f hf.injective
    · exact not_claim2 p f hf.injective
  refine ⟨fun h => hp 2 (h ℚ_[2] 1), hp⟩
