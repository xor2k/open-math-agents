import OMAStatements.S_mo_484956

namespace OMA.P_mo_484956

open OMA.S_mo_484956
open scoped TensorProduct

private abbrev K := RatFunc ℂ
private abbrev V := Fin 2 → K
private abbrev G := Matrix.SpecialLinearGroup (Fin 2) K
private abbrev H := MonoidAlgebra ℂ G

noncomputable section

private def groupAction : G →* Module.End ℂ V where
  toFun g := ((Matrix.SpecialLinearGroup.toLin' g).toLinearMap.restrictScalars ℂ)
  map_one' := by
    apply LinearMap.ext
    intro v
    change Matrix.SpecialLinearGroup.toLin' (1 : G) v = v
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    change Matrix.SpecialLinearGroup.toLin' (g * h) v =
      Matrix.SpecialLinearGroup.toLin' g (Matrix.SpecialLinearGroup.toLin' h v)
    rw [map_mul]
    rfl

private def rep : H →ₐ[ℂ] Module.End ℂ V :=
  MonoidAlgebra.lift ℂ _ G groupAction

private lemma rep_of (g : G) :
    rep (MonoidAlgebra.of ℂ G g) = groupAction g := by
  change MonoidAlgebra.lift ℂ _ G groupAction (MonoidAlgebra.single g 1) = groupAction g
  rw [MonoidAlgebra.lift_single, one_smul]

private lemma groupAction_apply (g : G) (v : V) (i : Fin 2) :
    groupAction g v i = g.1 i 0 * v 0 + g.1 i 1 * v 1 := by
  change Matrix.SpecialLinearGroup.toLin' g v i = _
  simp [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

private lemma exists_groupAction (v : V) (hv : v ≠ 0) :
    ∃ g : G, groupAction g ![1, 0] = v := by
  by_cases h₀ : v 0 = 0
  · have h₁ : v 1 ≠ 0 := by
      intro h₁
      apply hv
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    let g : G := ⟨!![v 0, -(v 1)⁻¹; v 1, 0], by simp [Matrix.det_fin_two, h₁]⟩
    refine ⟨g, ?_⟩
    funext i
    fin_cases i <;> rw [groupAction_apply] <;> simp [g]
  · let g : G := ⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [Matrix.det_fin_two, h₀]⟩
    refine ⟨g, ?_⟩
    funext i
    fin_cases i <;> rw [groupAction_apply] <;> simp [g]

private lemma rep_irreducible : IsIrreducibleRep rep := by
  refine ⟨inferInstance, ?_⟩
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv⟩ := (W.ne_bot_iff).mp hbot
    obtain ⟨g, hg⟩ := exists_groupAction v hv
    have he : ![1, 0] ∈ W := by
      have h := hW (MonoidAlgebra.of ℂ G g⁻¹) v hvW
      rwa [rep_of, ← hg, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply] at h
    apply top_unique
    intro w _
    by_cases hw : w = 0
    · rw [hw]
      exact W.zero_mem
    · obtain ⟨a, ha⟩ := exists_groupAction w hw
      have h := hW (MonoidAlgebra.of ℂ G a) _ he
      rwa [rep_of, ha] at h

private def bracket (v w : V) : K := v 0 * w 1 - v 1 * w 0

private def bracketBilinear : V →ₗ[ℂ] V →ₗ[ℂ] K :=
  LinearMap.mk₂ ℂ bracket
    (fun x y z => by simp [bracket, Pi.add_apply]; ring)
    (fun c x y => by simp [bracket, Pi.smul_apply, Algebra.smul_def]; ring)
    (fun x y z => by simp [bracket, Pi.add_apply]; ring)
    (fun c x y => by simp [bracket, Pi.smul_apply, Algebra.smul_def]; ring)

private lemma bracket_invariant (g : G) (v w : V) :
    bracket (groupAction g v) (groupAction g w) = bracket v w := by
  have hg := g.2
  rw [Matrix.det_fin_two] at hg
  simp only [bracket, groupAction_apply]
  linear_combination (v 0 * w 1 - v 1 * w 0) * hg

private def form (f : K →ₗ[ℂ] ℂ) : V ⊗[ℂ] V →ₗ[ℂ] ℂ :=
  f.comp (TensorProduct.lift bracketBilinear)

private lemma form_tmul (f : K →ₗ[ℂ] ℂ) (v w : V) :
    form f (v ⊗ₜ[ℂ] w) = f (bracket v w) := rfl

private lemma actTensor_tmul {A M : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M] (π : A →ₐ[ℂ] Module.End ℂ M)
    (a b : A) (v w : M) :
    actTensor π (a ⊗ₜ[ℂ] b) (v ⊗ₜ[ℂ] w) = π a v ⊗ₜ[ℂ] π b w := rfl

private lemma form_invariant (f : K →ₗ[ℂ] ℂ) : IsHopfInvariant rep (form f) := by
  intro ξ v w
  induction ξ using MonoidAlgebra.induction_on with
  | of g =>
      have hg := MonoidAlgebra.isGroupLikeElem_of (R := ℂ) (A := ℂ) g
      rw [hg.comul_eq_tmul_self, hg.counit_eq_one, one_mul, actTensor_tmul, rep_of,
        form_tmul, form_tmul, bracket_invariant]
  | add ξ η hξ hη =>
      simp only [map_add, LinearMap.add_apply, hξ, hη, add_mul]
  | smul c ξ hξ =>
      simp only [map_smul, LinearMap.smul_apply, hξ, smul_eq_mul, mul_assoc]

private def polynomialEmbedding : Polynomial ℂ →ₗ[ℂ] K :=
  (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) K).toLinearMap

-- The coefficient functionals extend from the polynomial subspace to the rational functions.
-- adapted from `factor` in proofs/mo-176510.lean
private lemma exists_coefficient_functionals :
    ∃ f₀ f₁ : K →ₗ[ℂ] ℂ,
      f₀ 1 = 1 ∧ f₁ 1 = 0 ∧ f₀ RatFunc.X = 0 ∧ f₁ RatFunc.X = 1 := by
  have hinj : LinearMap.ker polynomialEmbedding = ⊥ :=
    LinearMap.ker_eq_bot.mpr (RatFunc.algebraMap_injective ℂ)
  obtain ⟨r, hr⟩ := polynomialEmbedding.exists_leftInverse_of_injective hinj
  have h (p : Polynomial ℂ) : r (polynomialEmbedding p) = p :=
    LinearMap.congr_fun hr p
  have h₁ : r 1 = 1 := by simpa [polynomialEmbedding] using h 1
  have hX : r RatFunc.X = Polynomial.X := by
    simpa [polynomialEmbedding, RatFunc.algebraMap_X] using h Polynomial.X
  exact ⟨(Polynomial.lcoeff ℂ 0).comp r, (Polynomial.lcoeff ℂ 1).comp r,
    by simp [h₁], by simp [h₁, Polynomial.coeff_one], by simp [hX], by simp [hX]⟩

private lemma form_values (f : K →ₗ[ℂ] ℂ) (t : K) :
    form f (![t, 0] ⊗ₜ[ℂ] ![0, 1]) = f t := by
  simp [form_tmul, bracket]

end

end OMA.P_mo_484956

open OMA.P_mo_484956

theorem OMA.solution : type_of% @OMA.S_mo_484956.main := by
  intro unique
  obtain ⟨f₀, f₁, h₀, _, h₀X, h₁X⟩ := exists_coefficient_functionals
  have hne : form f₀ ≠ 0 := by
    intro hz
    have h := LinearMap.congr_fun hz (![1, 0] ⊗ₜ[ℂ] ![0, 1])
    simp [form_values, h₀] at h
  obtain ⟨c, hc⟩ := unique H V rep rep_irreducible _ _
    (form_invariant f₀) (form_invariant f₁) hne
  have h := LinearMap.congr_fun hc (![RatFunc.X, 0] ⊗ₜ[ℂ] ![0, 1])
  simp [form_values, h₀X, h₁X] at h
