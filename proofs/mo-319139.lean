import OMAStatements.S_mo_319139
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace OMA.S_mo_319139
noncomputable section

open Set Affine
open scoped InnerProductSpace

variable {n : ℕ} {S : Set (E n)}

@[simp] theorem q0 (x y : E n) :
    realPart (assemble x y) = x := rfl

@[simp] theorem q1 (x y : E n) :
    imagPart (assemble x y) = y := rfl

@[simp] theorem q2 (z : V n) :
    assemble (realPart z) (imagPart z) = z := by
  apply PiLp.ext
  intro i
  apply Complex.ext <;> rfl

def q3 (T : E n →ₗ[ℝ] E n) : V n →ₗ[ℂ] V n where
  toFun z := assemble (T (realPart z)) (T (imagPart z))
  map_add' z w := by
    have hr : realPart (z + w) = realPart z + realPart w := rfl
    have hi : imagPart (z + w) = imagPart z + imagPart w := rfl
    change assemble (T (realPart (z + w))) (T (imagPart (z + w))) = _
    rw [hr, hi, map_add, map_add]
    apply PiLp.ext
    intro i
    apply Complex.ext <;> rfl
  map_smul' a z := by
    have hr : realPart (a • z) = a.re • realPart z - a.im • imagPart z := rfl
    have hi : imagPart (a • z) = a.re • imagPart z + a.im • realPart z := rfl
    change assemble (T (realPart (a • z))) (T (imagPart (a • z))) = _
    rw [hr, hi, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    apply PiLp.ext
    intro i
    apply Complex.ext
    · rfl
    · rfl

theorem q4 (x y : E n) :
    ‖assemble x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  change x i * x i + y i * y i = (x i)^2 + (y i)^2
  ring

def q5 (g : E n ≃ₗᵢ[ℝ] E n) : V n →ₗᵢ[ℂ] V n where
  toLinearMap := q3 g.toLinearEquiv.toLinearMap
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖assemble (g (realPart z)) (g (imagPart z))‖ ^ 2 = ‖z‖ ^ 2
    rw [q4, g.norm_map, g.norm_map, ← q4, q2]

@[simp] theorem q6 (g : E n ≃ₗᵢ[ℝ] E n) (z : V n) :
    realPart (complexAction g z) = g (realPart z) := rfl

@[simp] theorem q7 (g : E n ≃ₗᵢ[ℝ] E n) (z : V n) :
    imagPart (complexAction g z) = g (imagPart z) := rfl

theorem q8 (g : E n ≃ₗᵢ[ℝ] E n) (hg : Preserves S g) :
    Preserves S g.symm := by
  change g.symm '' S = S
  calc
    g.symm '' S = g.symm '' (g '' S) := congrArg _ hg.symm
    _ = S := by simp [Set.image_image]

def q9 (p : V n →ₗ[ℂ] V n) (q : V n → E n)
    (hadd : ∀ z w, q (z + w) = q z + q w)
    (hsmul : ∀ (r : ℝ) z, q ((r : ℂ) • z) = r • q z) : E n →ₗ[ℝ] E n where
  toFun x := q (p (assemble x 0))
  map_add' x y := by
    have h : assemble (x + y) 0 = assemble x 0 + assemble y 0 := by
      apply PiLp.ext
      intro i
      apply Complex.ext <;> simp [assemble]
    change q (p (assemble (x + y) 0)) = _
    rw [h, map_add, hadd]
  map_smul' r x := by
    have h : assemble (r • x) 0 = (r : ℂ) • assemble x 0 := by
      apply PiLp.ext
      intro i
      apply Complex.ext <;> simp [assemble, Complex.mul_re, Complex.mul_im]
    change q (p (assemble (r • x) 0)) = _
    rw [h, map_smul, hsmul]
    rfl

theorem q10 (S : Set (E n)) :
    IrreducibleAction S ↔ 0 < n ∧ ScalarCommutant S := by
  constructor
  · rintro ⟨hn, hirr⟩
    refine ⟨hn, ?_⟩
    intro T hT
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let A : Module.End ℂ (V n) := q3 T
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue A
    have hinv : ∀ g, Preserves S g → ∀ z ∈ Module.End.eigenspace A a,
        complexAction g z ∈ Module.End.eigenspace A a := by
      intro g hg z hz
      rw [Module.End.mem_eigenspace_iff] at hz ⊢
      have hcomm : A (complexAction g z) = complexAction g (A z) := by
        change assemble (T (g (realPart z))) (T (g (imagPart z))) = _
        simp only [A, q3, LinearMap.coe_mk, AddHom.coe_mk, complexAction,
          q0, q1]
        congr 1 <;> exact hT g hg _
      rw [hcomm, hz]
      exact map_smul (q5 g) a z
    have htop := (hirr _ hinv).resolve_left (Module.End.hasEigenvalue_iff.mp ha)
    refine ⟨a.re, fun x => ?_⟩
    have hx : assemble x 0 ∈ Module.End.eigenspace A a := by rw [htop]; trivial
    have hx' := congrArg realPart (Module.End.mem_eigenspace_iff.mp hx)
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z : E n => z i) hx'
    change T x i = ((a • assemble x 0) i).re at hi
    simpa [assemble, Complex.mul_re] using hi
  · rintro ⟨hn, hscalar⟩
    refine ⟨hn, fun W hW => ?_⟩
    let p := W.starProjection.toLinearMap
    have hp (g : E n ≃ₗᵢ[ℝ] E n) (hg : Preserves S g) (z : V n) :
        p (complexAction g z) = complexAction g (p z) := by
      let L := q5 g
      change W.starProjection (L z) = L (W.starProjection z)
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · exact hW g hg _ (Submodule.coe_mem _)
      · intro w hw
        have he : L (complexAction g.symm w) = w := by
          change complexAction g (complexAction g.symm w) = w
          simp [complexAction]
        rw [← he, ← L.map_sub, L.inner_map_map]
        exact W.starProjection_inner_eq_zero _ _ (hW g.symm (q8 g hg) _ hw)
    let Tr := q9 p realPart (fun _ _ => rfl) (by
      intro r z
      apply PiLp.ext
      intro i
      simp [realPart, Complex.mul_re])
    let Ti := q9 p imagPart (fun _ _ => rfl) (by
      intro r z
      apply PiLp.ext
      intro i
      simp [imagPart, Complex.mul_im])
    have hreal (g : E n ≃ₗᵢ[ℝ] E n) (x : E n) :
        complexAction g (assemble x 0) = assemble (g x) 0 := by
      simp [complexAction]
    obtain ⟨a, ha⟩ := hscalar Tr (by
      intro g hg x
      change realPart (p (assemble (g x) 0)) = g (realPart (p (assemble x 0)))
      rw [← hreal, hp g hg, q6])
    obtain ⟨b, hb⟩ := hscalar Ti (by
      intro g hg x
      change imagPart (p (assemble (g x) 0)) = g (imagPart (p (assemble x 0)))
      rw [← hreal, hp g hg, q7])
    let c : ℂ := ⟨a, b⟩
    have hrealScalar (x : E n) : p (assemble x 0) = c • assemble x 0 := by
      have h₁ : realPart (p (assemble x 0)) = a • x := ha x
      have h₂ : imagPart (p (assemble x 0)) = b • x := hb x
      apply PiLp.ext
      intro i
      apply Complex.ext
      · have := congrArg (fun v : E n => v i) h₁
        simpa [realPart, c, assemble, Complex.mul_re] using this
      · have := congrArg (fun v : E n => v i) h₂
        simpa [imagPart, c, assemble, Complex.mul_im] using this
    have hps (z : V n) : p z = c • z := by
      let x := assemble (realPart z) 0
      let y := assemble (imagPart z) 0
      have hz : x + Complex.I • y = z := by
        apply PiLp.ext
        intro i
        apply Complex.ext <;>
          simp [x, y, assemble, imagPart, realPart, Complex.mul_re, Complex.mul_im]
      rw [← hz, map_add, map_smul, hrealScalar, hrealScalar, smul_add,
        smul_comm Complex.I c (y : V n)]
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · obtain ⟨z, hz, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hcz : c • z = z := (hps z).symm.trans (W.starProjection_eq_self_iff.mpr hz)
      have hc : c = 1 := by
        by_contra h
        have hz' : (c - 1) • z = 0 := by rw [sub_smul, hcz, one_smul, sub_self]
        exact (smul_eq_zero.mp hz').elim (sub_ne_zero.mpr h) hnz
      right
      apply top_unique
      intro w _
      apply W.starProjection_eq_self_iff.mp
      change p w = w
      rw [hps, hc, one_smul]

def q11 (u : E n) (b : ℝ) : AffineSubspace ℝ (E n) :=
  (AffineSubspace.mk' b (⊥ : Submodule ℝ ℝ)).comap (innerSL ℝ u).toLinearMap.toAffineMap

@[simp] theorem q12 {u : E n} {b : ℝ} {x : E n} :
    x ∈ q11 u b ↔ ⟪u, x⟫_ℝ = b := by
  change innerSL ℝ u x ∈ AffineSubspace.mk' b (⊥ : Submodule ℝ ℝ) ↔ _
  simp [AffineSubspace.mem_mk', sub_eq_zero]

theorem q13 {F : Set (E n)} {u v : E n} {b c : ℝ}
    (hu : u ≠ 0)
    (hF : (affineSpan ℝ F : Set (E n)) = {x | ⟪u, x⟫_ℝ = b})
    (h : ∀ x ∈ F, ⟪v, x⟫_ℝ = c) : ∃ r : ℝ, v = r • u := by
  have hle : affineSpan ℝ F ≤ q11 v c :=
    affineSpan_le.2 (fun x hx => q12.mpr (h x hx))
  have heq (x : E n) (hx : ⟪u, x⟫_ℝ = b) : ⟪v, x⟫_ℝ = c := by
    apply q12.mp
    apply hle
    change x ∈ (affineSpan ℝ F : Set (E n))
    rw [hF]
    exact hx
  have huu : ⟪u, u⟫_ℝ ≠ 0 := fun h0 => hu (inner_self_eq_zero.mp h0)
  let r := ⟪u, v⟫_ℝ / ⟪u, u⟫_ℝ
  let w := v - r • u
  have hw : ⟪u, w⟫_ℝ = 0 := by
    dsimp [w, r]
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ huu, sub_self]
  let x := (b / ⟪u, u⟫_ℝ) • u
  have hx : ⟪u, x⟫_ℝ = b := by
    dsimp [x]
    rw [real_inner_smul_right, div_mul_cancel₀ _ huu]
  have hxw : ⟪u, x + w⟫_ℝ = b := by rw [inner_add_right, hx, hw, add_zero]
  have hv : ⟪v, w⟫_ℝ = 0 := by
    have := heq (x + w) hxw
    rw [inner_add_right, heq x hx] at this
    linarith
  have hww : ⟪w, w⟫_ℝ = 0 := by
    change ⟪v - r • u, w⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, hv, hw, mul_zero, sub_zero]
  exact ⟨r, sub_eq_zero.mp (inner_self_eq_zero.mp hww)⟩

theorem q14 {u : E n} {b : ℝ} (h : SupportingFacet S u b) :
    let F := {x ∈ S | ⟪u, x⟫_ℝ = b}
    IsExposed ℝ S F ∧ F.Nonempty := by
  dsimp
  have hne : ({x ∈ S | ⟪u, x⟫_ℝ = b} : Set (E n)).Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    have hin : (b / ⟪u, u⟫_ℝ) • u ∈ (affineSpan ℝ {x ∈ S | ⟪u, x⟫_ℝ = b} : Set (E n)) := by
      rw [h.2.2]
      change ⟪u, (b / ⟪u, u⟫_ℝ) • u⟫_ℝ = b
      rw [real_inner_smul_right, div_mul_cancel₀ _ (fun hz => h.1 (inner_self_eq_zero.mp hz))]
    rw [he, AffineSubspace.span_empty] at hin
    exact hin
  refine ⟨fun _ => ⟨innerSL ℝ u, ?_⟩, hne⟩
  obtain ⟨z, hz, hzb⟩ := hne
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    exact ⟨hx, fun y hy => by
      change ⟪u, y⟫_ℝ ≤ ⟪u, x⟫_ℝ
      rw [hxb]
      exact h.2.1 y hy⟩
  · rintro ⟨hx, hm⟩
    exact ⟨hx, le_antisymm (h.2.1 x hx) (by
      rw [← hzb]
      exact hm z hz)⟩

theorem q15 {F G : Set (E n)}
    (hF : IsFacet S F) (hG : IsFacet S G) (hle : F ⊆ G) : F = G := by
  obtain ⟨u, b, hu, rfl⟩ := hF
  obtain ⟨v, c, hv, rfl⟩ := hG
  obtain ⟨r, hr⟩ := q13 hu.1 hu.2.2
    (fun x hx => (hle hx).2)
  have hr' : r ≠ 0 := by
    rintro rfl
    exact hv.1 (hr.trans (zero_smul _ _))
  obtain ⟨x, hx, hxb⟩ := (q14 hu).2
  have hxc := (hle ⟨hx, hxb⟩).2
  rw [hr, real_inner_smul_left, hxb] at hxc
  apply le_antisymm hle
  rintro y ⟨hy, hyc⟩
  refine ⟨hy, mul_left_cancel₀ hr' ?_⟩
  rw [hxc, ← hyc, hr, real_inner_smul_left]

theorem q16 (g : E n ≃ₗᵢ[ℝ] E n) (hg : Preserves S g)
    {u : E n} {b : ℝ} (hu : SupportingFacet S u b) :
    SupportingFacet S (g u) b ∧
      g '' {x ∈ S | ⟪u, x⟫_ℝ = b} = {x ∈ S | ⟪g u, x⟫_ℝ = b} := by
  have hslice :
      g '' {x ∈ S | ⟪u, x⟫_ℝ = b} = {x ∈ S | ⟪g u, x⟫_ℝ = b} := by
    ext x
    obtain ⟨x, rfl⟩ := g.surjective x
    simp only [g.injective.mem_set_image, Set.mem_ofPred_eq, g.inner_map_map]
    have hmem : g x ∈ S ↔ x ∈ S := calc
      g x ∈ S ↔ g x ∈ g '' S := (congrArg (fun B : Set (E n) => g x ∈ B) hg.symm).to_iff
      _ ↔ x ∈ S := g.injective.mem_set_image
    rw [hmem]
  have hplane : g '' {x | ⟪u, x⟫_ℝ = b} = {x | ⟪g u, x⟫_ℝ = b} := by
    ext x
    obtain ⟨x, rfl⟩ := g.surjective x
    simp [g.injective.mem_set_image, g.inner_map_map]
  refine ⟨⟨fun h => hu.1 (g.injective (h.trans g.map_zero.symm)), ?_, ?_⟩, hslice⟩
  · intro y hy
    rw [← hg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [g.inner_map_map] using hu.2.1 x hx
  · have h := AffineSubspace.map_span g.toLinearEquiv.toAffineEquiv.toAffineMap
      ({x ∈ S | ⟪u, x⟫_ℝ = b} : Set (E n))
    have h' := congrArg (fun A : AffineSubspace ℝ (E n) => (A : Set (E n))) h
    change g '' (affineSpan ℝ {x ∈ S | ⟪u, x⟫_ℝ = b} : Set (E n)) =
      (affineSpan ℝ (g '' {x ∈ S | ⟪u, x⟫_ℝ = b}) : Set (E n)) at h'
    rw [hu.2.2, hplane, hslice] at h'
    exact h'.symm

theorem q17 {F : Set (E n)} (hS : Convex ℝ S)
    (hF : IsFacet S F) {x : E n} (hx : x ∈ F.extremePoints ℝ) :
    ∃ C, IsFlag S C ∧ {x} ∈ C ∧ F ∈ C := by
  obtain ⟨u, b, hu, rfl⟩ := hF
  let F : Set (E n) := {z ∈ S | ⟪u, z⟫_ℝ = b}
  have hFe := (q14 hu).1
  let a : {G : Set (E n) // Convex ℝ G ∧ IsExtreme ℝ S G} :=
    ⟨{x}, convex_singleton _, isExtreme_singleton.mpr
      (hFe.isExtreme.extremePoints_subset_extremePoints hx)⟩
  let b' : {G : Set (E n) // Convex ℝ G ∧ IsExtreme ℝ S G} :=
    ⟨F, hFe.convex hS, hFe.isExtreme⟩
  have hab : a ≤ b' := singleton_subset_iff.mpr (extremePoints_subset hx)
  obtain ⟨C, hC, hsub⟩ :=
    (show IsChain (· ≤ ·) ({a, b'} : Set _) from IsChain.pair hab).exists_maxChain
  refine ⟨Subtype.val '' C, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.property
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hne
    exact hC.isChain hy hz (fun h => hne (congrArg Subtype.val h))
  · intro D hD hcD hCD
    let D' : Set {G : Set (E n) // Convex ℝ G ∧ IsExtreme ℝ S G} := Subtype.val ⁻¹' D
    have hD' : IsChain (· ≤ ·) D' :=
      fun y hy z hz hn => hcD hy hz (fun h => hn (Subtype.ext h))
    have hCD' : C ⊆ D' := fun y hy => hCD (mem_image_of_mem _ hy)
    intro G hG
    let y : {G : Set (E n) // Convex ℝ G ∧ IsExtreme ℝ S G} := ⟨G, hD hG⟩
    exact ⟨y, (hC.2 hD' hCD').symm ▸ hG, rfl⟩
  · exact ⟨a, hsub (by simp), rfl⟩
  · exact ⟨b', hsub (by simp), rfl⟩

theorem q18 (hS : Convex ℝ S)
    (hfix : FixesOrigin S) (htr : FlagTransitive S) : VertexFacetTransitive S := by
  intro F G hF hG x hx y hy
  obtain ⟨C, hC, hxC, hFC⟩ := q17 hS hF hx
  obtain ⟨D, hD, hyD, hGD⟩ := q17 hS hG hy
  obtain ⟨a, ha, hCD⟩ := htr C D hC hD
  have ha0 := hfix a ha
  let g := a.linearIsometryEquiv
  have hag : (a : E n → E n) = g := by
    funext z
    have hz := a.toAffineEquiv.map_vadd 0 z
    simpa [g, ha0] using hz
  rw [hag] at ha hCD
  have hxD : {g x} ∈ D := by
    rw [← hCD, ← Set.image_singleton]
    exact mem_image_of_mem _ hxC
  have hgFD : g '' F ∈ D := hCD ▸ mem_image_of_mem _ hFC
  have hxy : g x = y := by
    by_contra hn
    rcases hD.2.1 hxD hyD (fun h => hn (Set.singleton_injective h)) with h | h
    · exact hn (h (Set.mem_singleton _))
    · exact hn (h (Set.mem_singleton _)).symm
  have hgF : IsFacet S (g '' F) := by
    obtain ⟨u, b, hu, rfl⟩ := hF
    obtain ⟨h, he⟩ := q16 g ha hu
    exact ⟨_, _, h, he⟩
  refine ⟨g, ha, ?_, hxy⟩
  by_contra hn
  rcases hD.2.1 hgFD hGD hn with h | h
  · exact hn (q15 hgF hG h)
  · exact hn (q15 hG hgF h).symm

theorem q19 (hS : FullPolytope S) (hb : Bornology.IsBounded S) :
    Submodule.span ℝ {u | ∃ b, SupportingFacet S u b} = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨x, hx⟩ := hS.2.1
  have hxS := interior_subset hx
  have hline (t : ℝ) : x + t • v ∈ S := by
    rw [hS.2.2]
    intro u b hu
    have hz := (Submodule.mem_orthogonal _ _).mp hv u
      (Submodule.subset_span (show u ∈ {u | ∃ b, SupportingFacet S u b} from ⟨b, hu⟩))
    rw [inner_add_right, real_inner_smul_right, hz, mul_zero, add_zero]
    exact hu.2.1 x hxS
  by_contra hne
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  let t := (|M| + ‖x‖ + 1) / ‖v‖
  have hvp := norm_pos_iff.mpr hne
  have ht : 0 ≤ t := div_nonneg (by positivity) hvp.le
  have hineq : ‖t • v‖ ≤ M + ‖x‖ := by
    calc
      ‖t • v‖ = ‖(x + t • v) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + t • v‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ M + ‖x‖ := add_le_add (hM _ (hline t)) le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hineq
  dsimp [t] at hineq
  rw [div_mul_cancel₀ _ hvp.ne'] at hineq
  linarith [le_abs_self M]

theorem q20 (hS : FullPolytope S) {u : E n} {b : ℝ}
    (hu : SupportingFacet S u b) :
    IsCompact {x ∈ S | ⟪u, x⟫_ℝ = b} ∧ Convex ℝ {x ∈ S | ⟪u, x⟫_ℝ = b} := by
  obtain ⟨A, hA⟩ := hS.1
  have hcmp : IsCompact S := hA ▸ A.finite_toSet.isCompact_convexHull ℝ
  have hcv : Convex ℝ S := hA ▸ convex_convexHull ℝ _
  exact ⟨(q14 hu).1.isCompact hcmp, (q14 hu).1.convex hcv⟩

theorem q21 (hS : FullPolytope S) (hb : Bornology.IsBounded S)
    (hn : 0 < n) (htr : VertexFacetTransitive S) : ScalarCommutant S := by
  intro T hT
  have hscalar (u : E n) (b : ℝ) (hu : SupportingFacet S u b) :
      ∃ r : ℝ, T u = r • u := by
    let F : Set (E n) := {x ∈ S | ⟪u, x⟫_ℝ = b}
    have hf : IsFacet S F := ⟨u, b, hu, rfl⟩
    obtain ⟨hcpt, hcv⟩ := q20 hS hu
    obtain ⟨x, hx⟩ := hcpt.extremePoints_nonempty (q14 hu).2
    let c := ⟪T u, x⟫_ℝ
    have hc (y : E n) (hy : y ∈ F.extremePoints ℝ) : ⟪T u, y⟫_ℝ = c := by
      obtain ⟨g, hg, hgF, hxy⟩ := htr F F hf hf x hx y hy
      have hgu (z : E n) (hz : z ∈ F) : ⟪g u, z⟫_ℝ = b := by
        have hmove := (q16 g hg hu).2
        rw [hgF] at hmove
        have hz' := hz
        rw [hmove] at hz'
        exact hz'.2
      obtain ⟨r, hr⟩ := q13 hu.1 hu.2.2 hgu
      have hnotzero : b ≠ 0 ∨ r = 1 := by
        by_cases hbn : b = 0
        · right
          have hsneq : ∃ z ∈ S, ⟪u, z⟫_ℝ < b := by
            obtain ⟨z, hz⟩ := hS.2.1
            obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
            let d := (e / (2 * ‖u‖)) • u
            have hd : ‖d‖ = e / 2 := by
              dsimp [d]
              have hp := norm_pos_iff.mpr hu.1
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ e / (2 * ‖u‖))]
              field_simp
            have hz' : z + d ∈ S := hball (by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hd]
              linarith)
            refine ⟨z, interior_subset hz, ?_⟩
            have hle := hu.2.1 _ hz'
            rw [inner_add_right] at hle
            have hp : 0 < ⟪u, d⟫_ℝ := by
              dsimp [d]
              rw [real_inner_smul_right]
              exact mul_pos (div_pos he (mul_pos (by norm_num) (norm_pos_iff.mpr hu.1))) (real_inner_self_pos.mpr hu.1)
            linarith
          obtain ⟨z, hz, hzlt⟩ := hsneq
          have hrnonneg : 0 ≤ r := by
            have hle := (q16 g hg hu).1.2.1 z hz
            rw [hr, real_inner_smul_left, hbn] at hle
            rw [hbn] at hzlt
            exact nonneg_of_mul_nonpos_left hle hzlt
          have hnorm := congrArg norm hr
          rw [g.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg hrnonneg] at hnorm
          exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hu.1) (by simpa using hnorm.symm)
        · exact Or.inl hbn
      have hguu : g u = u := by
        rcases hnotzero with hbn | hr1
        · have h := hgu x (extremePoints_subset hx)
          rw [hr, real_inner_smul_left, (extremePoints_subset hx).2] at h
          have hr1 : r = 1 := mul_right_cancel₀ hbn (by simpa using h)
          simp [hr, hr1]
        · simp [hr, hr1]
      rw [← hxy, ← hguu, hT g hg u, g.inner_map_map]
    have hclosed : IsClosed {z : E n | ⟪T u, z⟫_ℝ = c} :=
      isClosed_eq (innerSL ℝ (T u)).continuous continuous_const
    have hfc : F ⊆ {z : E n | ⟪T u, z⟫_ℝ = c} := by
      have hcl : closure (convexHull ℝ (F.extremePoints ℝ)) = F := closure_convexHull_extremePoints hcpt hcv
      rw [← hcl]
      apply closure_minimal _ hclosed
      have hle : affineSpan ℝ (F.extremePoints ℝ) ≤ q11 (T u) c :=
        affineSpan_le.2 (fun z hz => q12.mpr (hc z hz))
      intro z hz
      exact q12.mp (hle
        ((convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex) hz))
    obtain ⟨r, hr⟩ := q13 hu.1 hu.2.2 (fun z hz => hfc hz)
    exact ⟨r, hr⟩
  have hspan := q19 hS hb
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : ({u : E n | ∃ b, SupportingFacet S u b}).Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty.mp hh, Submodule.span_empty] at hspan
    exact bot_ne_top hspan
  obtain ⟨v, c, hv⟩ := hne
  obtain ⟨r, hr⟩ := hscalar v c hv
  refine ⟨r, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℝ {u | ∃ b, SupportingFacet S u b} := by rw [hspan]; trivial
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨b, hu⟩ := hu
    let F : Set (E n) := {x ∈ S | ⟪u, x⟫_ℝ = b}
    let G : Set (E n) := {x ∈ S | ⟪v, x⟫_ℝ = c}
    have hF := (q20 hS hu).1.extremePoints_nonempty (q14 hu).2
    have hG := (q20 hS hv).1.extremePoints_nonempty (q14 hv).2
    obtain ⟨z, hz⟩ := hG
    obtain ⟨w, hw⟩ := hF
    obtain ⟨g, hg, hgF, _⟩ :=
      htr G F ⟨v, c, hv, rfl⟩ ⟨u, b, hu, rfl⟩ z hz w hw
    have hconst (y : E n) (hy : y ∈ F) : ⟪g v, y⟫_ℝ = c := by
      have he := (q16 g hg hv).2
      rw [hgF] at he
      have hy' := hy
      rw [he] at hy'
      exact hy'.2
    obtain ⟨a, ha⟩ := q13 hu.1 hu.2.2 hconst
    have han : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact hv.1 (g.injective (ha.trans g.map_zero.symm))
    have hh : a • T u = a • (r • u) := by
      calc
        a • T u = T (g v) := by rw [ha, map_smul]
        _ = g (T v) := hT g hg v
        _ = a • (r • u) := by rw [hr, map_smul, ha, smul_comm]
    exact (smul_right_injective _ han) hh
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, smul_add]
  | smul a u _ hu => rw [map_smul, hu, smul_comm a r]


noncomputable def k : ℝ := Real.sqrt 3

theorem q22 : 0 < k := Real.sqrt_pos.2 (by norm_num)

theorem q23 : k ^ 2 = 3 := Real.sq_sqrt (by norm_num)

def q24 (x y z : ℝ) : E 3 := WithLp.toLp 2 ![x, y, z]

def q25 (i : Fin 3) (b : Bool) : E 3 :=
  q24 (![2, -1, -1] i) (![0, k, -k] i) (if b then k else -k)

def q26 : Set (E 3) := range (fun a : Fin 3 × Bool => q25 a.1 a.2)

def q27 (i : Fin 3) (x : E 3) : ℝ :=
  ![(x 0 + 1) / 3, (2 - x 0 + k * x 1) / 6, (2 - x 0 - k * x 1) / 6] i

def q28 (x : E 3) : ℝ := (x 2 + k) / (2 * k)

def q29 : Set (E 3) :=
  {x | (∀ i, 0 ≤ q27 i x) ∧ 0 ≤ q28 x ∧ q28 x ≤ 1}

@[simp] theorem q30 {ι : Type*} (t : Finset ι) (f : ι → E n) (i : Fin n) :
    (∑ j ∈ t, f j) i = ∑ j ∈ t, f j i :=
  map_sum (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) i) f t

@[simp] theorem q31 (a b c : ℝ) : q24 a b c 0 = a := rfl
@[simp] theorem q32 (a b c : ℝ) : q24 a b c 1 = b := rfl
@[simp] theorem q33 (a b c : ℝ) : q24 a b c 2 = c := rfl

theorem q34 (x : E 3) : ∑ i, q27 i x = 1 := by
  simp [Fin.sum_univ_three, q27]
  ring

theorem q35 (i j : Fin 3) (b : Bool) :
    q27 i (q25 j b) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [q27, q25, q24] <;> nlinarith [q23]

theorem q36 (i : Fin 3) (b : Bool) :
    q28 (q25 i b) = if b then 1 else 0 := by
  cases b
  · simp [q28, q25, q24]
  · simp [q28, q25, q24]
    field_simp [q22.ne']
    norm_num

theorem q37 : q29 = convexHull ℝ q26 := by
  apply le_antisymm
  · intro x hx
    let w (i : Fin 3 × Bool) := q27 i.1 x * (if i.2 then q28 x else 1 - q28 x)
    have h₀ (i : Fin 3 × Bool) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
      exact mul_nonneg (hx.1 _) (by cases i.2 <;> simp [hx.2.1, hx.2.2])
    have h₁ : ∑ i, w i = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [w, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
      simp only [← mul_add, add_sub_cancel, mul_one, q34]
    have hmem := (convex_convexHull ℝ q26).sum_mem (t := Finset.univ) h₀ h₁
      (fun (i : Fin 3 × Bool) _ => subset_convexHull ℝ q26 ⟨i, rfl⟩)
    have he : ∑ i : Fin 3 × Bool, w i • q25 i.1 i.2 = x := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [Fintype.sum_prod_type,
        Fin.sum_univ_three, w, q27, q28, q24, q25]
      · field_simp [q22.ne']
        ring
      · field_simp [q22.ne']
        linear_combination 4 * x 1 * q23
      · field_simp [q22.ne']
        ring
    rwa [he] at hmem
  · apply convexHull_min
    · rintro _ ⟨⟨i, b⟩, rfl⟩
      change (∀ j, 0 ≤ q27 j (q25 i b)) ∧
        0 ≤ q28 (q25 i b) ∧ q28 (q25 i b) ≤ 1
      simp only [q35, q36]
      exact ⟨fun j => by split <;> norm_num, by cases b <;> simp⟩
    · intro x hx y hy a b ha hb hab
      have hw (i : Fin 3) : q27 i (a • x + b • y) =
          a * q27 i x + b * q27 i y := by
        fin_cases i <;> simp [q27] <;> linear_combination -(1 / 3 : ℝ) * hab
      have ht : q28 (a • x + b • y) =
          a * q28 x + b * q28 y := by
        simp [q28]
        field_simp [q22.ne']
        nlinarith [congrArg (fun q : ℝ => k * q) hab]
      change (∀ i, 0 ≤ q27 i (a • x + b • y)) ∧
        0 ≤ q28 (a • x + b • y) ∧ q28 (a • x + b • y) ≤ 1
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [hw]
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · rw [ht]
        exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1)
      · rw [ht, ← hab]
        exact add_le_add (mul_le_of_le_one_right ha hx.2.2) (mul_le_of_le_one_right hb hy.2.2)


theorem q38 (i : Fin 3) (b : Bool) : ‖q25 i b‖ = Real.sqrt 7 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by norm_num)]
  fin_cases i <;> cases b <;> norm_num [q25, Fin.sum_univ_three, q23]

theorem q39 {A : Set (E n)} {r : ℝ} (hr : 0 < r)
    (hA : A ⊆ Metric.sphere 0 r) : (convexHull ℝ A).extremePoints ℝ = A := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  have hs : convexHull ℝ A ⊆ Metric.closedBall 0 r :=
    convexHull_min (hA.trans Metric.sphere_subset_closedBall) (convex_closedBall _ _)
  intro a ha
  refine inter_extremePoints_subset_extremePoints_of_subset hs ⟨subset_convexHull ℝ A ha, ?_⟩
  exact StrictConvexSpace.sphere_subset_extremePoints_closedBall 0 hr.ne' (hA ha)

theorem q40 : q29.extremePoints ℝ = q26 := by
  rw [q37]
  refine q39 (r := Real.sqrt 7) (Real.sqrt_pos.2 (by norm_num)) ?_
  rintro _ ⟨⟨i, b⟩, rfl⟩
  simpa [Metric.mem_sphere, dist_zero_right] using q38 i b

theorem q41 (a : E n ≃ᵃⁱ[ℝ] E n) (A : Set (E n)) :
    a '' A.extremePoints ℝ = (a '' A).extremePoints ℝ := by
  ext x
  obtain ⟨x, rfl⟩ := a.surjective x
  have hseg (x y : E n) : a '' openSegment ℝ x y = openSegment ℝ (a x) (a y) :=
    image_openSegment _ a.toAffineEquiv.toAffineMap x y
  rw [a.injective.mem_set_image, mem_extremePoints, mem_extremePoints]
  have hmem (t : E n) : a t ∈ a '' A ↔ t ∈ A := a.injective.mem_set_image
  constructor
  · rintro ⟨hx, hx'⟩
    refine ⟨(hmem _).mpr hx, ?_⟩
    intro y hy w hw h
    obtain ⟨y, rfl⟩ := a.surjective y
    obtain ⟨w, rfl⟩ := a.surjective w
    rw [← hseg, a.injective.mem_set_image] at h
    obtain ⟨hy', hw'⟩ := hx' y ((hmem _).mp hy) w ((hmem _).mp hw) h
    exact ⟨congrArg a hy', congrArg a hw'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨(hmem _).mp hx, ?_⟩
    intro y hy w hw h
    have hh := hx' (a y) ((hmem _).mpr hy) (a w) ((hmem _).mpr hw)
      (hseg y w ▸ mem_image_of_mem a h)
    exact ⟨a.injective hh.1, a.injective hh.2⟩

theorem q42 : Function.Injective
    (fun a : Fin 3 × Bool => q25 a.1 a.2) := by
  rintro ⟨i, b⟩ ⟨j, d⟩ h
  have hij : i = j := by
    have he := congrArg (q27 i) h
    simp only [q35] at he
    by_contra hn
    simp [hn] at he
  have hbd : b = d := by
    have he := congrArg q28 h
    cases b <;> cases d <;> simp [q36] at he ⊢
  exact Prod.ext hij hbd

theorem q43 : ∑ a : Fin 3 × Bool, q25 a.1 a.2 = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three,
      q25, q24]; ring

def q44 : (Fin 3 × Bool) ≃ q26 := Equiv.ofInjective _ q42

def q45 (a : E 3 ≃ᵃⁱ[ℝ] E 3) (ha : a '' q29 = q29) :
    q26 ≃ q26 := a.toEquiv.subtypeEquiv (by
  intro x
  have hi : a '' q26 = q26 := by rw [← q40, q41, ha]
  change x ∈ q26 ↔ a x ∈ q26
  conv_rhs => rw [← hi]
  exact a.injective.mem_set_image.symm)

def q46 (a : E 3 ≃ᵃⁱ[ℝ] E 3)
    (ha : a '' q29 = q29) : (Fin 3 × Bool) ≃ (Fin 3 × Bool) :=
  q44.trans ((q45 a ha).trans q44.symm)

theorem q47 (a : E 3 ≃ᵃⁱ[ℝ] E 3)
    (ha : a '' q29 = q29) (i : Fin 3 × Bool) :
    q25 (q46 a ha i).1 (q46 a ha i).2 = a (q25 i.1 i.2) :=
  congrArg Subtype.val (q44.apply_symm_apply (q45 a ha (q44 i)))

theorem q48 : FixesOrigin q29 := by
  intro a ha
  have hsum : ∑ i : Fin 3 × Bool, a (q25 i.1 i.2) = 0 := by
    simp_rw [← q47 a ha]
    exact (Equiv.sum_comp (q46 a ha) (fun i => q25 i.1 i.2)).trans q43
  have htranslate (x : E 3) : a x = a.linearIsometryEquiv x + a 0 := by
    simpa using a.toAffineEquiv.map_vadd (0 : E 3) x
  conv_lhs at hsum => enter [2, i]; rw [htranslate]
  simp only [Finset.sum_add_distrib, ← map_sum, q43,
    map_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool] at hsum
  have he : (6 : ℝ) • a 0 = 0 := by exact_mod_cast hsum
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

noncomputable def q49 : E 3 →ₗ[ℝ] E 3 :=
  ∑ i : Fin 3 × Bool, (innerSL ℝ (q25 i.1 i.2)).toLinearMap.smulRight (q25 i.1 i.2)

theorem q50 (g : E 3 ≃ₗᵢ[ℝ] E 3) (hg : Preserves q29 g) (x : E 3) :
    q49 (g x) = g (q49 x) := by
  let a := g.toAffineIsometryEquiv
  have ha : a '' q29 = q29 := hg
  simp only [q49, LinearMap.sum_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, map_sum, map_smul]
  rw [← Equiv.sum_comp (q46 a ha)
    (fun i : Fin 3 × Bool => ⟪q25 i.1 i.2, g x⟫_ℝ • q25 i.1 i.2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [q47 a ha]
  change ⟪g (q25 i.1 i.2), g x⟫_ℝ • g (q25 i.1 i.2) = _
  rw [g.inner_map_map]

theorem q51 : ¬ IrreducibleAction q29 := by
  intro hi
  obtain ⟨r, hr⟩ := (q10 _).mp hi |>.2 q49 q50
  have hx := congrArg (fun x : E 3 => x 0) (hr (q24 1 0 0))
  have hz := congrArg (fun x : E 3 => x 2) (hr (q24 0 0 1))
  simp [q49, LinearMap.smulRight_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    q25, q24] at hx hz
  nlinarith [q23]


def q52 (i : Fin 5) : E 3 :=
  ![q24 (-1) 0 0, q24 1 (-k) 0, q24 1 k 0, q24 0 0 (-1), q24 0 0 1] i

def q53 (i : Fin 5) : ℝ := ![1, 2, 2, k, k] i

def q54 (i : Fin 5) : Set (E 3) :=
  {x ∈ q29 | ⟪q52 i, x⟫_ℝ = q53 i}

theorem q55 (a b c : ℝ) (x : E 3) :
    ⟪q24 a b c, x⟫_ℝ = a * x 0 + b * x 1 + c * x 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, q24, mul_comm]

theorem q56 :
    q29 = {x | ∀ i, ⟪q52 i, x⟫_ℝ ≤ q53 i} := by
  ext x
  simp only [q29, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero,
    q27, q52, q53, q55, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hk := q22
  constructor
  · rintro ⟨⟨h0, h1, h2, _⟩, h3, h4⟩
    dsimp [q28] at h3 h4
    rw [le_div_iff₀ (by positivity)] at h3
    rw [div_le_iff₀ (by positivity)] at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, trivial⟩
  · rintro ⟨h0, h1, h2, h3, h4, _⟩
    refine ⟨⟨by linarith, by linarith, by linarith, trivial⟩, ?_, ?_⟩
    · dsimp [q28]
      rw [le_div_iff₀ (by positivity)]
      linarith
    · dsimp [q28]
      rw [div_le_iff₀ (by positivity)]
      linarith

def q57 (i : Fin 5) : E 3 :=
  ![q24 (-1) 0 0, q24 (1 / 2) (-k / 2) 0, q24 (1 / 2) (k / 2) 0,
    q24 0 0 (-k), q24 0 0 k] i

theorem q58 (i : Fin 5) :
    ⟪q52 i, q57 i⟫_ℝ = q53 i := by
  fin_cases i
  · change ⟪q24 (-1) 0 0, q24 (-1) 0 0⟫_ℝ = 1
    rw [q55]
    norm_num
  all_goals simp [q52, q57, q53, q55] <;> nlinarith [q23]

theorem q59 (i j : Fin 5) (h : j ≠ i) :
    ⟪q52 j, q57 i⟫_ℝ < q53 j := by
  fin_cases i <;> fin_cases j <;> simp_all [q52, q57, q53, q55] <;>
    nlinarith [q23, q22]

theorem q60 (i : Fin 5) : q52 i ≠ 0 := by
  intro h
  have he := q58 i
  rw [h, inner_zero_left] at he
  fin_cases i <;> simp [q53, Ne.symm q22.ne'] at he

theorem q61 (J : Finset (Fin 5)) :
    IsOpen {x | ∀ i ∈ J, ⟪q52 i, x⟫_ℝ < q53 i} := by
  classical
  rw [show {x | ∀ i ∈ J, ⟪q52 i, x⟫_ℝ < q53 i} =
      ⋂ i ∈ J, {x | ⟪q52 i, x⟫_ℝ < q53 i} by ext x; simp]
  apply isOpen_biInter_finset
  intro i _
  exact isOpen_lt (innerSL ℝ (q52 i)).continuous continuous_const

theorem q62 (x : E 3)
    (hx : ∀ i, ⟪q52 i, x⟫_ℝ < q53 i) : x ∈ interior q29 := by
  have hopen : IsOpen {x | ∀ i, ⟪q52 i, x⟫_ℝ < q53 i} := by
    simpa using q61 Finset.univ
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (hopen.mem_nhds hx)
  rw [q56]
  exact fun _ hy i => (hy i).le

theorem q63 : (0 : E 3) ∈ interior q29 := by
  apply q62
  intro i
  fin_cases i <;> simp [q53, q22]

theorem q64 (i : Fin 5) :
    SupportingFacet q29 (q52 i) (q53 i) := by
  classical
  have hineq : ∀ x ∈ q29, ⟪q52 i, x⟫_ℝ ≤ q53 i := by
    rw [q56]
    exact fun _ hx => hx i
  refine ⟨q60 i, hineq, ?_⟩
  change (affineSpan ℝ (q54 i) : Set (E 3)) = _
  apply le_antisymm
  · intro x hx
    exact q12.mp (affineSpan_le.2
      (fun y hy => q12.mpr hy.2) hx)
  · intro x hx
    let z := q57 i
    have hz : z ∈ q54 i := by
      refine ⟨?_, q58 i⟩
      rw [q56]
      intro j
      by_cases h : j = i
      · subst j
        exact (q58 i).le
      · exact (q59 i j h).le
    let U : Set (E 3) := {w | ∀ j ∈ Finset.univ.erase i,
      ⟪q52 j, w⟫_ℝ < q53 j}
    let l (t : ℝ) := t • (x - z) + z
    have hl : Continuous l := (continuous_id.smul continuous_const).add continuous_const
    have hU : IsOpen (l ⁻¹' U) := (q61 _).preimage hl
    have h0 : (0 : ℝ) ∈ l ⁻¹' U := by
      intro j hj
      simpa [l, z] using q59 i j (Finset.mem_erase.mp hj).1
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
    have hδ' : 0 < δ / 2 := by positivity
    have hlU : l (δ / 2) ∈ U := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ']
      linarith)
    have hleq : ⟪q52 i, l (δ / 2)⟫_ℝ = q53 i := by
      change ⟪q52 i, x⟫_ℝ = q53 i at hx
      simp [l, z, inner_add_right, real_inner_smul_right, inner_sub_right, hx, q58]
    have hls : l (δ / 2) ∈ q54 i := by
      refine ⟨?_, hleq⟩
      rw [q56]
      intro j
      by_cases h : j = i
      · subst j
        exact hleq.le
      · exact (hlU j (by simp [h])).le
    have ha := (affineSpan ℝ (q54 i)).smul_vsub_vadd_mem (δ / 2)⁻¹
      (subset_affineSpan ℝ _ hls) (subset_affineSpan ℝ _ hz) (subset_affineSpan ℝ _ hz)
    change (δ / 2)⁻¹ • (l (δ / 2) - z) + z ∈ affineSpan ℝ (q54 i) at ha
    rw [show l (δ / 2) - z = (δ / 2) • (x - z) from add_sub_cancel_right _ _,
      smul_smul, inv_mul_cancel₀ hδ'.ne', one_smul, sub_add_cancel] at ha
    exact ha

theorem q65 : FullPolytope q29 := by
  classical
  refine ⟨⟨(finite_range (fun a : Fin 3 × Bool => q25 a.1 a.2)).toFinset, ?_⟩, ⟨0, q63⟩, ?_⟩
  · simpa [q26] using q37
  · apply le_antisymm
    · exact fun x hx _ _ hu => hu.2.1 x hx
    · intro x hx
      rw [q56]
      exact fun i => hx _ _ (q64 i)

theorem q66 : Submodule.span ℝ q29 = ⊤ := by
  have ha : affineSpan ℝ q29 = ⊤ := top_unique <|
    (isOpen_interior.affineSpan_eq_top ⟨0, q63⟩) ▸
      affineSpan_mono ℝ (interior_subset (s := q29))
  have h := affineSpan_le_toAffineSubspace_span (k := ℝ) (s := q29)
  rw [ha] at h
  apply top_unique
  intro x _
  exact h (AffineSubspace.mem_top ℝ _ x)


theorem q67 {u : E n} {b : ℝ}
    (hu : u ≠ 0) (hS : ∀ x ∈ S, ⟪u, x⟫_ℝ ≤ b)
    {z : E n} (hz : z ∈ interior S) : ⟪u, z⟫_ℝ < b := by
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let d := (e / (2 * ‖u‖)) • u
  have hp := norm_pos_iff.mpr hu
  have hd : ‖d‖ = e / 2 := by
    dsimp [d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ e / (2 * ‖u‖))]
    field_simp
  have hz' : z + d ∈ S := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hd]
    linarith)
  have hle := hS _ hz'
  rw [inner_add_right] at hle
  have hp' : 0 < ⟪u, d⟫_ℝ := by
    dsimp [d]
    rw [real_inner_smul_right]
    exact mul_pos (by positivity) (real_inner_self_pos.mpr hu)
  linarith

theorem q68 {F : Set (E 3)} (hF : IsFacet q29 F) :
    ∃ i, F = q54 i := by
  classical
  by_contra hn
  push Not at hn
  have hw (i : Fin 5) : ∃ z ∈ F, ⟪q52 i, z⟫_ℝ < q53 i := by
    by_contra hi
    push Not at hi
    apply hn i
    refine q15 hF ⟨_, _, q64 i, rfl⟩ ?_
    intro x hx
    have hxp : x ∈ q29 := by
      obtain ⟨u, b, hu, h⟩ := hF
      rw [h] at hx
      exact hx.1
    exact ⟨hxp, le_antisymm ((q64 i).2.1 x hxp) (hi x hx)⟩
  choose z hz hlt using hw
  obtain ⟨u, b, hu, rfl⟩ := hF
  have hconv := (q20 q65 hu).2
  let x := (1 / 5 : ℝ) • ∑ i, z i
  have hx : x ∈ {x ∈ q29 | ⟪u, x⟫_ℝ = b} := by
    have hc := hconv.centerMass_mem (t := Finset.univ) (w := fun _ : Fin 5 => (1 : ℝ))
      (fun _ _ => zero_le_one) (by simp) (fun i _ => hz i)
    simpa [Finset.centerMass, x, one_div] using hc
  have hxi (i : Fin 5) : ⟪q52 i, x⟫_ℝ < q53 i := by
    have hsum : (∑ j, ⟪q52 i, z j⟫_ℝ) < ∑ _j : Fin 5, q53 i :=
      Finset.sum_lt_sum (fun j _ => (q64 i).2.1 (z j) (hz j).1)
        ⟨i, Finset.mem_univ i, hlt i⟩
    simp [x, real_inner_smul_right, inner_sum] at *
    linarith
  exact (q67 hu.1 hu.2.1 (q62 _ hxi)).ne hx.2

theorem q69 (A : Finset (E n)) (F : Set (E n)) (hc : Convex ℝ F)
    (hf : IsExtreme ℝ (convexHull ℝ (A : Set (E n))) F) :
    F = convexHull ℝ ((A : Set (E n)) ∩ F) := by
  classical
  apply le_antisymm _ (convexHull_min inter_subset_right hc)
  induction A using Finset.induction_on generalizing F with
  | empty =>
    simpa using hf.subset
  | @insert a A _ ih =>
    rw [Finset.coe_insert] at hf ⊢
    by_cases hA : (A : Set (E n)).Nonempty
    · intro x hx
      have hx' := hf.subset hx
      rw [convexHull_insert hA, convexJoin_singleton_left] at hx'
      obtain ⟨y, hy, hxy⟩ := by simpa only [mem_iUnion, exists_prop] using hx'
      have hyF (h : y ∈ F) : y ∈ convexHull ℝ (insert a (A : Set (E n)) ∩ F) := by
        have hsub : convexHull ℝ (A : Set (E n)) ⊆ convexHull ℝ (insert a (A : Set (E n))) :=
          convexHull_mono (subset_insert _ _)
        have he : IsExtreme ℝ (convexHull ℝ (A : Set (E n)))
            (convexHull ℝ (A : Set (E n)) ∩ F) :=
          ⟨inter_subset_left, fun x hx y hy z hz hseg => ⟨hx,
            hf.left_mem_of_mem_openSegment (hsub hx) (hsub hy) hz.2 hseg⟩⟩
        have hconv : Convex ℝ (convexHull ℝ (A : Set (E n)) ∩ F) :=
          (convex_convexHull ℝ _).inter hc
        have hym := ih _ hconv he ⟨hy, h⟩
        have hsub' : (A : Set (E n)) ∩ (convexHull ℝ (A : Set (E n)) ∩ F) ⊆
            insert a (A : Set (E n)) ∩ F := fun z hz => ⟨mem_insert_of_mem a hz.1, hz.2.2⟩
        exact convexHull_mono hsub' hym
      rcases (show x ∈ openSegment ℝ a y ∨ x = a ∨ x = y from by
        by_cases hxa : x = a
        · exact Or.inr (Or.inl hxa)
        by_cases hxy' : x = y
        · exact Or.inr (Or.inr hxy')
        · exact Or.inl (mem_openSegment_of_ne_left_right (Ne.symm hxa) (Ne.symm hxy') hxy)) with hseg | rfl | rfl
      · have haS := subset_convexHull ℝ (insert a (A : Set (E n))) (mem_insert a _)
        have hyS := convexHull_mono (subset_insert a _) hy
        have haF := hf.left_mem_of_mem_openSegment haS hyS hx hseg
        have hyF' := hf.right_mem_of_mem_openSegment haS hyS hx hseg
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ (insert a (A : Set (E n)) ∩ F) ⟨mem_insert _ _, haF⟩) (hyF hyF') (openSegment_subset_segment _ _ _ hseg)
      · exact subset_convexHull ℝ _ ⟨mem_insert _ _, hx⟩
      · exact hyF hx
    · have hA' := Set.not_nonempty_iff_eq_empty.mp hA
      intro x hx
      have hx' := hf.subset hx
      rw [hA', insert_empty_eq, convexHull_singleton] at hx'
      exact subset_convexHull ℝ _ ⟨by simpa [hA'] using hx', hx⟩

theorem q70 (i : Fin 5) :
    q54 i = convexHull ℝ (q26 ∩ q54 i) := by
  classical
  let A := (finite_range (fun a : Fin 3 × Bool => q25 a.1 a.2)).toFinset
  have hA : (A : Set (E 3)) = q26 := by simp [A, q26]
  obtain ⟨he, _⟩ := q14 (q64 i)
  obtain ⟨_, hc⟩ := q20 q65 (q64 i)
  have hf : IsExtreme ℝ (convexHull ℝ (A : Set (E 3))) (q54 i) := by
    rw [hA, ← q37]
    exact he.isExtreme
  simpa only [hA] using q69 A (q54 i) hc hf


def q71 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1/2, -k/2, 0; k/2, -1/2, 0; 0, 0, 1]

def q72 : E 3 →ₗ[ℝ] E 3 := Matrix.toLpLin 2 2 q71

theorem q73 (x : E 3) :
    q72 x = q24 (-x 0 / 2 - k * x 1 / 2)
      (k * x 0 / 2 - x 1 / 2) (x 2) := by
  rw [q72, Matrix.toLpLin_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [q71, Matrix.mulVec, dotProduct, Fin.sum_univ_three, q24, Matrix.cons_val_two] <;> ring

def q74 : E 3 ≃ₗᵢ[ℝ] E 3 :=
  ({ toLinearMap := q72
     norm_map' := fun x => by
       apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
       rw [q73, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
       simp [Fin.sum_univ_three]
       linear_combination (x 0 ^ 2 + x 1 ^ 2) / 4 * q23 } :
      E 3 →ₗᵢ[ℝ] E 3).toLinearIsometryEquiv rfl

theorem q75 (i : Fin 3) (b : Bool) :
    q74 (q25 i b) = q25 (i + 1) b := by
  change q72 (q25 i b) = _
  rw [q73]
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;> simp [q25, Fin.add_def, q24] <;> nlinarith [q23]

def q76 (j : Fin 3) : E 3 ≃ₗᵢ[ℝ] E 3 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
    if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem q77 (j : Fin 3) (x : E 3) (i : Fin 3) :
    q76 j x i = if i = j then -x i else x i := by
  simp only [q76, LinearIsometryEquiv.piLpCongrRight_apply]
  split <;> simp_all

theorem q78 (i : Fin 3) (b : Bool) :
    q76 2 (q25 i b) = q25 i (!b) := by
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;> cases b <;>
    norm_num [q77, q25, q24, Fin.ext_iff]

theorem q79 (g : E n ≃ᵃⁱ[ℝ] E n) {A B : Set (E n)}
    (h : g '' A = B) : g '' convexHull ℝ A = convexHull ℝ B := by
  have he := g.toAffineEquiv.toAffineMap.image_convexHull A
  change g '' convexHull ℝ A = convexHull ℝ (g '' A) at he
  rw [he, h]

theorem q80 {α : Type*} {p q : α → E n}
    (f : E n → E n) (e : α ≃ α) (h : ∀ a, f (p a) = q (e a)) :
    f '' range p = range q := by
  rw [← range_comp]
  have he : f ∘ p = q ∘ e := funext h
  rw [he, e.surjective.range_comp]

theorem q81 : Preserves q29 q74 := by
  rw [Preserves, q37]
  apply q79 q74.toAffineIsometryEquiv
  apply q80 _ ((Equiv.addRight (1 : Fin 3)).prodCongr (Equiv.refl Bool))
  exact fun ⟨i, b⟩ => q75 i b

theorem q82 : Preserves q29 (q76 2) := by
  rw [Preserves, q37]
  apply q79 (q76 2).toAffineIsometryEquiv
  apply q80 _ ((Equiv.refl (Fin 3)).prodCongr (Equiv.swap false true))
  rintro ⟨i, b⟩
  cases b <;> simp [q78]

theorem q83 (i j : Fin 3) :
    ∃ g : E 3 ≃ₗᵢ[ℝ] E 3, g '' q29 = q29 ∧
      ∀ b, g (q25 i b) = q25 j b := by
  fin_cases i <;> fin_cases j
  all_goals first
    | solve
      | refine ⟨1, by simp, fun _ => ?_⟩
        rfl
    | solve
      | refine ⟨q74, q81, fun b => ?_⟩
        exact q75 _ b
    | refine ⟨q74.trans q74, ?_, fun b => ?_⟩
      · change (q74 ∘ q74) '' q29 = q29
        rw [image_comp q74 q74 q29]
        have h : q74 '' q29 = q29 := q81
        rw [h, h]
      · simp only [LinearIsometryEquiv.trans_apply, q75]
        rfl

theorem q84 :
    ∀ x ∈ q29.extremePoints ℝ, ∀ y ∈ q29.extremePoints ℝ,
      ∃ g : E 3 ≃ᵃⁱ[ℝ] E 3, g '' q29 = q29 ∧ g x = y := by
  rw [q40]
  rintro _ ⟨⟨i, b⟩, rfl⟩ _ ⟨⟨j, d⟩, rfl⟩
  obtain ⟨g, hg, hgb⟩ := q83 i j
  by_cases h : b = d
  · subst d
    exact ⟨g.toAffineIsometryEquiv, hg, hgb b⟩
  · refine ⟨(g.trans (q76 2)).toAffineIsometryEquiv, ?_, ?_⟩
    · change (q76 2 ∘ g) '' q29 = q29
      rw [image_comp (q76 2) g q29, hg]
      exact q82
    · change q76 2 (g (q25 i b)) = q25 j d
      rw [hgb, q78]
      have he : (!b) = d := by cases b <;> cases d <;> simp_all
      exact congrArg (q25 j) he

theorem q85 : NontrivialSymmetry q29 := by
  refine ⟨q76 2, q82, fun h => ?_⟩
  have he := congrArg (fun g : E 3 ≃ₗᵢ[ℝ] E 3 => g (q25 0 true)) h
  change q76 2 (q25 0 true) = q25 0 true at he
  rw [q78] at he
  exact Bool.false_ne_true (congrArg Prod.snd (q42 he : ((0 : Fin 3), false) = (0, true)))

theorem q86 (i : Fin 3) (b : Bool) : q25 i b ∈ q29 := by
  rw [q37]
  exact subset_convexHull ℝ _ ⟨(i, b), rfl⟩

theorem q87 (s : Fin 5) (i : Fin 3) (b : Bool) :
    q25 i b ∈ q54 s ↔
    (if s.val < 3 then i.val ≠ s.val else b = decide (s.val = 4)) := by
  change q25 i b ∈ q29 ∧ ⟪q52 s, q25 i b⟫_ℝ = q53 s ↔ _
  simp only [q86, true_and]
  fin_cases s <;> fin_cases i <;> cases b <;>
    norm_num [q52, q53, q55, q25, Fin.ext_iff, q22.ne', Ne.symm q22.ne'] <;>
    nlinarith [q23, q22]

def q88 (i : Fin 3) : Fin 4 → Fin 3 × Bool :=
  ![![(1, true), (2, true), (2, false), (1, false)],
    ![(0, true), (2, true), (2, false), (0, false)],
    ![(0, true), (1, true), (1, false), (0, false)]] i

theorem q89 (s : Fin 3) :
    q26 ∩ q54 (Fin.castLE (by decide : 3 ≤ 5) s) =
      range (fun j => q25 (q88 s j).1 (q88 s j).2) := by
  ext x
  constructor
  · rintro ⟨⟨⟨i, b⟩, rfl⟩, hx⟩
    have h := (q87 (Fin.castLE (by decide : 3 ≤ 5) s) i b).mp hx
    simp only [mem_range]
    fin_cases s <;> fin_cases i <;> cases b <;>
      norm_num [Fin.castLE] at h <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨q88 s j, rfl⟩, ?_⟩
    apply (q87 _ _ _).mpr
    fin_cases s <;> fin_cases j <;> decide

theorem q90 (b : Bool) :
    q26 ∩ q54 (if b then 4 else 3) = range (fun j => q25 j b) := by
  ext x
  constructor
  · rintro ⟨⟨⟨i, d⟩, rfl⟩, hx⟩
    have h := (q87 (if b then 4 else 3) i d).mp hx
    cases b <;> cases d <;> fin_cases i <;> norm_num at h <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨(i, b), rfl⟩, (q87 _ _ _).mpr ?_⟩
    cases b <;> fin_cases i <;> decide

def q91 (m : ℕ) (c u v : E 3) (j : Fin m) : E 3 :=
  c + Real.cos (2 * Real.pi * j.val / m) • u + Real.sin (2 * Real.pi * j.val / m) • v

theorem q92 (b : Bool) (i : Fin 3) :
    q91 3 (q24 0 0 (if b then k else -k)) (q24 2 0 0) (q24 0 2 0) i = q25 i b := by
  have h₁ : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have h₂ : 2 * Real.pi * (2 : ℝ) / 3 = 2 * Real.pi - (Real.pi - Real.pi / 3) := by ring
  fin_cases i <;>
    apply PiLp.ext <;> intro j <;> fin_cases j <;>
    norm_num [q91, q25, q24, Matrix.cons_val_two, h₁, h₂, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, k]

theorem q93 (b : Bool) : RegularPolygon (q54 (if b then 4 else 3)) := by
  refine ⟨3, q24 0 0 (if b then k else -k), q24 2 0 0, q24 0 2 0, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    have hz := congrArg (fun x : E 3 => x 0) h
    norm_num at hz
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_three]
  · norm_num [q55]
  · rw [q70, q90]
    exact congrArg (fun f : Fin 3 → E 3 => convexHull ℝ (range f)) (funext (q92 b)).symm

def q94 (i : Fin 3) : E 3 :=
  ![q24 (-1) 0 0, q24 (1/2) (-k/2) 0, q24 (1/2) (k/2) 0] i

def q95 (i : Fin 3) : E 3 :=
  ![q24 0 k k, q24 (3/2) (k/2) k, q24 (3/2) (-k/2) k] i

def q96 (i : Fin 3) : E 3 :=
  ![q24 0 (-k) k, q24 (-3/2) (-k/2) k, q24 (-3/2) (k/2) k] i

theorem q97 (i : Fin 3) (j : Fin 4) :
    q91 4 (q94 i) (q95 i) (q96 i) j =
      q25 (q88 i j).1 (q88 i j).2 := by
  have h₁ : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  have h₂ : 2 * Real.pi * (2 : ℝ) / 4 = Real.pi := by ring
  have h₃ : 2 * Real.pi * (3 : ℝ) / 4 = 2 * Real.pi - Real.pi / 2 := by ring
  have hh : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  fin_cases i <;> fin_cases j <;>
    apply PiLp.ext <;> intro l <;> fin_cases l <;>
    norm_num [q91, q88, q94, q95, q96, q25, q24, Matrix.cons_val_two,
      h₁, h₂, h₃, hh, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub] <;> ring

theorem q98 (i : Fin 3) :
    RegularPolygon (q54 (Fin.castLE (by decide : 3 ≤ 5) i)) := by
  refine ⟨4, q94 i, q95 i, q96 i, by decide, ?_, ?_, ?_, ?_⟩
  · intro h
    have hz := congrArg (fun x : E 3 => x 2) h
    have : k = 0 := by fin_cases i <;> simpa [q95] using hz
    exact q22.ne' this
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    fin_cases i <;> simp [q95, q96, Fin.sum_univ_three] <;> ring
  · fin_cases i <;> simp [q95, q96, q55] <;> nlinarith [q23]
  · rw [q70, q89]
    exact congrArg (fun f : Fin 4 → E 3 => convexHull ℝ (range f))
      (funext (q97 i)).symm

theorem q99 : Semiregular q29 := by
  refine ⟨q84, fun F hF => ?_⟩
  rw [if_pos rfl]
  obtain ⟨i, rfl⟩ := q68 hF
  fin_cases i
  · exact q98 0
  · exact q98 1
  · exact q98 2
  · exact q93 false
  · exact q93 true

theorem q100 : Bornology.IsBounded q29 := by
  rw [q37]
  exact ((finite_range (fun a : Fin 3 × Bool => q25 a.1 a.2)).isCompact_convexHull ℝ).isBounded

end

end OMA.S_mo_319139

open OMA.S_mo_319139

theorem OMA.solution : type_of% @OMA.S_mo_319139.main := by
  refine ⟨fun _ S _ _ => q10 S, ?_, ?_⟩
  · intro n S hn hb hfix _ _ hP
    have hc : Convex ℝ S := by
      obtain ⟨A, rfl⟩ := hP.1
      exact convex_convexHull ℝ _
    have hn' : 0 < n := by omega
    have hinc (h : VertexFacetTransitive S) : IrreducibleAction S :=
      (q10 S).mpr ⟨hn', q21 hP hb hn' h⟩
    exact ⟨fun h => hinc (q18 hc hfix h), hinc⟩
  · exact ⟨3, q29, by decide, q100, q48, q85, q66,
      q65, q99, q51⟩
