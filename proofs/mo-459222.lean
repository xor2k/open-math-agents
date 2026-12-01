import OMAStatements.S_mo_459222

/-!
Equivalence of normalized positive-definite group functions with positive normalized functionals
on the complex group algebra and cyclic unitary representations via the Gelfand-Naimark-Segal
construction.
-/

namespace MO459222

open OMA.S_mo_459222

/-- Sesquilinear form on finitely supported complex functions on a group induced by `φ`. -/
noncomputable def pdForm {G : Type} [Group G] (φ : G → ℂ) (f g : G →₀ ℂ) : ℂ :=
  f.sum fun x a => g.sum fun y b => star a * b * φ (x⁻¹ * y)

lemma pdForm_zero_left {G : Type} [Group G] (φ : G → ℂ) (g : G →₀ ℂ) :
    pdForm φ 0 g = 0 := by
  simp [pdForm]

lemma pdForm_zero_right {G : Type} [Group G] (φ : G → ℂ) (f : G →₀ ℂ) :
    pdForm φ f 0 = 0 := by
  simp [pdForm]

lemma pdForm_add_left {G : Type} [Group G] (φ : G → ℂ) (f₁ f₂ g : G →₀ ℂ) :
    pdForm φ (f₁ + f₂) g = pdForm φ f₁ g + pdForm φ f₂ g := by
  unfold pdForm
  rw [Finsupp.sum_add_index']
  · intro x
    simp
  · intro x b₁ b₂
    simp only [star_add, add_mul, Finsupp.sum_add]

lemma pdForm_add_right {G : Type} [Group G] (φ : G → ℂ) (f g₁ g₂ : G →₀ ℂ) :
    pdForm φ f (g₁ + g₂) = pdForm φ f g₁ + pdForm φ f g₂ := by
  unfold pdForm
  simp only [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [Finsupp.sum_add_index']
  · intro y; simp
  · intro y b₁ b₂; simp [mul_add, add_mul]

lemma pdForm_smul_left {G : Type} [Group G] (φ : G → ℂ) (r : ℂ) (f g : G →₀ ℂ) :
    pdForm φ (r • f) g = star r * pdForm φ f g := by
  unfold pdForm
  rw [Finsupp.sum_smul_index']
  · simp only [star_mul', smul_eq_mul, mul_assoc, Finsupp.mul_sum]
  · intro x; simp

lemma pdForm_single_single {G : Type} [Group G] (φ : G → ℂ) (x y : G) (a b : ℂ) :
    pdForm φ (Finsupp.single x a) (Finsupp.single y b) = star a * b * φ (x⁻¹ * y) := by
  unfold pdForm
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]

lemma pdForm_sum_left {G : Type} [Group G] (φ : G → ℂ) {ι : Type*} (s : Finset ι)
    (F : ι → G →₀ ℂ) (g : G →₀ ℂ) :
    pdForm φ (∑ i ∈ s, F i) g = ∑ i ∈ s, pdForm φ (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pdForm_zero_left]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, pdForm_add_left, ih, Finset.sum_insert hi]

lemma pdForm_sum_right {G : Type} [Group G] (φ : G → ℂ) {ι : Type*} (s : Finset ι)
    (f : G →₀ ℂ) (F : ι → G →₀ ℂ) :
    pdForm φ f (∑ i ∈ s, F i) = ∑ i ∈ s, pdForm φ f (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pdForm_zero_right]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, pdForm_add_right, ih, Finset.sum_insert hi]

lemma pdForm_sum_single {G : Type} [Group G] (φ : G → ℂ) {n : ℕ}
    (g : Fin n → G) (c : Fin n → ℂ) :
    pdForm φ (∑ i : Fin n, Finsupp.single (g i) (c i))
        (∑ j : Fin n, Finsupp.single (g j) (c j)) =
      ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * φ ((g i)⁻¹ * g j) := by
  rw [pdForm_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pdForm_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact pdForm_single_single φ (g i) (g j) (c i) (c j)

lemma positiveDefinite_iff_finsupp {G : Type} [Group G] (φ : G → ℂ) :
    PositiveDefinite φ ↔
      ∀ b : G →₀ ℂ, (pdForm φ b b).im = 0 ∧ 0 ≤ (pdForm φ b b).re := by
  constructor
  · intro hpd b
    let e : Fin b.support.card ≃ b.support := b.support.equivFin.symm
    have hval := hpd b.support.card (fun i => (e i).val) (fun i => b (e i).val)
    dsimp only at hval
    have hpd_eq :
        pdForm φ b b =
          ∑ i : Fin b.support.card, ∑ j : Fin b.support.card,
            star (b (e i).val) * b (e j).val * φ ((e i).val⁻¹ * (e j).val) := by
      unfold pdForm Finsupp.sum
      rw [← Finset.sum_coe_sort b.support]
      rw [← Fintype.sum_equiv e _ (fun x => ∑ y ∈ b.support, star (b x.val) * b y * φ (x.val⁻¹ * y))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort b.support]
      exact (Fintype.sum_equiv e _
        (fun y => star (b (e i).val) * b y.val * φ ((e i).val⁻¹ * y.val))
        (fun _ => rfl)).symm
    rw [hpd_eq]
    exact hval
  · intro hb n g c
    have hval := hb (∑ i : Fin n, Finsupp.single (g i) (c i))
    rw [pdForm_sum_single] at hval
    exact hval

lemma pd_conj_symm {G : Type} [Group G] {φ : G → ℂ}
    (hpd : PositiveDefinite φ) (hφ1 : φ 1 = 1) (g : G) :
    star (φ g) = φ g⁻¹ := by
  have h1 := hpd 2 ![1, g] ![1, 1]
  have h2 := hpd 2 ![1, g] ![1, Complex.I]
  dsimp only at h1 h2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    inv_one, one_mul, mul_one, inv_mul_cancel, hφ1, star_one] at h1 h2
  have him : (φ g).im + (φ g⁻¹).im = 0 := by
    have := h1.1
    simp only [Complex.add_im, Complex.one_im] at this
    linarith
  have hre : (φ g).re - (φ g⁻¹).re = 0 := by
    have := h2.1
    have hI : star Complex.I = -Complex.I := by
      rw [Complex.star_def, Complex.conj_I]
    rw [hI] at this
    have hmul : (-Complex.I) * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hmul] at this
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im] at this
    linarith
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re]
    linarith
  · rw [Complex.star_def, Complex.conj_im]
    linarith

lemma pd_conj_symm_pair {G : Type} [Group G] {φ : G → ℂ}
    (hpd : PositiveDefinite φ) (hφ1 : φ 1 = 1) (x y : G) :
    star (φ (y⁻¹ * x)) = φ (x⁻¹ * y) := by
  rw [pd_conj_symm hpd hφ1, mul_inv_rev, inv_inv]

/-- Candidate linear functional on the complex group algebra extending `φ`. -/
noncomputable def mkFunctional {G : Type} [Group G] (φ : G → ℂ) :
    MonoidAlgebra ℂ G →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ φ) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

lemma mkFunctional_single {G : Type} [Group G] (φ : G → ℂ) (g : G) (r : ℂ) :
    mkFunctional φ (MonoidAlgebra.single g r) = r * φ g := by
  simp [mkFunctional, MonoidAlgebra.coeffLinearEquiv_apply, Finsupp.linearCombination_single,
    smul_eq_mul]

lemma mkFunctional_one {G : Type} [Group G] {φ : G → ℂ} (hφ1 : φ 1 = 1) :
    mkFunctional φ 1 = 1 := by
  rw [MonoidAlgebra.one_def, mkFunctional_single, one_mul, hφ1]

lemma monoidAlgebra_single_eq_smul {G : Type} (g : G) (r : ℂ) :
    MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℂ) := by
  rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma functional_eq_mkFunctional {G : Type} [Group G] {φ : G → ℂ}
    (ω : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ)
    (hω : ∀ g, ω (MonoidAlgebra.single g 1) = φ g) :
    ω = mkFunctional φ := by
  have hsingle : ∀ (g : G) (r : ℂ), ω (MonoidAlgebra.single g r) = mkFunctional φ (MonoidAlgebra.single g r) := by
    intro g r
    rw [monoidAlgebra_single_eq_smul, map_smul, map_smul, hω g, mkFunctional_single, one_mul,
      smul_eq_mul]
  let ω' : (G →₀ ℂ) →ₗ[ℂ] ℂ := ω ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap
  let m' : (G →₀ ℂ) →ₗ[ℂ] ℂ := (mkFunctional φ) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap
  have hlin : ω' = m' := by
    apply Finsupp.lhom_ext'
    intro g
    ext
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Finsupp.lsingle_apply, ω', m']
    exact hsingle g 1
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun hlin ((MonoidAlgebra.coeffLinearEquiv ℂ) x)
  simpa [ω', m'] using hx

lemma functional_aStar_mul_a {G : Type} [Group G] {φ : G → ℂ}
    (ω : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ)
    (hω : ∀ g, ω (MonoidAlgebra.single g 1) = φ g)
    (b : G →₀ ℂ) :
    let a : MonoidAlgebra ℂ G := ∑ g ∈ b.support, MonoidAlgebra.single g (b g)
    let aStar : MonoidAlgebra ℂ G := ∑ g ∈ b.support, MonoidAlgebra.single g⁻¹ (star (b g))
    ω (aStar * a) = pdForm φ b b := by
  intro a aStar
  have hsingle : ∀ (g : G) (r : ℂ), ω (MonoidAlgebra.single g r) = r * φ g := by
    intro g r
    rw [monoidAlgebra_single_eq_smul, map_smul, hω g, smul_eq_mul]
  have hmul :
      aStar * a =
        ∑ x ∈ b.support, ∑ y ∈ b.support,
          MonoidAlgebra.single (x⁻¹ * y) (star (b x) * b y) := by
    dsimp only [aStar, a]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact MonoidAlgebra.single_mul_single x⁻¹ y (star (b x)) (b y)
  rw [hmul, map_sum]
  unfold pdForm Finsupp.sum
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact hsingle (x⁻¹ * y) (star (b x) * b y)

lemma positiveDefinite_iff_existsUnique_functional {G : Type} [Group G] {φ : G → ℂ}
    (hφ1 : φ 1 = 1) :
    PositiveDefinite φ ↔
      ∃! ω : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ,
        ω 1 = 1 ∧
        (∀ b : G →₀ ℂ,
          let a : MonoidAlgebra ℂ G := ∑ g ∈ b.support, MonoidAlgebra.single g (b g)
          let aStar : MonoidAlgebra ℂ G := ∑ g ∈ b.support, MonoidAlgebra.single g⁻¹ (star (b g))
          (ω (aStar * a)).im = 0 ∧ 0 ≤ (ω (aStar * a)).re) ∧
        ∀ g, ω (MonoidAlgebra.single g 1) = φ g := by
  rw [positiveDefinite_iff_finsupp]
  constructor
  · intro hb
    refine ⟨mkFunctional φ, ⟨mkFunctional_one hφ1, ?_, fun g => ?_⟩, ?_⟩
    · intro b
      dsimp only
      rw [functional_aStar_mul_a (mkFunctional φ) (fun g => by rw [mkFunctional_single, one_mul]) b]
      exact hb b
    · rw [mkFunctional_single, one_mul]
    · intro ω ⟨_, _, hωg⟩
      exact functional_eq_mkFunctional ω hωg
  · rintro ⟨ω, ⟨_, hωpos, hωg⟩, _⟩ b
    have hpos := hωpos b
    dsimp only at hpos
    rw [functional_aStar_mul_a ω hωg b] at hpos
    exact hpos

lemma hasCyclicRepresentation_to_positiveDefinite {G : Type} [Group G] {φ : G → ℂ}
    (hrep : HasCyclicRepresentation φ) : PositiveDefinite φ := by
  rcases hrep with ⟨V, normed, hilbert, hcomp, ρ, v, hρ1, hρmul, hv, hdense, hφ⟩
  let _ := normed
  let _ := hilbert
  have hinner : ∀ x y : G, φ (x⁻¹ * y) = inner ℂ (ρ x v) (ρ y v) := by
    intro x y
    rw [hφ (x⁻¹ * y), ← (ρ x).inner_map_map v (ρ (x⁻¹ * y) v),
      ← LinearIsometryEquiv.trans_apply, ← hρmul, mul_inv_cancel_left]
  intro n g c
  let w : V := ∑ i : Fin n, c i • ρ (g i) v
  have hval :
      (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * φ ((g i)⁻¹ * g j)) = inner ℂ w w := by
    dsimp only [w]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, hinner (g i) (g j)]
    simp only [RCLike.star_def]
    ring
  dsimp only
  rw [hval]
  exact ⟨inner_self_im (𝕜 := ℂ) w, (inner_self_nonneg (𝕜 := ℂ) : 0 ≤ (inner ℂ w w).re)⟩

lemma pdForm_conj_symm {G : Type} [Group G] {φ : G → ℂ}
    (hpd : PositiveDefinite φ) (hφ1 : φ 1 = 1) (f g : G →₀ ℂ) :
    starRingEnd ℂ (pdForm φ g f) = pdForm φ f g := by
  unfold pdForm
  rw [Finsupp.sum_comm]
  simp only [map_finsuppSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [map_mul, ← Complex.star_def, star_star, pd_conj_symm_pair hpd hφ1 x y]
  ring

lemma pdForm_mapDomain {G : Type} [Group G] (φ : G → ℂ) (g : G) (f₁ f₂ : G →₀ ℂ) :
    pdForm φ (Finsupp.mapDomain (g * ·) f₁) (Finsupp.mapDomain (g * ·) f₂) = pdForm φ f₁ f₂ := by
  unfold pdForm
  have hinj : Function.Injective (fun x : G => g * x) := fun _ _ h => mul_left_cancel h
  rw [Finsupp.sum_mapDomain_index_inj hinj]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [Finsupp.sum_mapDomain_index_inj hinj]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  have hinv : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [hinv]

/-- Pre-Hilbert space wrapper on finitely supported functions for the GNS construction. -/
structure GNSPre {G : Type} [Group G] (φ : G → ℂ) (_hpd : PositiveDefinite φ)
    (_hφ1 : φ 1 = 1) : Type where
  toFinsupp : G →₀ ℂ

section GNS

variable {G : Type} [Group G] {φ : G → ℂ} (hpd : PositiveDefinite φ) (hφ1 : φ 1 = 1)

lemma GNSPre.ext {f g : GNSPre φ hpd hφ1} (h : f.toFinsupp = g.toFinsupp) : f = g := by
  cases f
  cases g
  simp only [GNSPre.mk.injEq]
  exact h

noncomputable instance : Zero (GNSPre φ hpd hφ1) := ⟨⟨0⟩⟩
noncomputable instance : Add (GNSPre φ hpd hφ1) := ⟨fun f g => ⟨f.toFinsupp + g.toFinsupp⟩⟩
noncomputable instance : Neg (GNSPre φ hpd hφ1) := ⟨fun f => ⟨-f.toFinsupp⟩⟩
noncomputable instance : Sub (GNSPre φ hpd hφ1) := ⟨fun f g => ⟨f.toFinsupp - g.toFinsupp⟩⟩
noncomputable instance : SMul ℕ (GNSPre φ hpd hφ1) := ⟨fun n f => ⟨n • f.toFinsupp⟩⟩
noncomputable instance : SMul ℤ (GNSPre φ hpd hφ1) := ⟨fun n f => ⟨n • f.toFinsupp⟩⟩
noncomputable instance : SMul ℂ (GNSPre φ hpd hφ1) := ⟨fun c f => ⟨c • f.toFinsupp⟩⟩

noncomputable instance : AddCommGroup (GNSPre φ hpd hφ1) :=
  Function.Injective.addCommGroup GNSPre.toFinsupp
    (fun _ _ h => GNSPre.ext hpd hφ1 h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

noncomputable instance : Module ℂ (GNSPre φ hpd hφ1) :=
  Function.Injective.module ℂ
    { toFun := GNSPre.toFinsupp
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ h => GNSPre.ext hpd hφ1 h)
    (fun _ _ => rfl)

noncomputable instance instPreInnerGNSPre :
    PreInnerProductSpace.Core ℂ (GNSPre φ hpd hφ1) where
  inner f g := pdForm φ f.toFinsupp g.toFinsupp
  conj_inner_symm f g := pdForm_conj_symm hpd hφ1 f.toFinsupp g.toFinsupp
  re_inner_nonneg f :=
    ((positiveDefinite_iff_finsupp φ).mp hpd f.toFinsupp).2
  add_left f₁ f₂ g := pdForm_add_left φ f₁.toFinsupp f₂.toFinsupp g.toFinsupp
  smul_left f g r := by
    change pdForm φ (r • f.toFinsupp) g.toFinsupp = starRingEnd ℂ r * pdForm φ f.toFinsupp g.toFinsupp
    rw [pdForm_smul_left, ← Complex.star_def]

noncomputable instance instSeminormedGNSPre :
    SeminormedAddCommGroup (GNSPre φ hpd hφ1) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

noncomputable instance instInnerProductGNSPre :
    InnerProductSpace ℂ (GNSPre φ hpd hφ1) :=
  InnerProductSpace.ofCore _

/-- Left regular action on the pre-Hilbert space `GNSPre`. -/
noncomputable def preAct (g : G) :
    GNSPre φ hpd hφ1 ≃ₗ[ℂ] GNSPre φ hpd hφ1 where
  toFun f := ⟨Finsupp.mapDomain (g * ·) f.toFinsupp⟩
  map_add' _ _ := GNSPre.ext hpd hφ1 Finsupp.mapDomain_add
  map_smul' r f := GNSPre.ext hpd hφ1 (Finsupp.mapDomain_smul r f.toFinsupp)
  invFun f := ⟨Finsupp.mapDomain (g⁻¹ * ·) f.toFinsupp⟩
  left_inv f := by
    apply GNSPre.ext
    dsimp only
    rw [← Finsupp.mapDomain_comp]
    have hcomp : ((fun x : G => g⁻¹ * x) ∘ fun x : G => g * x) = id := by
      ext x; simp
    rw [hcomp, Finsupp.mapDomain_id]
  right_inv f := by
    apply GNSPre.ext
    dsimp only
    rw [← Finsupp.mapDomain_comp]
    have hcomp : ((fun x : G => g * x) ∘ fun x : G => g⁻¹ * x) = id := by
      ext x; simp
    rw [hcomp, Finsupp.mapDomain_id]

lemma preAct_single (g x : G) (r : ℂ) :
    preAct hpd hφ1 g ⟨Finsupp.single x r⟩ = ⟨Finsupp.single (g * x) r⟩ := by
  apply GNSPre.ext
  exact Finsupp.mapDomain_single

lemma preAct_one (f : GNSPre φ hpd hφ1) :
    preAct hpd hφ1 1 f = f := by
  apply GNSPre.ext
  dsimp only [preAct, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (fun x : G => (1 : G) * x) = id := by
    ext x; simp
  rw [h1, Finsupp.mapDomain_id]

lemma preAct_mul (g h : G) (f : GNSPre φ hpd hφ1) :
    preAct hpd hφ1 (g * h) f = preAct hpd hφ1 g (preAct hpd hφ1 h f) := by
  apply GNSPre.ext
  dsimp only [preAct, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finsupp.mapDomain_comp]
  have hmul : (fun x : G => (g * h) * x) = ((fun x : G => g * x) ∘ fun x : G => h * x) := by
    ext x; simp [mul_assoc]
  rw [hmul]

lemma preAct_inner (g : G) (f₁ f₂ : GNSPre φ hpd hφ1) :
    inner ℂ (preAct hpd hφ1 g f₁) (preAct hpd hφ1 g f₂) = inner ℂ f₁ f₂ :=
  pdForm_mapDomain φ g f₁.toFinsupp f₂.toFinsupp

lemma preAct_norm (g : G) (f : GNSPre φ hpd hφ1) :
    ‖(UniformSpace.Completion.toComplₗᵢ :
      GNSPre φ hpd hφ1 →ₗᵢ[ℂ] UniformSpace.Completion (GNSPre φ hpd hφ1)).toLinearMap
        (preAct hpd hφ1 g f)‖ =
    ‖(UniformSpace.Completion.toComplₗᵢ :
      GNSPre φ hpd hφ1 →ₗᵢ[ℂ] UniformSpace.Completion (GNSPre φ hpd hφ1)).toLinearMap f‖ := by
  simp only [LinearIsometry.coe_toLinearMap, UniformSpace.Completion.coe_toComplₗᵢ,
    UniformSpace.Completion.norm_coe]
  have hsq : ‖preAct hpd hφ1 g f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), preAct_inner]
  nlinarith [norm_nonneg (preAct hpd hφ1 g f), norm_nonneg f]

include hpd hφ1 in
lemma positiveDefinite_to_hasCyclicRepresentation :
    HasCyclicRepresentation φ := by
  let V : Type := UniformSpace.Completion (GNSPre φ hpd hφ1)
  let e : GNSPre φ hpd hφ1 →ₗ[ℂ] V :=
    (UniformSpace.Completion.toComplₗᵢ : GNSPre φ hpd hφ1 →ₗᵢ[ℂ] V).toLinearMap
  have he_dense : DenseRange e := UniformSpace.Completion.denseRange_coe
  let ρ : G → V ≃ₗᵢ[ℂ] V := fun g =>
    (preAct hpd hφ1 g).extendOfIsometry e e he_dense he_dense (preAct_norm hpd hφ1 g)
  have hρ_coe : ∀ (g : G) (f : GNSPre φ hpd hφ1),
      ρ g (e f) = e (preAct hpd hφ1 g f) := fun g f =>
    LinearEquiv.extendOfIsometry_eq (preAct hpd hφ1 g) e e he_dense he_dense
      (preAct_norm hpd hφ1 g) f
  let v : V := e ⟨Finsupp.single (1 : G) (1 : ℂ)⟩
  refine ⟨V, inferInstance, inferInstance, inferInstance, ρ, v, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (ρ 1).continuous continuous_id) ?_
    intro f
    change ρ 1 (e f) = e f
    rw [hρ_coe, preAct_one]
  · intro g h
    ext x
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (ρ (g * h)).continuous ((ρ h).trans (ρ g)).continuous) ?_
    intro f
    change ρ (g * h) (e f) = ρ g (ρ h (e f))
    rw [hρ_coe, preAct_mul, ← hρ_coe, ← hρ_coe]
  · have hvsq : ‖v‖ ^ 2 = 1 := by
      dsimp only [v, e]
      simp only [LinearIsometry.coe_toLinearMap, UniformSpace.Completion.coe_toComplₗᵢ]
      rw [UniformSpace.Completion.norm_coe, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      change (pdForm φ (Finsupp.single 1 1) (Finsupp.single 1 1)).re = 1
      rw [pdForm_single_single, star_one, one_mul, one_mul, inv_one, one_mul, hφ1,
        Complex.one_re]
    nlinarith [norm_nonneg v]
  · have hρv : ∀ g : G, ρ g v = e ⟨Finsupp.single g (1 : ℂ)⟩ := by
      intro g
      dsimp only [v]
      rw [hρ_coe, preAct_single, mul_one]
    have hsub : Set.range e ⊆ (Submodule.span ℂ (Set.range fun g => ρ g v) : Set V) := by
      rintro _ ⟨f, rfl⟩
      have hf : f = ∑ g ∈ f.toFinsupp.support,
          f.toFinsupp g • (⟨Finsupp.single g (1 : ℂ)⟩ : GNSPre φ hpd hφ1) := by
        apply GNSPre.ext
        have hsum : ∀ (s : Finset G) (F : G → GNSPre φ hpd hφ1),
            (∑ g ∈ s, F g).toFinsupp = ∑ g ∈ s, (F g).toFinsupp := by
          intro s F
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              change (F a).toFinsupp + (∑ g ∈ s, F g).toFinsupp =
                (F a).toFinsupp + ∑ g ∈ s, (F g).toFinsupp
              rw [ih]
        rw [hsum]
        nth_rw 1 [← Finsupp.sum_single f.toFinsupp]
        unfold Finsupp.sum
        refine Finset.sum_congr rfl fun g _ => ?_
        change Finsupp.single g (f.toFinsupp g) = f.toFinsupp g • Finsupp.single g (1 : ℂ)
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hef : e f = ∑ g ∈ f.toFinsupp.support,
          f.toFinsupp g • e ⟨Finsupp.single g (1 : ℂ)⟩ := by
        calc e f = e (∑ g ∈ f.toFinsupp.support,
              f.toFinsupp g • (⟨Finsupp.single g (1 : ℂ)⟩ : GNSPre φ hpd hφ1)) :=
              congrArg e hf
          _ = ∑ g ∈ f.toFinsupp.support,
              f.toFinsupp g • e ⟨Finsupp.single g (1 : ℂ)⟩ := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun g _ => map_smul e _ _
      rw [hef]
      refine Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ ?_
      rw [← hρv g]
      exact Submodule.subset_span ⟨g, rfl⟩
    exact he_dense.mono hsub
  · intro g
    have hρv : ρ g v = e ⟨Finsupp.single g (1 : ℂ)⟩ := by
      dsimp only [v]
      rw [hρ_coe, preAct_single, mul_one]
    rw [hρv]
    dsimp only [v, e]
    simp only [LinearIsometry.coe_toLinearMap, UniformSpace.Completion.coe_toComplₗᵢ]
    rw [UniformSpace.Completion.inner_coe]
    change φ g = pdForm φ (Finsupp.single (1 : G) (1 : ℂ)) (Finsupp.single g (1 : ℂ))
    rw [pdForm_single_single, star_one, one_mul, one_mul, inv_one, one_mul]

end GNS

lemma positiveDefinite_iff_hasCyclicRepresentation {G : Type} [Group G] {φ : G → ℂ}
    (hφ1 : φ 1 = 1) :
    PositiveDefinite φ ↔ HasCyclicRepresentation φ :=
  ⟨fun hpd => positiveDefinite_to_hasCyclicRepresentation hpd hφ1,
    hasCyclicRepresentation_to_positiveDefinite⟩

end MO459222

theorem OMA.solution : type_of% @OMA.S_mo_459222.main := by
  intro G _ φ hφ1
  exact ⟨MO459222.positiveDefinite_iff_existsUnique_functional hφ1,
    MO459222.positiveDefinite_iff_hasCyclicRepresentation hφ1⟩
