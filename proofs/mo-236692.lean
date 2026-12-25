import OMAStatements.S_mo_236692
import Mathlib

open AlgebraicGeometry CategoryTheory Diffeology OMA.S_mo_236692 Opposite
open scoped ContDiff Topology

namespace Aux236692

/-! ### Values -/

lemma value₀_eq {X : Scheme.{0}} {s : SpecR ⟶ X} {U : X.Opens} (h : Lies s U) (f : Γ(X, U)) :
    value₀ s U f = value s U h f := dif_pos h

/-- the value as a ring homomorphism -/
noncomputable def valueHom {X : Scheme.{0}} (s : SpecR ⟶ X) (U : X.Opens) (h : Lies s U) :
    Γ(X, U) →+* ℝ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom.hom.comp (s.appLE U ⊤ h).hom

lemma value_eq {X : Scheme.{0}} (s : SpecR ⟶ X) (U : X.Opens) (h : Lies s U) (f : Γ(X, U)) :
    value s U h f = valueHom s U h f := rfl

lemma value_res {X : Scheme.{0}} (s : SpecR ⟶ X) {U V : X.Opens} (i : V ≤ U) (h : Lies s V)
    (h' : Lies s U) (f : Γ(X, U)) :
    value s V h (X.presheaf.map (homOfLE i).op f) = value s U h' f := by
  have := s.map_appLE (U := V) (V := ⊤) h (homOfLE i).op
  exact congrArg (fun g => (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom (g f)) this

lemma lies_mono {X : Scheme.{0}} {s : SpecR ⟶ X} {U V : X.Opens} (i : V ≤ U) (h : Lies s V) :
    Lies s U := h.trans fun _ hx => i hx

lemma lies_iff {X : Scheme.{0}} (s : SpecR ⟶ X) (U : X.Opens) (x : SpecR) :
    Lies s U ↔ s x ∈ U := by
  constructor
  · intro h
    exact h (show x ∈ (⊤ : SpecR.Opens) from trivial)
  · intro h y _
    haveI : Subsingleton SpecR := inferInstanceAs (Subsingleton (PrimeSpectrum ℝ))
    rw [Subsingleton.elim y x]
    exact h

lemma value_comp {X Y : Scheme.{0}} (s : SpecR ⟶ X) (g : X ⟶ Y) (V : Y.Opens)
    (h : Lies (s ≫ g) V) (h' : Lies s (g ⁻¹ᵁ V)) (f : Γ(Y, V)) :
    value (s ≫ g) V h f = value s (g ⁻¹ᵁ V) h' (g.app V f) := by
  have := Scheme.Hom.comp_appLE s g V ⊤ h
  exact congrArg (fun k => (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom (k f)) this

lemma lies_basicOpen {X : Scheme.{0}} (s : SpecR ⟶ X) (f : Γ(X, ⊤)) (h : Lies s ⊤) :
    Lies s (X.basicOpen f) ↔ value s ⊤ h f ≠ 0 := by
  constructor
  · intro hb hz
    have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) :=
      RingedSpace.isUnit_res_basicOpen _ f
    have := hu.map (valueHom s _ hb)
    rw [← value_eq, value_res s (X.basicOpen_le f) hb h, hz] at this
    exact not_isUnit_zero this
  · intro hv
    have h1 : IsUnit (s.appLE ⊤ ⊤ h f) := by
      have h2 : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom (s.appLE ⊤ ⊤ h f)) :=
        isUnit_iff_ne_zero.2 hv
      have := h2.map (Scheme.ΓSpecIso (CommRingCat.of ℝ)).inv.hom
      have e : (Scheme.ΓSpecIso (CommRingCat.of ℝ)).inv
        ((Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom (s.appLE ⊤ ⊤ h f)) = s.appLE ⊤ ⊤ h f :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom_inv_id _
      rwa [← e]
    have h3 : IsUnit (s.app ⊤ f) := by
      rw [Scheme.Hom.app_eq_appLE]
      exact h1
    change ⊤ ≤ s ⁻¹ᵁ (X.basicOpen f)
    rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ h3]
    exact le_rfl

/-! ### The diffeology -/

/-- plots defined on an open subset -/
def On (X : Over SpecR) {n : ℕ} (w : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → Pts X) : Prop :=
  ∀ (U : X.left.Opens) (f : Γ(X.left, U)),
    IsOpen (w ∩ {u | Lies (p u).left U}) ∧
      ContDiffOn ℝ ∞ (fun u => value₀ (p u).left U f) (w ∩ {u | Lies (p u).left U})

lemma on_univ (X : Over SpecR) {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → Pts X) :
    On X Set.univ p ↔ SmoothFamily X p := by
  simp only [On, SmoothFamily, Set.univ_inter]

lemma on_congr (X : Over SpecR) {n : ℕ} {w : Set (EuclideanSpace ℝ (Fin n))}
    {p q : EuclideanSpace ℝ (Fin n) → Pts X} (h : Set.EqOn p q w) (hp : On X w p) : On X w q := by
  intro U f
  have e : w ∩ {u | Lies (q u).left U} = w ∩ {u | Lies (p u).left U} := by
    ext u
    constructor
    · rintro ⟨hu, hl⟩
      refine ⟨hu, ?_⟩
      change Lies (p u).left U
      rw [h hu]; exact hl
    · rintro ⟨hu, hl⟩
      refine ⟨hu, ?_⟩
      change Lies (q u).left U
      rw [← h hu]; exact hl
  rw [e]
  refine ⟨(hp U f).1, (hp U f).2.congr fun u hu => ?_⟩
  change value₀ (q u).left U f = value₀ (p u).left U f
  rw [h hu.1]

noncomputable def D (X : Over SpecR) : DiffeologicalSpace (Pts X) :=
  DiffeologicalSpace.ofCorePlotsOn
    { isPlotOn := fun {_ w} _ p => On X w p
      isPlotOn_congr := fun _ _ _ h => ⟨on_congr X h, on_congr X h.symm⟩
      isPlot := fun p => SmoothFamily X p
      isPlotOn_univ := on_univ X _
      isPlot_const := fun x U f => by
        refine ⟨?_, contDiffOn_const⟩
        by_cases h : Lies x.left U
        · simp [h]
        · simp [h]
      isPlotOn_reparam := fun {n m w v hw} hv {p g} h hp hg U f => by
        have e : v ∩ {u | Lies ((p ∘ g) u).left U} = v ∩ g ⁻¹' (w ∩ {u | Lies (p u).left U}) := by
          ext u
          exact ⟨fun hu => ⟨hu.1, h hu.1, hu.2⟩, fun hu => ⟨hu.1, hu.2.2⟩⟩
        rw [e]
        refine ⟨hg.continuousOn.isOpen_inter_preimage hv (hp U f).1, ?_⟩
        exact (hp U f).2.comp (hg.mono Set.inter_subset_left) fun u hu => hu.2
      locality := fun {n w} hw {p} hp U f => by
        constructor
        · rw [isOpen_iff_mem_nhds]
          rintro u ⟨huw, hu⟩
          obtain ⟨v, hv, huv, hpv⟩ := hp u huw
          have h1 := ((hpv U f).1.inter hw).mem_nhds ⟨⟨huv, hu⟩, huw⟩
          exact Filter.mem_of_superset h1 fun x hx => ⟨hx.2, hx.1.2⟩
        · rintro u ⟨huw, hu⟩
          obtain ⟨v, hv, huv, hpv⟩ := hp u huw
          exact (((hpv U f).2 u ⟨huv, hu⟩).contDiffAt
            ((hpv U f).1.mem_nhds ⟨huv, hu⟩)).contDiffWithinAt }

lemma plot_iff (X : Over SpecR) {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → Pts X) :
    (letI := D X; IsPlot p) ↔ SmoothFamily X p := Iff.rfl

lemma smooth_comp {X Y : Over SpecR} (g : X ⟶ Y) {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → Pts X}
    (hp : SmoothFamily X p) : SmoothFamily Y (fun u => p u ≫ g) := by
  intro V f
  have h := hp (g.left ⁻¹ᵁ V) (g.left.app V f)
  refine ⟨h.1, h.2.congr fun u hu => ?_⟩
  have hu' : Lies ((p u).left ≫ g.left) V := hu
  change value₀ ((p u).left ≫ g.left) V f = _
  rw [value₀_eq hu', value₀_eq hu]
  exact value_comp _ _ _ _ _ _

/-! ### Affine schemes -/

lemma lies_top {X : Scheme.{0}} (s : SpecR ⟶ X) : Lies s ⊤ := fun _ _ => trivial

lemma smooth_affine (X : Over SpecR) [IsAffine X.left] {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → Pts X)
    (h : ∀ f : Γ(X.left, ⊤), ContDiff ℝ ∞ fun u => value (p u).left ⊤ (lies_top _) f) :
    SmoothFamily X p := by
  intro U f
  let x0 : SpecR := (default : PrimeSpectrum ℝ)
  have key : ∀ u, Lies (p u).left U → ∃ a : Γ(X.left, ⊤), X.left.basicOpen a ≤ U ∧
      IsOpen {v | Lies (p v).left (X.left.basicOpen a)} ∧ Lies (p u).left (X.left.basicOpen a) := by
    intro u hu
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hxa, haU⟩ := (isBasis_basicOpen X.left).exists_subset_of_mem_open
      ((lies_iff _ U x0).1 hu) U.2
    refine ⟨a, haU, ?_, (lies_iff _ _ x0).2 hxa⟩
    have e : {v | Lies (p v).left (X.left.basicOpen a)} =
        {v | value (p v).left ⊤ (lies_top _) a ≠ 0} := by
      ext v
      exact lies_basicOpen _ _ _
    rw [e]
    exact isOpen_ne_fun (h a).continuous continuous_const
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨a, haU, ho, hua⟩ := key u hu
    exact Filter.mem_of_superset (ho.mem_nhds hua) fun v hv => lies_mono haU hv
  · intro u hu
    obtain ⟨a, haU, ho, hua⟩ := key u hu
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨m, b, hb⟩ := exists_eq_pow_mul_of_isAffineOpen X.left ⊤ (isAffineOpen_top _) a
      (X.left.presheaf.map (homOfLE haU).op f)
    have hv : ∀ v, Lies (p v).left (X.left.basicOpen a) →
        value₀ (p v).left U f = value (p v).left ⊤ (lies_top _) b *
          (value (p v).left ⊤ (lies_top _) a ^ m)⁻¹ := by
      intro v hv
      have hne := (lies_basicOpen _ a (lies_top _)).1 hv
      have h1 := congrArg (valueHom (p v).left _ hv) hb
      rw [map_mul, map_pow] at h1
      have e1 : valueHom (p v).left _ hv (X.left.presheaf.map (homOfLE haU).op f) =
          value₀ (p v).left U f := by
        rw [value₀_eq (lies_mono haU hv)]
        exact value_res _ haU hv _ f
      have e2 : ∀ c : Γ(X.left, ⊤),
          valueHom (p v).left _ hv (TopCat.Presheaf.restrictOpen c (X.left.basicOpen a)
            (X.left.basicOpen_le a)) = value (p v).left ⊤ (lies_top _) c := fun c =>
        value_res _ (X.left.basicOpen_le a) hv _ c
      have h2 : value (p v).left ⊤ (lies_top _) b =
          value (p v).left ⊤ (lies_top _) a ^ m * value₀ (p v).left U f := by
        rw [← e1, ← e2 a, ← e2 b]
        exact h1
      rw [h2, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
    have hs : ContDiffAt ℝ ∞ (fun v => value (p v).left ⊤ (lies_top _) b *
          (value (p v).left ⊤ (lies_top _) a ^ m)⁻¹) u := by
      refine (h b).contDiffAt.mul (((h a).contDiffAt.pow m).inv ?_)
      exact pow_ne_zero _ ((lies_basicOpen _ a (lies_top _)).1 hua)
    exact hs.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (ho.mem_nhds hua) hv)

section aff

variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- the ring homomorphism of a real point of `Spec A` -/
noncomputable def hom (s : Pts (Aff A)) : A →+* ℝ := (Spec.preimage s.left).hom

lemma value_top (s : Pts (Aff A)) (f : Γ(Spec (CommRingCat.of A), ⊤)) :
    value (X := Spec (CommRingCat.of A)) s.left ⊤ (lies_top _) f =
      hom s ((Scheme.ΓSpecIso (CommRingCat.of A)).hom f) := by
  have h1 := Scheme.ΓSpecIso_naturality (Spec.preimage s.left)
  rw [Spec.map_preimage] at h1
  have h2 := ConcreteCategory.congr_hom h1 f
  refine Eq.trans ?_ h2
  change (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom (Scheme.Hom.appLE s.left ⊤ ⊤ (lies_top _) f) =
    (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom (Scheme.Hom.app s.left ⊤ f)
  rw [Scheme.Hom.app_eq_appLE]
  rfl

lemma of_eq' {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : ContDiff ℝ ∞ f) (e : f = g) :
    ContDiff ℝ ∞ g := e ▸ h

lemma smooth_iff {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → Pts (Aff A)) :
    SmoothFamily (Aff A) p ↔ ∀ a : A, ContDiff ℝ ∞ fun u => hom (p u) a := by
  constructor
  · intro h a
    have h1 := (h ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)).2
    have e : {u | Lies (p u).left (⊤ : (Aff A).left.Opens)} = Set.univ :=
      Set.eq_univ_of_forall fun u => lies_top _
    rw [e, contDiffOn_univ] at h1
    refine of_eq' h1 (funext fun u => ?_)
    rw [value₀_eq (lies_top _)]
    refine (value_top (p u) _).trans (congrArg (hom (p u)) ?_)
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id a
  · intro h
    haveI : IsAffine (Aff A).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
    refine smooth_affine (Aff A) p fun f => ?_
    exact of_eq' (h _) (funext fun u => (value_top (p u) f).symm)

lemma hom_alg (s : Pts (Aff A)) (r : ℝ) : hom s (algebraMap ℝ A r) = r := by
  have h1 : s.left ≫ Spec.map (CommRingCat.ofHom (algebraMap ℝ A)) = 𝟙 _ := Over.w s
  have h2 : CommRingCat.ofHom (algebraMap ℝ A) ≫ Spec.preimage s.left = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, h1, Spec.map_id]
    rfl
  exact ConcreteCategory.congr_hom h2 r

lemma hom_inj {s t : Pts (Aff A)} (h : hom s = hom t) : s = t := by
  apply Over.OverMorphism.ext
  have h1 : Spec.preimage s.left = Spec.preimage t.left := CommRingCat.hom_ext h
  have h2 := congrArg Spec.map h1
  rwa [Spec.map_preimage, Spec.map_preimage] at h2

lemma hom_surj (g : A →+* ℝ) (hg : ∀ r, g (algebraMap ℝ A r) = r) : ∃ s : Pts (Aff A), hom s = g := by
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom g)) ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℝ A)) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext r
    exact hg r
  · change (Spec.preimage (Spec.map (CommRingCat.ofHom g))).hom = g
    rw [Spec.preimage_map]
    rfl

variable {m : ℕ} (a : Fin m → A)

lemma hom_aeval (s : Pts (Aff A)) (P : MvPolynomial (Fin m) ℝ) :
    hom s (MvPolynomial.aeval a P) = MvPolynomial.eval (fun i => coords a s i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C, hom_alg, MvPolynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    rfl

variable (ha : Function.Surjective (MvPolynomial.aeval (R := ℝ) a))

include ha in
lemma coords_inj : Function.Injective (coords a) := by
  intro s t h
  refine hom_inj (RingHom.ext fun x => ?_)
  obtain ⟨P, rfl⟩ := ha x
  rw [hom_aeval, hom_aeval, h]

include ha in
lemma coords_range : Set.range (coords a) =
    {v | ∀ P : MvPolynomial (Fin m) ℝ, MvPolynomial.aeval a P = 0 →
      MvPolynomial.eval (fun i => v i) P = 0} := by
  ext v
  constructor
  · rintro ⟨s, rfl⟩ P hP
    rw [← hom_aeval, hP, map_zero]
  · intro hv
    let φ : MvPolynomial (Fin m) ℝ →+* A := (MvPolynomial.aeval (R := ℝ) a).toRingHom
    let g : A →+* ℝ := RingHom.liftOfSurjective φ ha ⟨MvPolynomial.eval (fun i => v i), hv⟩
    have hg : ∀ P, g (φ P) = MvPolynomial.eval (fun i => v i) P := fun P =>
      RingHom.liftOfRightInverse_comp_apply φ _ (Function.rightInverse_surjInv ha) ⟨_, hv⟩ P
    obtain ⟨s, hs⟩ := hom_surj g fun r => by
      have := hg (MvPolynomial.C r)
      rw [MvPolynomial.eval_C] at this
      exact (congrArg g (MvPolynomial.aeval_C a r).symm).trans this
    refine ⟨s, ?_⟩
    ext i
    change hom s (a i) = v i
    rw [hs]
    have := hg (MvPolynomial.X i)
    rw [MvPolynomial.eval_X] at this
    exact (congrArg g (MvPolynomial.aeval_X a i).symm).trans this

include ha in
lemma coords_smooth {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → Pts (Aff A)) :
    SmoothFamily (Aff A) p ↔ ContDiff ℝ ∞ fun u => coords a (p u) := by
  rw [smooth_iff, contDiff_euclidean]
  constructor
  · intro h i
    exact h (a i)
  · intro h x
    obtain ⟨P, rfl⟩ := ha x
    simp only [hom_aeval]
    induction P using MvPolynomial.induction_on with
    | C r => simpa using contDiff_const
    | add p q hp hq => simpa using hp.add hq
    | mul_X p i hp => simpa using hp.mul (h i)

end aff

/-! ### Open immersions -/

variable {X Y : Over SpecR} (j : X ⟶ Y) [IsOpenImmersion j.left]

lemma open_inj : Function.Injective (fun s : Pts X => s ≫ j) := by
  intro s t h
  apply Over.OverMorphism.ext
  have h1 := congrArg CommaMorphism.left h
  exact (cancel_mono j.left).1 h1

lemma open_range : Set.range (fun s : Pts X => s ≫ j) = {t | Lies t.left j.left.opensRange} := by
  let x0 : SpecR := (default : PrimeSpectrum ℝ)
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    exact (lies_iff _ _ x0).2 ⟨s.left x0, rfl⟩
  · intro ht
    have hr : Set.range t.left ⊆ Set.range j.left := by
      rintro _ ⟨x, rfl⟩
      exact (lies_iff _ _ x).1 ht
    refine ⟨Over.homMk (IsOpenImmersion.lift j.left t.left hr) ?_, ?_⟩
    · rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac]
      exact Over.w t
    · apply Over.OverMorphism.ext
      exact IsOpenImmersion.lift_fac _ _ _

lemma open_smooth {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → Pts X)
    (h : SmoothFamily Y fun u => p u ≫ j) : SmoothFamily X p := by
  intro V f
  let x0 : SpecR := (default : PrimeSpectrum ℝ)
  have hl : ∀ u, Lies (p u ≫ j).left (j.left ''ᵁ V) ↔ Lies (p u).left V := by
    intro u
    change ⊤ ≤ (p u).left ⁻¹ᵁ (j.left ⁻¹ᵁ (j.left ''ᵁ V)) ↔ _
    rw [Scheme.Hom.preimage_image_eq]
    rfl
  have h1 := h (j.left ''ᵁ V) ((j.left.appIso V).inv f)
  simp only [hl] at h1
  refine ⟨h1.1, h1.2.congr fun u hu => ?_⟩
  have hu' : Lies (p u).left V := hu
  have hu'' := (hl u).2 hu'
  change value₀ (p u).left V f = value₀ (p u ≫ j).left (j.left ''ᵁ V) _
  rw [value₀_eq hu', value₀_eq hu'']
  have hi : Lies (p u).left (j.left ⁻¹ᵁ (j.left ''ᵁ V)) := hu''
  refine Eq.trans ?_ (value_comp (p u).left j.left _ hu'' hi _).symm
  have e := ConcreteCategory.congr_hom (j.left.appIso_inv_app V) f
  refine Eq.trans ?_ (congrArg (value (p u).left _ hi) e).symm
  exact (value_res (p u).left (j.left.preimage_image_eq V).le hi hu' f).symm

end Aux236692

theorem OMA.solution : type_of% @OMA.S_mo_236692.main := by
  refine ⟨Aux236692.D, fun X n p => Aux236692.plot_iff X p, ?_, ?_, ?_, ?_⟩
  · intro X Y f n p hp
    exact Aux236692.smooth_comp f hp
  · intro m
    have ha : Function.Surjective (MvPolynomial.aeval (R := ℝ)
        (MvPolynomial.X (R := ℝ) (σ := Fin m))) := fun P => ⟨P, MvPolynomial.aeval_X_left_apply P⟩
    refine ⟨⟨Aux236692.coords_inj _ ha, fun v => ?_⟩, fun n p => Aux236692.coords_smooth _ ha p⟩
    have : v ∈ Set.range (coords (MvPolynomial.X (R := ℝ) (σ := Fin m))) := by
      rw [Aux236692.coords_range _ ha]
      intro P hP
      rw [MvPolynomial.aeval_X_left_apply] at hP
      rw [hP, map_zero]
    exact this
  · intro m A _ _ a ha
    exact ⟨Aux236692.coords_inj a ha, Aux236692.coords_range a ha,
      fun n p => Aux236692.coords_smooth a ha p⟩
  · intro X Y j _
    refine ⟨Aux236692.open_inj j, ?_, fun n p => ⟨fun h => Aux236692.smooth_comp j h,
      fun h => Aux236692.open_smooth j p h⟩⟩
    letI := Aux236692.D Y
    rw [isOpen_iff_preimages_plots]
    intro n p hp
    rw [Aux236692.open_range j]
    exact ((Aux236692.plot_iff Y p).1 hp j.left.opensRange 0).1
