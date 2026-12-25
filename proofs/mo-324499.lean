import OMAStatements.S_mo_324499
import Mathlib

open CategoryTheory OMA.S_mo_324499

namespace OMA_Helpers

variable {G A : Type} [Group G] [CommGroup A]

lemma proj_incl (X : BandedGerbe G A) (a : A) : X.proj (X.incl a) = 1 :=
  (X.exact _).2 ⟨a, rfl⟩

lemma decomp (X : BandedGerbe G A) (s : G → X.E) (hs : ∀ g, X.proj (s g) = g) (e : X.E) :
    ∃ a, e = X.incl a * s (X.proj e) := by
  obtain ⟨a, ha⟩ := (X.exact (e * (s (X.proj e))⁻¹)).1 (by simp [hs])
  exact ⟨a, by rw [ha]; group⟩

lemma mul_form (X : BandedGerbe G A) (a b : A) (x y : X.E) :
    (X.incl a * x) * (X.incl b * y) = X.incl (a * b) * (x * y) := by
  rw [map_mul, mul_assoc, ← mul_assoc x, ← X.central b x]
  simp only [mul_assoc]

lemma exists_hom (X Y : BandedGerbe G A) (c : G → G → A) (s : G → X.E) (t : G → Y.E)
    (hs : ∀ g, X.proj (s g) = g) (hsc : ∀ g h, s g * s h = X.incl (c g h) * s (g * h))
    (htc : ∀ g h, t g * t h = Y.incl (c g h) * t (g * h)) :
    ∃ φ : X.E →* Y.E, ∀ a g, φ (X.incl a * s g) = Y.incl a * t g := by
  choose a ha using decomp X s hs
  have hp : ∀ p g, X.proj (X.incl p * s g) = g := fun p g => by
    rw [map_mul, proj_incl, hs, one_mul]
  have hu : ∀ p g, a (X.incl p * s g) = p := fun p g => by
    have h := ha (X.incl p * s g)
    rw [hp] at h
    exact (X.incl_injective (mul_right_cancel h)).symm
  refine ⟨MonoidHom.mk' (fun e => Y.incl (a e) * t (X.proj e)) ?_, ?_⟩
  · intro e f
    have h : e * f = X.incl (a e * a f * c (X.proj e) (X.proj f)) * s (X.proj e * X.proj f) := by
      conv_lhs => rw [ha e, ha f]
      rw [mul_form, hsc, ← mul_assoc, ← map_mul]
    have h1 : a (e * f) = a e * a f * c (X.proj e) (X.proj f) := by
      conv_lhs => rw [h]
      exact hu _ _
    simp only [h1, map_mul X.proj]
    rw [mul_form, htc, ← mul_assoc, ← map_mul Y.incl]
  · intro p g
    simp only [MonoidHom.mk'_apply, hu, hp]

lemma s_one (X : BandedGerbe G A) (c : G → G → A) (s : G → X.E)
    (hsc : ∀ g h, s g * s h = X.incl (c g h) * s (g * h)) : s 1 = X.incl (c 1 1) := by
  have h := hsc 1 1
  rw [mul_one] at h
  exact mul_right_cancel h

lemma equiv_of_class (X Y : BandedGerbe G A) (c : G → G → A) (hX : X.HasClass c)
    (hY : Y.HasClass c) : X.Equivalent Y := by
  obtain ⟨s, hs, hsc⟩ := hX
  obtain ⟨t, ht, htc⟩ := hY
  obtain ⟨φ, hφ⟩ := exists_hom X Y c s t hs hsc htc
  obtain ⟨ψ, hψ⟩ := exists_hom Y X c t s ht htc hsc
  refine ⟨{ φ with
    invFun := ψ
    left_inv := fun e => ?_
    right_inv := fun e => ?_ }, fun a => ?_, fun e => ?_⟩
  · obtain ⟨a, ha⟩ := decomp X s hs e
    change ψ (φ e) = e
    rw [ha, hφ, hψ]
  · obtain ⟨a, ha⟩ := decomp Y t ht e
    change φ (ψ e) = e
    rw [ha, hψ, hφ]
  · change φ (X.incl a) = Y.incl a
    have h := hφ (a * (c 1 1)⁻¹) 1
    rw [s_one X c s hsc, s_one Y c t htc, ← map_mul, ← map_mul, inv_mul_cancel_right] at h
    exact h
  · change Y.proj (φ e) = X.proj e
    obtain ⟨a, ha⟩ := decomp X s hs e
    have h2 : φ e = Y.incl a * t (X.proj e) := by
      conv_lhs => rw [ha]
      exact hφ _ _
    rw [h2, map_mul, proj_incl, ht, one_mul]

lemma change_class (X : BandedGerbe G A) (c c' : G → G → A) (hX : X.HasClass c)
    (h : Cohomologous c c') : X.HasClass c' := by
  obtain ⟨s, hs, hsc⟩ := hX
  obtain ⟨b, hb⟩ := h
  refine ⟨fun g => X.incl (b g) * s g, fun g => by rw [map_mul, proj_incl, hs, one_mul], ?_⟩
  intro g h
  rw [mul_form, hsc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hb]
  congr 2
  rw [← mul_assoc (c g h), inv_mul_cancel_right, mul_comm]

lemma cohom_of_equiv (X Y : BandedGerbe G A) (c c' : G → G → A) (hX : X.HasClass c)
    (hY : Y.HasClass c') (h : X.Equivalent Y) : Cohomologous c c' := by
  obtain ⟨s, hs, hsc⟩ := hX
  obtain ⟨t, ht, htc⟩ := hY
  obtain ⟨φ, h1, h2⟩ := h
  have hd : ∀ g, ∃ b, t g = Y.incl b * φ (s g) := fun g => by
    obtain ⟨b, hb⟩ := decomp Y (fun g => φ (s g)) (fun g => by rw [h2, hs]) (t g)
    rw [ht] at hb
    exact ⟨b, hb⟩
  choose b hb using hd
  refine ⟨b, fun g h => ?_⟩
  have e := htc g h
  rw [hb g, hb h, hb (g * h), mul_form, ← map_mul φ, hsc, map_mul φ, h1, ← mul_assoc,
    ← mul_assoc, ← map_mul, ← map_mul] at e
  have e' := Y.incl_injective (mul_right_cancel e)
  rw [← mul_assoc, eq_mul_inv_iff_mul_eq, ← e', mul_comm]

lemma exists_class (X : BandedGerbe G A) : ∃ c, IsCocycle c ∧ X.HasClass c := by
  choose s hs using X.proj_surjective
  have hd : ∀ g h, ∃ a, s g * s h = X.incl a * s (g * h) := fun g h => by
    obtain ⟨a, ha⟩ := decomp X s hs (s g * s h)
    rw [map_mul, hs, hs] at ha
    exact ⟨a, ha⟩
  choose c hc using hd
  refine ⟨c, fun g h k => ?_, s, hs, hc⟩
  have e : s g * s h * s k = s g * (s h * s k) := mul_assoc _ _ _
  rw [hc g h, hc h k, mul_assoc, hc, ← mul_assoc (s g), ← X.central, mul_assoc (X.incl _) (s g),
    hc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc g h k] at e
  exact X.incl_injective (mul_right_cancel e)

lemma c_one_left (c : G → G → A) (hc : IsCocycle c) (k : G) : c 1 k = c 1 1 := by
  have h := hc 1 1 k
  simp only [one_mul] at h
  exact (mul_right_cancel h).symm

lemma c_one_right (c : G → G → A) (hc : IsCocycle c) (g : G) : c g 1 = c 1 1 := by
  have h := hc g 1 1
  simp only [mul_one] at h
  exact mul_right_cancel h

lemma aux_one (c : G → G → A) (hc : IsCocycle c) (w : A) (k : G) :
    (c 1 1)⁻¹ * w * c 1 k = w := by
  rw [c_one_left c hc k, mul_right_comm, inv_mul_cancel, one_mul]

lemma aux_central (c : G → G → A) (hc : IsCocycle c) (u w : A) (k : G) :
    u * w * c 1 k = w * u * c k 1 := by
  rw [c_one_left c hc k, c_one_right c hc k, mul_comm u]

lemma aux_section (c : G → G → A) (hc : IsCocycle c) (u : A) (k : G) :
    1 * 1 * u = u * (c 1 1)⁻¹ * 1 * c 1 k := by
  rw [c_one_left c hc k, mul_one, mul_one, one_mul, inv_mul_cancel_right]

/-- the underlying type of the extension -/
def Ext (A G : Type) : Type := A × G

/-- the extension group -/
abbrev extGroup (c : G → G → A) (hc : IsCocycle c) : Group (Ext A G) :=
  letI : Mul (Ext A G) := ⟨fun x y => (x.1 * y.1 * c x.2 y.2, x.2 * y.2)⟩
  letI : One (Ext A G) := ⟨((c 1 1)⁻¹, 1)⟩
  letI : Inv (Ext A G) := ⟨fun x => (x.1⁻¹ * (c x.2⁻¹ x.2)⁻¹ * (c 1 1)⁻¹, x.2⁻¹)⟩
  Group.ofLeftAxioms
    (fun x y z => by
      refine Prod.ext ?_ (mul_assoc x.2 y.2 z.2)
      change x.1 * y.1 * c x.2 y.2 * z.1 * c (x.2 * y.2) z.2
        = x.1 * (y.1 * z.1 * c y.2 z.2) * c x.2 (y.2 * z.2)
      have h := hc x.2 y.2 z.2
      calc _ = x.1 * y.1 * z.1 * (c x.2 y.2 * c (x.2 * y.2) z.2) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = _ := by rw [h]; simp only [mul_assoc])
    (fun x => Prod.ext (aux_one c hc x.1 x.2) (one_mul x.2))
    (fun x => by
      refine Prod.ext ?_ (inv_mul_cancel x.2)
      change x.1⁻¹ * (c x.2⁻¹ x.2)⁻¹ * (c 1 1)⁻¹ * x.1 * c x.2⁻¹ x.2 = (c 1 1)⁻¹
      generalize c x.2⁻¹ x.2 = u
      generalize (c 1 1)⁻¹ = v
      generalize x.1 = w
      calc _ = (w⁻¹ * w) * (u⁻¹ * u) * v := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = v := by simp)

lemma exists_ext (c : G → G → A) (hc : IsCocycle c) : ∃ X : BandedGerbe G A, X.HasClass c := by
  letI := extGroup c hc
  let i : A →* Ext A G := MonoidHom.mk' (fun a => (a * (c 1 1)⁻¹, 1)) (fun a b => by
      refine Prod.ext ?_ (mul_one 1).symm
      change a * b * (c 1 1)⁻¹ = a * (c 1 1)⁻¹ * (b * (c 1 1)⁻¹) * c 1 1
      rw [← mul_assoc, inv_mul_cancel_right, mul_right_comm])
  let p : Ext A G →* G := MonoidHom.mk' (fun x => x.2) (fun _ _ => rfl)
  refine ⟨{ E := Ext A G, incl := i, proj := p, incl_injective := ?_, proj_surjective := ?_,
            exact := ?_, central := ?_ }, fun g => (1, g), fun g => rfl, fun g h => ?_⟩
  · intro a b h
    exact mul_right_cancel (congrArg Prod.fst h)
  · exact fun g => ⟨(1, g), rfl⟩
  · intro e
    constructor
    · intro h
      exact ⟨e.1 * c 1 1, Prod.ext (mul_inv_cancel_right _ _) (Eq.symm h)⟩
    · rintro ⟨a, rfl⟩
      rfl
  · intro a e
    exact Prod.ext (aux_central c hc _ e.1 e.2) ((one_mul e.2).trans (mul_one e.2).symm)
  · exact Prod.ext (aux_section c hc (c g h) (g * h)) (one_mul (g * h)).symm

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_324499.main := by
  have key : ∀ (C : Type) [Groupoid.{0} C], IsGerbe C → ∀ x : C,
      Nonempty (SingleObj (Aut x) ≌ C) := by
    intro C _ hC x
    let F : SingleObj (Aut x) ⥤ C :=
      { obj := fun _ => x
        map := fun f => Iso.hom (X := x) (Y := x) f
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    haveI : F.Faithful := ⟨fun h => Iso.ext h⟩
    haveI : F.Full := ⟨fun f => ⟨(Groupoid.isoEquivHom x x).symm f, rfl⟩⟩
    haveI : F.EssSurj := ⟨fun y => ⟨SingleObj.star _,
      ⟨(Groupoid.isoEquivHom x y).symm (hC.2 x y).some⟩⟩⟩
    haveI : F.IsEquivalence := {}
    exact ⟨F.asEquivalence⟩
  refine ⟨key, ?_, ?_⟩
  · intro C D _ _ hC hD x y
    constructor
    · rintro ⟨e⟩
      let j : e.functor.obj x ≅ y := (Groupoid.isoEquivHom _ y).symm (hD.2 _ y).some
      exact ⟨(e.fullyFaithfulFunctor.autMulEquivOfFullyFaithful x).trans j.conjAut⟩
    · rintro ⟨f⟩
      obtain ⟨p⟩ := key C hC x
      obtain ⟨q⟩ := key D hD y
      exact ⟨p.symm.trans (f.toSingleObjEquiv.trans q)⟩
  · intro G A _ _
    refine ⟨OMA_Helpers.exists_class, OMA_Helpers.exists_ext, ?_, ?_⟩
    · intro X Y c c' hX hY
      exact ⟨OMA_Helpers.cohom_of_equiv X Y c c' hX hY, fun h =>
        OMA_Helpers.equiv_of_class X Y c' (OMA_Helpers.change_class X c c' hX h) hY⟩
    · intro X c hX
      constructor
      · rintro ⟨σ, hσ⟩
        exact OMA_Helpers.cohom_of_equiv X X c _ hX
          ⟨σ, hσ, fun g h => by rw [map_one, one_mul, map_mul]⟩
          ⟨MulEquiv.refl _, fun _ => rfl, fun _ => rfl⟩
      · intro h
        obtain ⟨s, hs, hsc⟩ := OMA_Helpers.change_class X c _ hX h
        exact ⟨MonoidHom.mk' s (fun g h => by rw [hsc, map_one, one_mul]), hs⟩
