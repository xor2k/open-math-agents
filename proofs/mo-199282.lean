import OMAStatements.S_mo_199282
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

open CategoryTheory CategoryTheory.Limits MorphismProperty Simplicial
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open OMA.S_mo_199282

universe u

namespace OMA.Mo199282

private lemma face_index_congr {X : SSet.{u}} {x y y' : X.S} (h : y = y')
    (p : x.IsUniquelyCodimOneFace y) (p' : x.IsUniquelyCodimOneFace y') :
    p.index rfl = p'.index rfl := by
  subst y'
  rfl

-- The prism pairing attaches its cells along horns missing a face before the last one.
set_option maxHeartbeats 600000 in
private lemma unionProd_left_lift {X S : SSet.{u}} {q : X ⟶ S} (hq : IsLeftFibration q)
    {m : ℕ} (k : Fin (m + 1)) (n : ℕ) :
    HasLiftingProperty (Subcomplex.unionProd Λ[m + 1, k.castSucc] ∂Δ[n]).ι q := by
  let C := prodStdSimplex.pairingCore.{u} k n
  let P := C.pairing
  let : P.IsRegular := inferInstanceAs C.pairing.IsRegular
  have H : leftHornInclusions.{u}.rlp.llp
      (Subcomplex.unionProd Λ[m + 1, k.castSucc] ∂Δ[n]).ι := by
    refine transfiniteCompositionsOfShape_le _ _ _
      ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj ↦ ?_⟩
    refine (?_ : (_ : MorphismProperty _) ≤ _ ) _
      (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
    simp only [pushouts_le_iff, coproducts_le_iff]
    rintro _ _ _ ⟨c⟩
    apply le_llp_rlp
    apply leftHornInclusions.intro
    obtain ⟨s, hs⟩ := C.equivII.surjective c.s
    rcases c with ⟨x, hx⟩
    dsimp at hs
    subst x
    change (P.isUniquelyCodimOneFace (C.equivII s)).index rfl < _
    have he : (P.isUniquelyCodimOneFace (C.equivII s)).index rfl = C.index s := by
      exact (face_index_congr
        (congrArg (fun x => x.toS) (C.type₁_pairing s).symm)
        (P.isUniquelyCodimOneFace (C.equivII s)) (C.isUniquelyCodimOneFace s)).trans
        (C.isUniquelyCodimOneFace_index s)
    rw [he]
    exact Fin.castSucc_lt_last _
  exact H q hq

-- By adjunction, it suffices to test the horn after taking its pushout product
-- with each boundary inclusion.
private lemma ihom_left_fibration {X S : SSet.{u}} {q : X ⟶ S} (hq : IsLeftFibration q)
    (K : SSet.{u}) : IsLeftFibration ((ihom K).map q) := by
  rintro _ _ _ ⟨k, hk⟩
  rw [← (ihom.adjunction K).hasLiftingProperty_iff]
  let sq := Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet)
    (initial.to K) Λ[_, k].ι initialIsInitial
  change HasLiftingProperty sq.ι q
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq.ι ≅ Arrow.mk sq.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let pb := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom Λ[_, k].ι q
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ pb]
  suffices (MorphismProperty.monomorphisms _).rlp pb.π from this _ inferInstance
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} _ _),
    Subcomplex.unionProd.pushoutObjObj_ι]
  obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hk)
  exact unionProd_left_lift hq k n

private lemma endpoint₀ {K : SSet.{u}} :
    fst K Δ[0] ≫ (ι₀ : K ⟶ K ⊗ Δ[1]) = K ◁ stdSimplex.δ (1 : Fin 2) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [stdSimplex.δ_one_eq_const]

private lemma endpoint₁ {K : SSet.{u}} :
    fst K Δ[0] ≫ (ι₁ : K ⟶ K ⊗ Δ[1]) = K ◁ stdSimplex.δ (0 : Fin 2) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [stdSimplex.δ_zero_eq_const]

private lemma triangle₀ {K X S : SSet.{u}} {q : X ⟶ S} (hq : IsLeftFibration q)
    (a b : K ⊗ Δ[1] ⟶ X) (t : Δ[2] ⟶ S)
    (hab : ι₀ ≫ a = ι₀ ≫ b)
    (ha : a ≫ q = snd K Δ[1] ≫ stdSimplex.δ (2 : Fin 3) ≫ t)
    (hb : b ≫ q = snd K Δ[1] ≫ stdSimplex.δ (1 : Fin 3) ≫ t) :
    ∃ T : K ⊗ Δ[2] ⟶ X,
      K ◁ stdSimplex.δ (2 : Fin 3) ≫ T = a ∧
      K ◁ stdSimplex.δ (1 : Fin 3) ≫ T = b ∧
      T ≫ q = snd K Δ[2] ≫ t := by
  let top := horn₂₀.isPushout.desc (curry a) (curry b) (by
    simp only [← curry_natural_left, ← endpoint₀, Category.assoc, hab])
  let bottom := curry (snd K Δ[2] ≫ t)
  have sq : CommSq top Λ[2, (0 : Fin 3)].ι ((ihom K).map q) bottom := by
    constructor
    apply horn₂₀.isPushout.hom_ext
    · simp [top, bottom, ← curry_natural_right, ← curry_natural_left, ha]
    · simp [top, bottom, ← curry_natural_right, ← curry_natural_left, hb]
  have := ihom_left_fibration hq K _ (leftHornInclusions.intro (0 : Fin 3) (by decide))
  refine ⟨uncurry sq.lift, curry_injective ?_, curry_injective ?_, curry_injective ?_⟩
  · rw [curry_natural_left, curry_uncurry]
    change (horn₂₀.ι₀₁ ≫ Λ[2, (0 : Fin 3)].ι) ≫ sq.lift = curry a
    rw [Category.assoc, sq.fac_left]
    exact horn₂₀.isPushout.inl_desc ..
  · rw [curry_natural_left, curry_uncurry]
    change (horn₂₀.ι₀₂ ≫ Λ[2, (0 : Fin 3)].ι) ≫ sq.lift = curry b
    rw [Category.assoc, sq.fac_left]
    exact horn₂₀.isPushout.inr_desc ..
  · rw [curry_natural_right, curry_uncurry]
    exact sq.fac_right

private lemma triangle₁ {K X S : SSet.{u}} {q : X ⟶ S} (hq : IsLeftFibration q)
    (a b : K ⊗ Δ[1] ⟶ X) (t : Δ[2] ⟶ S)
    (hab : ι₁ ≫ a = ι₀ ≫ b)
    (ha : a ≫ q = snd K Δ[1] ≫ stdSimplex.δ (2 : Fin 3) ≫ t)
    (hb : b ≫ q = snd K Δ[1] ≫ stdSimplex.δ (0 : Fin 3) ≫ t) :
    ∃ T : K ⊗ Δ[2] ⟶ X,
      K ◁ stdSimplex.δ (2 : Fin 3) ≫ T = a ∧
      K ◁ stdSimplex.δ (0 : Fin 3) ≫ T = b ∧
      T ≫ q = snd K Δ[2] ≫ t := by
  let top := horn₂₁.isPushout.desc (curry a) (curry b) (by
    simp only [← curry_natural_left, ← endpoint₀, ← endpoint₁, Category.assoc, hab])
  let bottom := curry (snd K Δ[2] ≫ t)
  have sq : CommSq top Λ[2, (1 : Fin 3)].ι ((ihom K).map q) bottom := by
    constructor
    apply horn₂₁.isPushout.hom_ext
    · simp [top, bottom, ← curry_natural_right, ← curry_natural_left, ha]
    · simp [top, bottom, ← curry_natural_right, ← curry_natural_left, hb]
  have := ihom_left_fibration hq K _ (leftHornInclusions.intro (1 : Fin 3) (by decide))
  refine ⟨uncurry sq.lift, curry_injective ?_, curry_injective ?_, curry_injective ?_⟩
  · rw [curry_natural_left, curry_uncurry]
    change (horn₂₁.ι₀₁ ≫ Λ[2, (1 : Fin 3)].ι) ≫ sq.lift = curry a
    rw [Category.assoc, sq.fac_left]
    exact horn₂₁.isPushout.inl_desc ..
  · rw [curry_natural_left, curry_uncurry]
    change (horn₂₁.ι₁₂ ≫ Λ[2, (1 : Fin 3)].ι) ≫ sq.lift = curry b
    rw [Category.assoc, sq.fac_left]
    exact horn₂₁.isPushout.inr_desc ..
  · rw [curry_natural_right, curry_uncurry]
    exact sq.fac_right

private lemma vertex_match {K X : SSet.{u}} (T : K ⊗ Δ[2] ⟶ X)
    {i j : Fin 2} {k l : Fin 3}
    (h : stdSimplex.{u}.δ i ≫ stdSimplex.δ k = stdSimplex.δ j ≫ stdSimplex.δ l) :
    (if i = 1 then ι₀ else ι₁) ≫ (K ◁ stdSimplex.δ k ≫ T) =
      (if j = 1 then ι₀ else ι₁) ≫ (K ◁ stdSimplex.δ l ≫ T) := by
  let e : K ⟶ K ⊗ Δ[0] :=
    CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have he : e ≫ fst K Δ[0] = 𝟙 K := by simp [e]
  have hi (i : Fin 2) :
      fst K Δ[0] ≫ (if i = 1 then ι₀ else ι₁) = K ◁ stdSimplex.δ i := by
    fin_cases i
    · exact endpoint₁
    · exact endpoint₀
  have H := congrArg (fun v => K ◁ v ≫ T) h
  simp only [whiskerLeft_comp, Category.assoc, ← hi] at H
  simpa only [← Category.assoc, he, Category.id_comp] using congrArg (e ≫ ·) H

-- Two edges over the same base edge with a common source give an edge in the target fiber.
private lemma divide_edges {K X S : SSet.{u}} {q : X ⟶ S} (hq : IsLeftFibration q)
    {a b : K ⊗ Δ[1] ⟶ X} {f : Δ[1] ⟶ S} {s : S _⦋0⦌}
    (hs : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = s)
    (hab : ι₀ ≫ a = ι₀ ≫ b)
    (ha : a ≫ q = snd K Δ[1] ≫ f) (hb : b ≫ q = snd K Δ[1] ≫ f) :
    ∃ c : K ⊗ Δ[1] ⟶ X,
      ι₀ ≫ c = ι₁ ≫ a ∧ ι₁ ≫ c = ι₁ ≫ b ∧ c ≫ q = SSet.const s := by
  have h2 : stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
    stdSimplex.δ_comp_σ_succ' rfl
  have h1 : stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
    stdSimplex.δ_comp_σ_self' rfl
  have h0 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    calc
      _ = stdSimplex.{u}.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by decide
      _ = _ := by simp only [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  obtain ⟨T, T₂, T₁, Tq⟩ := triangle₀ hq a b (stdSimplex.σ (1 : Fin 2) ≫ f) hab
    (by simpa only [← Category.assoc, h2, Category.comp_id] using ha)
    (by simpa only [← Category.assoc, h1, Category.comp_id] using hb)
  refine ⟨K ◁ stdSimplex.δ (0 : Fin 3) ≫ T, ?_, ?_, ?_⟩
  · rw [← T₂]
    exact vertex_match T (i := 1) (j := 0) (k := 0) (l := 2) (by decide)
  · rw [← T₁]
    exact vertex_match T (i := 0) (j := 0) (k := 0) (l := 1) (by decide)
  · rw [Category.assoc, Tq, whiskerLeft_snd_assoc]
    simp only [← Category.assoc, h0, SSet.comp_const, SSet.const_comp, hs]

private lemma compose_edges {K X S : SSet.{u}} {q : X ⟶ S} (hq : IsLeftFibration q)
    {a b : K ⊗ Δ[1] ⟶ X} {f : Δ[1] ⟶ S} {s : S _⦋0⦌}
    (hs : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = s)
    (hab : ι₁ ≫ a = ι₀ ≫ b)
    (ha : a ≫ q = SSet.const s) (hb : b ≫ q = snd K Δ[1] ≫ f) :
    ∃ c : K ⊗ Δ[1] ⟶ X,
      ι₀ ≫ c = ι₀ ≫ a ∧ ι₁ ≫ c = ι₁ ≫ b ∧ c ≫ q = snd K Δ[1] ≫ f := by
  have h2 : stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    calc
      _ = stdSimplex.{u}.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by decide
      _ = _ := by simp only [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have h1 : stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
    stdSimplex.δ_comp_σ_succ' rfl
  have h0 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
    stdSimplex.δ_comp_σ_self' rfl
  obtain ⟨T, T₂, T₀, Tq⟩ := triangle₁ hq a b (stdSimplex.σ (0 : Fin 2) ≫ f) hab
    (by simpa only [← Category.assoc, h2, SSet.comp_const, SSet.const_comp, hs] using ha)
    (by simpa only [← Category.assoc, h0, Category.comp_id] using hb)
  refine ⟨K ◁ stdSimplex.δ (1 : Fin 3) ≫ T, ?_, ?_, ?_⟩
  · rw [← T₂]
    exact vertex_match T (i := 1) (j := 1) (k := 1) (l := 2) (by decide)
  · rw [← T₀]
    exact vertex_match T (i := 0) (j := 0) (k := 1) (l := 0) (by decide)
  · rw [Category.assoc, Tq, whiskerLeft_snd_assoc]
    simp only [← Category.assoc, h1, Category.comp_id]

private lemma fiber_const {A X S : SSet.{u}} {q : X ⟶ S} {s : S _⦋0⦌}
    (a : A ⟶ (fiber q s : SSet)) : a ≫ (fiber q s).ι ≫ q = SSet.const s := by
  ext n x
  have hx := (a.app n x).property
  change q.app n (a.app n x).val ∈ (Subcomplex.ofSimplex s).obj n at hx
  obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff s _).mp hx
  have hg' : g = n.unop.const _ 0 := by
    ext y
    simp
  subst g
  exact hg.symm

private lemma homotopy_of_edge {K X S : SSet.{u}} {q : X ⟶ S} {s : S _⦋0⦌}
    {a b : K ⟶ (fiber q s : SSet)} (e : K ⊗ Δ[1] ⟶ X)
    (e₀ : ι₀ ≫ e = a ≫ (fiber q s).ι) (e₁ : ι₁ ≫ e = b ≫ (fiber q s).ι)
    (eq : e ≫ q = SSet.const s) : Nonempty (SSet.Homotopy a b) := by
  have hr : Subcomplex.range e ≤ fiber q s := by
    rintro n x ⟨y, rfl⟩
    change (e ≫ q).app n y ∈ (Subcomplex.ofSimplex s).obj n
    rw [eq]
    exact (Subcomplex.mem_ofSimplex_obj_iff s _).mpr ⟨_, rfl⟩
  refine ⟨{ h := Subcomplex.lift e hr, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · change ι₀ ≫ Subcomplex.lift e hr = a
    apply (cancel_mono (fiber q s).ι).1
    simpa only [Category.assoc, Subcomplex.lift_ι] using e₀
  · change ι₁ ≫ Subcomplex.lift e hr = b
    apply (cancel_mono (fiber q s).ι).1
    simpa only [Category.assoc, Subcomplex.lift_ι] using e₁
  · exact (IsInitial.isInitialObj ((curriedTensor SSet).flip.obj Δ[1]) _
      (Subcomplex.isInitialBot (X := K))).hom_ext _ _

private lemma const_vertex {S : SSet.{u}} (s : S _⦋0⦌) (i : Fin 2) :
    (SSet.const s : Δ[1] ⟶ S).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = s := by
  change S.map (⦋0⦌.const ⦋0⦌ 0).op s = s
  have h : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := by decide
  simp [h]

end OMA.Mo199282

open OMA.Mo199282

theorem OMA.solution : type_of% @OMA.S_mo_199282.main := by
  intro X S K q hq f s s' hf₀ hf₁ h f_bang hh₀ hhq hh₁ η η'
  let a := η ▷ Δ[1] ≫ h
  have a₀ : ι₀ ≫ a = η ≫ (fiber q s).ι := by
    simp only [a, SSet.ι₀_comp_assoc, hh₀]
  have a₁ : ι₁ ≫ a = (η ≫ f_bang) ≫ (fiber q s').ι := by
    simp only [a, SSet.ι₁_comp_assoc, Category.assoc, hh₁]
  have aq : a ≫ q = snd K Δ[1] ≫ f := by
    simp only [a, Category.assoc, hhq, whiskerRight_snd_assoc]
  constructor
  · -- Reverse the given fiber homotopy by filling a horn with a constant edge.
    rintro ⟨H⟩
    let b := H.h ≫ (fiber q s').ι
    let c := fst K Δ[1] ≫ η' ≫ (fiber q s').ι
    have bq : b ≫ q = SSet.const s' := by
      simp only [b, Category.assoc, fiber_const]
    have cq : c ≫ q = SSet.const s' := by
      simp only [c, Category.assoc, fiber_const, SSet.comp_const]
    have bc : ι₀ ≫ b = ι₀ ≫ c := by simp [b, c]
    obtain ⟨d, d₀, d₁, dq⟩ := divide_edges hq (const_vertex s' 1) bc
      (by simpa only [SSet.comp_const] using bq) (by simpa only [SSet.comp_const] using cq)
    refine ⟨a, η, η ≫ f_bang, a₀.symm, a₁.symm, aq,
      ⟨RelativeMorphism.Homotopy.refl _⟩, homotopy_of_edge d ?_ ?_ dq⟩
    · simpa [b] using d₀
    · simpa [c] using d₁
  · -- Align the sources over the base edge, then compare the targets in the target fiber.
    rintro ⟨p, p₀, p₁, p₀eq, p₁eq, pq, ⟨H₀⟩, ⟨H₁⟩⟩
    let b := H₀.h ≫ (fiber q s).ι
    have bq : b ≫ q = SSet.const s := by
      simp only [b, Category.assoc, fiber_const]
    have ba : ι₁ ≫ b = ι₀ ≫ a := by simp [b, a₀]
    obtain ⟨c, c₀, c₁, cq⟩ := compose_edges hq hf₀ ba bq aq
    have pc : ι₀ ≫ p = ι₀ ≫ c := by simpa [c₀, b] using p₀eq.symm
    obtain ⟨d, d₀, d₁, dq⟩ := divide_edges hq hf₁ pc pq cq
    let e := H₁.h ≫ (fiber q s').ι
    have eq : e ≫ q = SSet.const s' := by
      simp only [e, Category.assoc, fiber_const]
    have ed : ι₀ ≫ e = ι₀ ≫ d := by simp [e, d₀, ← p₁eq]
    obtain ⟨g, g₀, g₁, gq⟩ := divide_edges hq (const_vertex s' 1) ed
      (by simpa only [SSet.comp_const] using eq) (by simpa only [SSet.comp_const] using dq)
    exact homotopy_of_edge g (by simpa [e] using g₀) (g₁.trans (d₁.trans (c₁.trans a₁))) gq
