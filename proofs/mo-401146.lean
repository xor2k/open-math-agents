import OMAStatements.S_mo_401146
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_401146

namespace OMA_Helpers
noncomputable section

open Polynomial
variable (k : Type) [Field k]

abbrev Ambient := k × k × (ℤ → k[X])

def chain : Subring (Ambient k) where
  carrier := {p | (∀ i : ℤ, (p.2.2 i).eval 1 = (p.2.2 (i+1)).eval 0) ∧
    ∃ n : ℤ, ∀ i ≥ n, p.2.2 (-i) = C p.1 ∧ p.2.2 i = C p.2.1}
  zero_mem' := by exact ⟨by simp, 0, by simp⟩
  one_mem' := by exact ⟨by simp, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, n, hn⟩ ⟨hb, m, hm⟩
    refine ⟨fun i => by simp [ha, hb], max n m, fun i hi => ?_⟩
    obtain ⟨h₁,h₂⟩ := hn i (le_of_max_le_left hi)
    obtain ⟨h₃,h₄⟩ := hm i (le_of_max_le_right hi)
    simp [h₁,h₂,h₃,h₄]
  mul_mem' := by
    rintro a b ⟨ha, n, hn⟩ ⟨hb, m, hm⟩
    refine ⟨fun i => by simp [ha, hb], max n m, fun i hi => ?_⟩
    obtain ⟨h₁,h₂⟩ := hn i (le_of_max_le_left hi)
    obtain ⟨h₃,h₄⟩ := hm i (le_of_max_le_right hi)
    simp [h₁,h₂,h₃,h₄]
  neg_mem' := by
    rintro a ⟨ha, n, hn⟩
    refine ⟨fun i => by simp [ha], n, fun i hi => ?_⟩
    simp [(hn i hi).1, (hn i hi).2]

def L : chain k →+* k := (RingHom.fst _ _).comp (chain k).subtype
def R : chain k →+* k := ((RingHom.fst _ _).comp (RingHom.snd _ _)).comp (chain k).subtype

def D : k →+* chain k where
  toFun x := ⟨(x,x,fun _ => C x), by exact ⟨by simp, 0, by simp⟩⟩
  map_zero' := by apply Subtype.ext; simp <;> rfl
  map_one' := by apply Subtype.ext; simp <;> rfl
  map_add' x y := by apply Subtype.ext; simp <;> rfl
  map_mul' x y := by apply Subtype.ext; simp <;> rfl

def step (j : ℤ) : chain k :=
  ⟨(0,1,fun i => if i < j then 0 else if i = j then X else 1), by
    constructor
    · intro i
      dsimp
      split_ifs <;> first | omega | simp
    · refine ⟨max (-j) j + 1, fun i hi => ?_⟩
      simp [show -i < j by omega, show ¬ i < j by omega, show i ≠ j by omega]⟩

lemma conn : ConnectedSpace (PrimeSpectrum (chain k)) := by
  letI : Nontrivial (chain k) := (L k).domain_nontrivial
  haveI : PreconnectedSpace (PrimeSpectrum (chain k)) := by
    apply preconnectedSpace_iff_clopen.mpr
    intro s hs
    obtain ⟨x,hx,rfl⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hs
    let p := x.val.2.2
    have hp (i : ℤ) : p i = 0 ∨ p i = 1 := by
      apply IsIdempotentElem.iff_eq_zero_or_one.mp
      exact congrArg (fun y : chain k => y.val.2.2 i) hx.eq
    have hn (i : ℤ) : p i = p (i+1) := by
      have hh : (p i).eval 1 = (p (i+1)).eval 0 := x.property.1 i
      rcases hp i with h|h <;> rcases hp (i+1) with g|g <;> simp_all only [h,g,eval_zero,eval_one,one_ne_zero,zero_ne_one]
    have hall (i : ℤ) : p i = p 0 := by
      refine Int.inductionOn' i 0 rfl (fun j _ ih => (hn j).symm.trans ih) ?_
      intro j _ ih
      exact (hn (j-1)).trans (by simpa using ih)
    obtain ⟨n,h⟩ := x.property.2
    have ha : C x.val.1 = p 0 := (h n le_rfl).1.symm.trans (hall _)
    have hb : C x.val.2.1 = p 0 := (h n le_rfl).2.symm.trans (hall _)
    rcases hp 0 with hz|hz
    · have he : x = 0 := Subtype.ext (Prod.ext (C_injective (ha.trans (hz.trans (map_zero C).symm)))
        (Prod.ext (C_injective (hb.trans (hz.trans (map_zero C).symm))) (funext fun i => (hall i).trans hz)))
      simp [he]
    · have he : x = 1 := Subtype.ext (Prod.ext (C_injective (ha.trans (hz.trans (map_one C).symm)))
        (Prod.ext (C_injective (hb.trans (hz.trans (map_one C).symm))) (funext fun i => (hall i).trans hz)))
      simp [he]
  exact ⟨inferInstance⟩

lemma flatAux {A : Type} [CommRing A] (f : A →+* k) (s : Function.Surjective f)
    (h : ∀ x, f x = 0 → ∃ z, f z = 1 ∧ z * x = 0) : f.Flat := by
  letI := f.toAlgebra
  let M : Submonoid A := (⊥ : Submonoid k).comap f.toMonoidHom
  haveI : IsLocalization M k := by
    refine (isLocalization_iff M k).mpr ⟨fun y => show IsUnit (f y) by rw [show f y = 1 from y.2]; exact isUnit_one, ?_, ?_⟩
    · intro z
      obtain ⟨x,rfl⟩ := s z
      exact ⟨(x,1), by simp <;> rfl⟩
    · intro x y he
      obtain ⟨z,hz,hz'⟩ := h (x-y) (by rw [map_sub, sub_eq_zero]; exact he)
      exact ⟨⟨z, hz⟩, sub_eq_zero.mp (mul_sub z x y ▸ hz')⟩
  exact IsLocalization.flat k M

lemma flatR : (R k).Flat := by
  refine flatAux k _ (fun x => ⟨D k x,rfl⟩) ?_
  intro x hx
  change x.val.2.1 = 0 at hx
  obtain ⟨n,hn⟩ := x.property.2
  refine ⟨step k n, rfl, Subtype.ext ?_⟩
  change (step k n).val * x.val = (0 : Ambient k)
  refine Prod.ext (zero_mul _) (Prod.ext (by simp [step,hx]) (funext fun i => ?_))
  by_cases hi : i < n
  · simp [step,hi]
  · simp [step,(hn i (le_of_not_gt hi)).2,hx]

lemma flatL : (L k).Flat := by
  refine flatAux k _ (fun x => ⟨D k x,rfl⟩) ?_
  intro x hx
  change x.val.1 = 0 at hx
  obtain ⟨n,hn⟩ := x.property.2
  refine ⟨1 - step k (-n), by rw [map_sub,map_one,show L k (step k (-n)) = 0 from rfl,sub_zero], Subtype.ext ?_⟩
  change (1 - (step k (-n)).val) * x.val = (0 : Ambient k)
  refine Prod.ext (by simp [hx]) (Prod.ext (by simp [step]) (funext fun i => ?_))
  by_cases hi : i ≤ -n
  · have hh := (hn (-i) (by omega)).1
    rw [neg_neg,hx,map_zero] at hh
    simp [hh]
  · simp [step,show ¬i < -n by omega,show i ≠ -n by omega]

variable {K : Type} [Field K]

lemma fiberAux (A : Variety K) {T S : Scheme.{0}} (f : T ⟶ S) (s : base K ⟶ S)
    [Mono s] (i : A.val.left ⟶ T) [IsOpenImmersion i]
    (e : i ≫ f = A.val.hom ≫ s)
    (h : ∀ x y, f x = s y → x ∈ Set.range i) : IsFiber f s A := by
  let p := pullback.fst f s
  let q := pullback.snd f s
  have hr : Set.range p ⊆ Set.range i := by
    rintro _ ⟨z,rfl⟩
    exact h _ (q z) (congrArg (fun g : pullback f s ⟶ S => g z) pullback.condition)
  let a := IsOpenImmersion.lift i p hr
  have ha : a ≫ i = p := IsOpenImmersion.lift_fac i p hr
  have hw : a ≫ A.val.hom = q := by
    rw [← cancel_mono s, Category.assoc, ← e, ← Category.assoc, ha]
    exact pullback.condition
  let b := pullback.lift i A.val.hom e
  have hb : b ≫ p = i := pullback.lift_fst _ _ _
  have hb' : b ≫ q = A.val.hom := pullback.lift_snd _ _ _
  have hab : a ≫ b = 𝟙 _ := by
    apply pullback.hom_ext
    · change (a ≫ b) ≫ p = _
      rw [Category.assoc,hb,ha,Category.id_comp]
    · change (a ≫ b) ≫ q = _
      rw [Category.assoc,hb',hw,Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by rw [← cancel_mono i,Category.assoc,ha,hb,Category.id_comp]
  exact ⟨Over.isoMk (show pullback f s ≅ A.val.left from ⟨a,b,hab,hba⟩) hw⟩

lemma properSum {U V S : Scheme.{0}} (f : U ⟶ S) (g : V ⟶ S) [IsProper f] [IsProper g] :
    IsProper (coprod.desc f g) := by
  haveI : IsProper (coprod.map f g) := IsZariskiLocalAtTarget.coprodMap
    (P := @IsProper) f g inferInstance inferInstance
  have e : coprod.desc f g = coprod.map f g ≫ coprod.desc (𝟙 S) (𝟙 S) := by
    ext <;> simp
  rw [e]
  infer_instance

lemma flatSum {U V S : Scheme.{0}} (f : U ⟶ S) (g : V ⟶ S) [Flat f] [Flat g] :
    Flat (coprod.desc f g) := by
  haveI : IsZariskiLocalAtSource @AlgebraicGeometry.Flat.{0} := 
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @AlgebraicGeometry.Flat) (Q := RingHom.Flat)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.Flat) (coprodOpenCover.{0,0} U V)]
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp only [coprodOpenCover]
  · change Flat ((coprod.inl : U ⟶ U ⨿ V) ≫ coprod.desc f g)
    rw [coprod.inl_desc]; infer_instance
  · change Flat ((coprod.inr : V ⟶ U ⨿ V) ≫ coprod.desc f g)
    rw [coprod.inr_desc]; infer_instance

lemma commonAux {S : Scheme.{0}} (r : S ⟶ base K) [ConnectedSpace S]
    (s t : base K ⟶ S) [IsClosedImmersion s] [IsClosedImmersion t] [Flat s] [Flat t]
    (hs : s ≫ r = 𝟙 _) (ht : t ≫ r = 𝟙 _) (hne : ∀ x y, s x ≠ t y)
    (A B : Variety K) : InCommonFamily A B := by
  haveI := A.property.1
  haveI := B.property.1
  haveI := A.property.2.1
  haveI := B.property.2.1
  let f := coprod.desc (A.val.hom ≫ s) (B.val.hom ≫ t)
  refine ⟨Over.mk r, _, f, s, t, (inferInstance : ConnectedSpace S), properSum _ _, flatSum _ _, hs, ht, ?_, ?_⟩
  · apply fiberAux A f s coprod.inl (coprod.inl_desc _ _)
    intro x y he
    obtain ⟨(a|b),rfl⟩ := (coprodMk A.val.left B.val.left).surjective x
    · exact ⟨a,(coprodMk_inl _ _ _).symm⟩
    · rw [coprodMk_inr, ← Scheme.Hom.comp_apply, show coprod.inr ≫ f = B.val.hom ≫ t from coprod.inr_desc _ _,
        Scheme.Hom.comp_apply] at he
      exact (hne _ _ he.symm).elim
  · apply fiberAux B f t coprod.inr (coprod.inr_desc _ _)
    intro x y he
    obtain ⟨(a|b),rfl⟩ := (coprodMk A.val.left B.val.left).surjective x
    · rw [coprodMk_inl, ← Scheme.Hom.comp_apply, show coprod.inl ≫ f = A.val.hom ≫ s from coprod.inl_desc _ _,
        Scheme.Hom.comp_apply] at he
      exact (hne _ _ he).elim
    · exact ⟨b,(coprodMk_inr _ _ _).symm⟩

lemma common (A B : Variety k) : InCommonFamily A B := by
  let s := Spec.map (CommRingCat.ofHom (L k))
  let t := Spec.map (CommRingCat.ofHom (R k))
  let r := Spec.map (CommRingCat.ofHom (D k))
  haveI : IsClosedImmersion s := IsClosedImmersion.spec_of_surjective _ (fun x => ⟨D k x,rfl⟩)
  haveI : IsClosedImmersion t := IsClosedImmersion.spec_of_surjective _ (fun x => ⟨D k x,rfl⟩)
  haveI : Flat s := Flat.SpecMap_iff.mpr (flatL k)
  haveI : Flat t := Flat.SpecMap_iff.mpr (flatR k)
  haveI : ConnectedSpace (Spec (CommRingCat.of (chain k))) := conn k
  refine commonAux r s t ?_ ?_ ?_ A B
  · unfold s r
    rw [← Spec.map_comp]
    exact Spec.map_id _
  · unfold t r
    rw [← Spec.map_comp]
    exact Spec.map_id _
  · intro x y he
    change PrimeSpectrum.comap (L k) x = PrimeSpectrum.comap (R k) y at he
    have hm : step k 0 ∈ (PrimeSpectrum.comap (L k) x).asIdeal := (show (0 : k) ∈ (x : PrimeSpectrum k).asIdeal from Ideal.zero_mem _)
    rw [he] at hm
    exact (y : PrimeSpectrum k).isPrime.one_notMem hm

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401146.main) := by
  intro h
  obtain ⟨V,X,_,hx⟩ := h (ZMod 2) 1 (by decide)
  obtain ⟨W,Y,_,hy⟩ := h (ZMod 2) 2 (by decide)
  obtain ⟨i,⟨a⟩,_⟩ := hx (Y 0) (common _ _ _)
  obtain ⟨j,⟨b⟩,_⟩ := hx (Y 1) (common _ _ _)
  obtain ⟨l,_,hl⟩ := hy (X i) (common _ _ _)
  have e : j = i := Subsingleton.elim _ _
  subst j
  exact (by decide : (0 : Fin 2) ≠ 1) ((hl 0 ⟨a.symm⟩).trans (hl 1 ⟨b.symm⟩).symm)
