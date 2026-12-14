import OMAStatements.S_mo_319596
import Mathlib

open OMA.S_mo_319596
open scoped TensorProduct

namespace Anderson
noncomputable section

lemma sectionExt (B : Type) [AddCommGroup B] :
    ∃ s : Ext1Z B →+ (B →+ QModZ), ∀ x, QuotientAddGroup.mk' (pushQModZ B).range (s x) = x := by
  let D := (pushQModZ B).range
  let : DivisibleBy (B →+ ℚ) ℤ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn f
    refine ⟨(n : ℚ)⁻¹ • f, ?_⟩
    ext b
    change n • ((n : ℚ)⁻¹ * f b) = f b
    rw [zsmul_eq_mul, mul_inv_cancel_left₀ (Int.cast_ne_zero.mpr hn)])
  let : DivisibleBy D ℤ := Function.Surjective.divisibleBy _
    (pushQModZ B).rangeRestrict_surjective (fun a n => map_zsmul _ n a)
  let : Module.Injective ℤ D := (Module.Baer.of_divisible D).injective
  obtain ⟨r, hr⟩ := Module.Injective.out D.subtype.toIntLinearMap
    D.subtype_injective LinearMap.id
  let g := AddMonoidHom.id (B →+ QModZ) - D.subtype.comp r.toAddMonoidHom
  have hg : D ≤ g.ker := by
    intro x hx
    change x - (r x).val = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val (hr ⟨x,hx⟩)).symm
  refine ⟨QuotientAddGroup.lift D g hg, ?_⟩
  intro x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective D x
  let q := QuotientAddGroup.mk' D
  change q (a - (r a).val) = q a
  rw [map_sub, show q (r a).val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (r a).property,
    sub_zero]

variable {B F P M : Type} [AddCommGroup B] [AddCommGroup F] [AddCommGroup P] [AddCommGroup M]

lemma extend [Module.Flat ℤ F]
    (p : P →ₗ[ℤ] F) (hp : Function.Surjective p)
    (u : p.ker →+ Ext1Z B) :
    ∃ v : P →+ Ext1Z B, ∀ k : p.ker, v k = u k := by
  let q : (B →+ QModZ) →+ Ext1Z B := QuotientAddGroup.mk' _
  obtain ⟨s, hs⟩ := sectionExt B
  let w := s.comp u
  let t : B →ₗ[ℤ] p.ker →ₗ[ℤ] QModZ :=
    LinearMap.flip (AddMonoidHom.toIntLinearMap
      (show p.ker →+ (B →ₗ[ℤ] QModZ) from
        { toFun := fun k => (w k).toIntLinearMap
          map_zero' := by ext b; change w 0 b = 0; simp
          map_add' := by intros x y; ext b; change w (x+y) b = w x b + w y b; simp }))
  have hi := LinearMap.lTensor_injective_of_exact_of_flat p hp p.ker.subtype
    p.ker.subtype_injective (fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by
      rintro ⟨k,rfl⟩; exact k.property⟩) B
  let : DivisibleBy QModZ ℤ := Function.Surjective.divisibleBy qToQModZ
    (QuotientAddGroup.mk'_surjective _) (fun a n => map_zsmul _ n a)
  let : Module.Injective ℤ QModZ := (Module.Baer.of_divisible QModZ).injective
  obtain ⟨g,hg⟩ := Module.Injective.out _ hi (TensorProduct.lift t)
  let v : P →+ (B →+ QModZ) :=
    { toFun := fun x => ((TensorProduct.curry g).flip x).toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  refine ⟨q.comp v, fun k => ?_⟩
  have he : v k = w k := by
    ext b
    change g (b ⊗ₜ[ℤ] (k : P)) = w k b
    exact (hg (b ⊗ₜ[ℤ] k)).trans (TensorProduct.lift.tmul b k)
  exact (congrArg q he).trans (hs (u k))

lemma factor (i : F →+ M) (hi : Function.Injective i) (f : P →+ M)
    (hf : ∀ x, f x ∈ i.range) : ∃ g : P →+ F, ∀ x, i (g x) = f x := by
  choose g h using (show ∀ x, ∃ y, i y = f x from hf)
  exact ⟨AddMonoidHom.mk' g (fun x y => hi (by rw [map_add, h, h, h, map_add])), h⟩

variable {A : Type} [AddCommGroup A]

lemma split (i : Ext1Z B →+ M) (p : M →+ (A →+ ℤ)) (h : IsShortExact i p) :
    ∃ s : (A →+ ℤ) →+ M, ∀ x, p (s x) = x := by
  let : Module.IsTorsionFree ℤ (A →+ ℤ) := ⟨by
    intro n hn f g e
    ext a
    apply hn.left
    simpa only [AddMonoidHom.smul_apply, smul_eq_mul] using DFunLike.congr_fun e a⟩
  let l := p.toIntLinearMap
  obtain ⟨u,hu⟩ := factor i h.1 l.ker.subtype.toAddMonoidHom
    (fun k => (h.2.2 k).mp k.property)
  obtain ⟨v,hv⟩ := extend l h.2.1 u
  let g := AddMonoidHom.id M - i.comp v
  have hg (x y : M) (e : p x = p y) : g x = g y := by
    rw [← sub_eq_zero, ← map_sub]
    let k : l.ker := ⟨x-y, show p (x-y) = 0 by rw [map_sub,e,sub_self]⟩
    change k.val - i (v k.val) = 0
    rw [hv k,hu]
    exact sub_self _
  choose t ht using h.2.1
  refine ⟨AddMonoidHom.mk' (fun x => g (t x)) (fun x y => ?_), fun x => ?_⟩
  · rw [← map_add]
    apply hg
    rw [map_add,ht,ht,ht]
  · change p (t x - i (v (t x))) = x
    rw [map_sub,ht,(h.2.2 _).mpr ⟨_,rfl⟩,sub_zero]

lemma cast_zero (x : ℚ) : qToQModZ x = 0 ↔ ∃ z : ℤ, (z : ℚ) = x :=
  QuotientAddGroup.eq_zero_iff (N := (Int.castAddHom ℚ).range) x

lemma sequence (h : AndersonDualLES A B M) :
    ∃ (i : Ext1Z B →+ M) (p : M →+ (A →+ ℤ)),
      (∀ f, i (QuotientAddGroup.mk f) = h.delta f) ∧
      (∀ x a, ((p x a : ℤ) : ℚ) = h.alpha x a) ∧ IsShortExact i p := by
  let c : (A →+ ℤ) →+ (A →+ ℚ) :=
    AddMonoidHom.mk' (fun f => (Int.castAddHom ℚ).comp f) (by intros; ext; simp)
  have hc : Function.Injective c := by
    intro f g e
    ext a
    exact Int.cast_injective (α := ℚ) (DFunLike.congr_fun e a)
  have eq (f : A →+ ℚ) : f ∈ h.alpha.range ↔ f ∈ c.range := by
    rw [← h.exact_push]
    constructor
    · intro e
      obtain ⟨g,hg⟩ := factor (Int.castAddHom ℚ) (Int.cast_injective (α := ℚ)) f
        (fun a => (cast_zero _).mp (DFunLike.congr_fun e a))
      exact ⟨g,AddMonoidHom.ext hg⟩
    · rintro ⟨g,rfl⟩
      ext a
      exact (cast_zero _).mpr ⟨g a,rfl⟩
  obtain ⟨p,hp⟩ := factor c hc h.alpha (fun x => (eq _).mp ⟨x,rfl⟩)
  let i := QuotientAddGroup.lift (pushQModZ B).range h.delta
    (fun f hf => (h.exact_delta f).mpr hf)
  refine ⟨i,p,fun _ => rfl,fun x a => DFunLike.congr_fun (hp x) a, ?_, ?_, ?_⟩
  · intro x y e
    rw [← sub_eq_zero]
    have hz : i (x-y) = 0 := by rw [map_sub,e,sub_self]
    obtain ⟨f,hf⟩ := QuotientAddGroup.mk'_surjective (pushQModZ B).range (x-y)
    rw [← hf] at hz ⊢
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((h.exact_delta f).mp hz)
  · intro f
    obtain ⟨x,hx⟩ := (eq (c f)).mpr ⟨f,rfl⟩
    exact ⟨x,hc ((hp x).trans hx)⟩
  · intro x
    rw [← hc.eq_iff, hp, map_zero,h.exact_alpha]
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨QuotientAddGroup.mk f,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (pushQModZ B).range y
      exact ⟨f,rfl⟩

lemma nonzero : ∃ x : Ext1Z QModZ, x ≠ 0 := by
  refine ⟨QuotientAddGroup.mk (AddMonoidHom.id QModZ), fun e => ?_⟩
  obtain ⟨f,hf⟩ := (QuotientAddGroup.eq_zero_iff
    (N := (pushQModZ QModZ).range) (AddMonoidHom.id QModZ)).mp e
  let a := qToQModZ (1/2)
  have ha : a + a = 0 := by
    unfold a
    rw [← map_add]
    exact (cast_zero _).mpr ⟨1,by norm_num⟩
  have he := congrArg f ha
  rw [map_add,map_zero] at he
  have hz : f a = 0 := by linarith
  have h : qToQModZ (f a) = a := DFunLike.congr_fun hf a
  rw [hz,map_zero] at h
  obtain ⟨z,hz'⟩ := (cast_zero (1/2)).mp h.symm
  have h2 : (2 : ℚ) * z = 1 := by linarith
  have : 2 * z = 1 := by exact_mod_cast h2
  omega

abbrev X := Ext1Z QModZ
abbrev Y := ℤ →+ ℤ

lemma prodExact : IsShortExact (AddMonoidHom.inl X Y) (AddMonoidHom.snd X Y) := by
  refine ⟨fun _ _ h => congrArg Prod.fst h, fun y => ⟨(0,y),rfl⟩, ?_⟩
  rintro ⟨x,y⟩
  constructor
  · intro h
    change y = 0 at h
    exact ⟨x,Prod.ext rfl h.symm⟩
  · rintro ⟨z,hz⟩
    exact (congrArg Prod.snd hz).symm

end
end Anderson

open Anderson

theorem OMA.solution : type_of% @OMA.S_mo_319596.main := by
  refine ⟨?_, fun _ _ _ _ _ _ i p h => Anderson.split i p h, ?_⟩
  · intro A B I _ _ _ h
    obtain ⟨i,p,hi,hp,he⟩ := sequence h
    exact ⟨i,p,hi,hp,he,Anderson.split i p he⟩
  · obtain ⟨e,he⟩ := nonzero
    let m : (X × Y) →+ (X × Y) :=
      AddMonoidHom.mk' (fun x => (x.2 1 • e,0)) (by
        intro x y
        simp [add_smul])
    refine ⟨ℤ,QModZ,X × Y,ℤ,QModZ,X × Y,
      inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      AddMonoidHom.inl X Y,AddMonoidHom.snd X Y,
      AddMonoidHom.inl X Y,AddMonoidHom.snd X Y,0,0,m,
      prodExact,prodExact,?_,?_,?_⟩
    · intro f
      have hf : f.comp (0 : QModZ →+ QModZ) = 0 := by ext; simp
      rw [hf]
      change ((0 : ℤ) • e,(0 : Y)) = ((QuotientAddGroup.mk 0 : X),0)
      simp
    · intro x
      ext z
      simp [m]
    · intro s t hs _
      refine ⟨AddMonoidHom.id ℤ, fun h => he ?_⟩
      have hz : (AddMonoidHom.id ℤ).comp (0 : ℤ →+ ℤ) = 0 := by ext; simp
      rw [hz,map_zero] at h
      have h' : (s (AddMonoidHom.id ℤ)).2 1 • e = 0 := congrArg Prod.fst h
      have h1 : (s (AddMonoidHom.id ℤ)).2 = AddMonoidHom.id ℤ := hs _
      simpa [h1] using h'
