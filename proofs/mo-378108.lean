import OMAStatements.S_mo_378108
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Algebra.Algebra.TransferInstance
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Algebra.Shrink

open CategoryTheory OMA.S_mo_378108
universe u
namespace ClosureAux

lemma sizes (T : Type u) [Nonempty T] (C : Type (u+1)) (P : ZFSet.{u} → Prop)
    (π : C → ZFSet.{u})
    (realize : ∀ s : ZFSet.{u}, (↥s ≃ T) → P s ∧ ∃ c, π c = s) :
    (¬ ∃ S : ZFSet.{u}, ∀ s, P s ↔ s ∈ S) ∧ ¬ Small.{u} C ∧ Nonempty C := by
  let f (o : Ordinal.{u}) (x : T) :=
    ZFSet.pair o.toZFSet (Ordinal.typein WellOrderingRel x).toZFSet
  have inj (o) : Function.Injective (f o) := by
    intro x y h
    exact Ordinal.typein_injective WellOrderingRel
      (Ordinal.toZFSet_injective (ZFSet.pair_injective h).2)
  let S (o) := ZFSet.range (f o)
  have hi : Function.Injective S := by
    intro a b h
    have hm : f a (Classical.arbitrary T) ∈ S b := h ▸ ZFSet.mem_range_self _
    obtain ⟨x, hx⟩ := ZFSet.mem_range.mp hm
    exact Ordinal.toZFSet_injective (ZFSet.pair_injective hx.symm).1
  have hr (o) : P (S o) ∧ ∃ c, π c = S o := by
    apply realize
    exact (Equiv.setCongr (ZFSet.coe_range (f o))).trans (Equiv.ofInjective _ (inj o)).symm
  choose g hg using fun o => (hr o).2
  refine ⟨?_, ?_, ⟨g 0⟩⟩
  · rintro ⟨A, hA⟩
    let j : Ordinal.{u} → A := fun o => ⟨S o, (hA _).mp (hr o).1⟩
    exact not_small_ordinal.{u,u} (small_of_injective (f := j) fun _ _ h =>
      hi (congrArg Subtype.val h))
  · intro h
    apply not_small_ordinal.{u,u}
    apply small_of_injective (f := g)
    intro a b hab
    exact hi ((hg a).symm.trans ((congrArg π hab).trans (hg b)))

variable (K : Type u) [Field K]

lemma sepReal (s : ZFSet.{u}) (e : ↥s ≃ SeparableClosure K) :
    sepClosureCarriers K s ∧ ∃ c : SepClosureObj K, c.1.1 = s := by
  let : Field s := e.field
  let : Algebra K s := Equiv.algebra K e
  let a : s ≃ₐ[K] SeparableClosure K := Equiv.algEquiv K e
  have : IsSepClosed (SeparableClosure K) := IsSepClosure.sep_closed K
  have h : IsSepClosure K s := by
    refine ⟨⟨fun p hp => ?_⟩, ⟨fun x => IsSeparable.of_algHom a.toAlgHom ?_⟩⟩
    · have h := (IsSepClosed.splits_codomain (f := a.toRingEquiv.toRingHom) p hp).map
        a.symm.toRingEquiv.toRingHom
      have he : a.symm.toRingEquiv.toRingHom.comp a.toRingEquiv.toRingHom =
          RingHom.id s := RingHom.ext fun x => a.symm_apply_apply x
      rwa [Polynomial.map_map, he, Polynomial.map_id] at h
    · exact Algebra.IsSeparable.isSeparable K _
  exact ⟨⟨_, _, h⟩, ⟨⟨⟨s, _, _⟩, h⟩, rfl⟩⟩

lemma algReal (s : ZFSet.{u}) (e : ↥s ≃ AlgebraicClosure K) :
    algClosureCarriers K s ∧ ∃ c : AlgClosureObj K, c.1.1 = s := by
  let : Field s := e.field
  let : Algebra K s := Equiv.algebra K e
  let a : s ≃ₐ[K] AlgebraicClosure K := Equiv.algEquiv K e
  have h : IsAlgClosure K s := by
    refine ⟨⟨fun p => ?_⟩, Algebra.IsAlgebraic.of_injective a.toAlgHom a.injective⟩
    have h := (IsAlgClosed.splits (p.map a.toRingEquiv.toRingHom)).map
      a.symm.toRingEquiv.toRingHom
    have he : a.symm.toRingEquiv.toRingHom.comp a.toRingEquiv.toRingHom =
        RingHom.id s := RingHom.ext fun x => a.symm_apply_apply x
    rwa [Polynomial.map_map, he, Polynomial.map_id] at h
  exact ⟨⟨_, _, h⟩, ⟨⟨⟨s, _, _⟩, h⟩, rfl⟩⟩

lemma connected {C : Type (u+1)} [Groupoid.{u+1} C]
    (h : ∀ A B : C, Nonempty (A ⟶ B)) (L : C)
    (G : Type (u+1)) [Group G] (e : G ≃ (L ⟶ L))
    (one : e 1 = 𝟙 L) (mul : ∀ f g, e (g * f) = e f ≫ e g) :
    Nonempty (C ≌ SingleObj G) := by
  let F : SingleObj G ⥤ C :=
    { obj := fun _ => L
      map := fun f => e f
      map_id := fun _ => one
      map_comp := fun f g => mul f g }
  have : F.IsEquivalence :=
    ⟨⟨fun {_ _} _ _ hfg => e.injective hfg⟩,
      ⟨fun {_ _} f => e.surjective f⟩,
      ⟨fun Y => ⟨SingleObj.star G, ⟨asIso (Classical.choice (h L Y))⟩⟩⟩⟩
  exact ⟨F.asEquivalence.symm⟩

lemma ess {C : Type (u+1)} [Groupoid.{u+1} C] (K : Type u) [Field K]
    (s : ZFSet.{u}) [Field s] [Algebra K s]
    (h : Nonempty (C ≌ SingleObj (s ≃ₐ[K] s))) : EssentiallySmall.{u} C := by
  let a := (Shrink.algEquiv.{u} K s).symm
  have : Small.{u} (s ≃ₐ[K] s) := small_map (AlgEquiv.equivCongr a a)
  apply (essentiallySmall_congr (Classical.choice h)).mpr
  have : Small.{u} (SingleObj (s ≃ₐ[K] s)) := by infer_instance
  have : LocallySmall.{u} (SingleObj (s ≃ₐ[K] s)) :=
    ⟨fun _ _ => inferInstanceAs (Small.{u} (s ≃ₐ[K] s))⟩
  exact essentiallySmall_of_small_of_locallySmall _

end ClosureAux

open ClosureAux

theorem OMA.solution : type_of% @OMA.S_mo_378108.main := by
  constructor
  · intro K _
    obtain ⟨hp, hs, hn⟩ := sizes (SeparableClosure K) (SepClosureObj K)
      (sepClosureCarriers K) (fun c => c.1.1) (sepReal K)
    have hc (A B : SepClosureObj K) : Nonempty (A ⟶ B) := by
      let : Field A.1.1 := A.1.2.1
      let : Algebra K A.1.1 := A.1.2.2
      let : Field B.1.1 := B.1.2.1
      let : Algebra K B.1.1 := B.1.2.2
      have : IsSepClosure K A.1.1 := A.2
      have : IsSepClosure K B.1.1 := B.2
      exact ⟨IsSepClosure.equiv K A.1.1 B.1.1⟩
    have he (L : SepClosureObj K) :
        letI : Field L.1.1 := L.1.2.1
        letI : Algebra K L.1.1 := L.1.2.2
        Nonempty (SepClosureObj K ≌ SingleObj (L.1.1 ≃ₐ[K] L.1.1)) := by
      let : Field L.1.1 := L.1.2.1
      let : Algebra K L.1.1 := L.1.2.2
      exact connected hc L (L.1.1 ≃ₐ[K] L.1.1) (Equiv.refl _) rfl (fun _ _ => rfl)
    have hm : EssentiallySmall (SepClosureObj K) := by
      let L := Classical.choice hn
      let : Field L.1.1 := L.1.2.1
      let : Algebra K L.1.1 := L.1.2.2
      exact ess K L.1.1 (he L)
    refine ⟨hp, hs, hn, hc, hm, he, ?_⟩
    intro A B φ ψ
    let : Field A.1.1 := A.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Field B.1.1 := B.1.2.1
    let : Algebra K B.1.1 := B.1.2.2
    let f : A.1.1 ≃ₐ[K] B.1.1 := φ
    let g : A.1.1 ≃ₐ[K] B.1.1 := ψ
    refine ⟨f.symm.trans g, fun σ => AlgEquiv.ext fun y => ?_⟩
    change g (σ (g.symm y)) = g (f.symm (f (σ (f.symm (f (g.symm y))))))
    simp
  · intro K _
    obtain ⟨hp, hs, hn⟩ := sizes (AlgebraicClosure K) (AlgClosureObj K)
      (algClosureCarriers K) (fun c => c.1.1) (algReal K)
    have hc (A B : AlgClosureObj K) : Nonempty (A ⟶ B) := by
      let : Field A.1.1 := A.1.2.1
      let : Algebra K A.1.1 := A.1.2.2
      let : Field B.1.1 := B.1.2.1
      let : Algebra K B.1.1 := B.1.2.2
      have : IsAlgClosure K A.1.1 := A.2
      have : IsAlgClosure K B.1.1 := B.2
      exact ⟨IsAlgClosure.equiv K A.1.1 B.1.1⟩
    have he (L : AlgClosureObj K) :
        letI : Field L.1.1 := L.1.2.1
        letI : Algebra K L.1.1 := L.1.2.2
        Nonempty (AlgClosureObj K ≌ SingleObj (L.1.1 ≃ₐ[K] L.1.1)) := by
      let : Field L.1.1 := L.1.2.1
      let : Algebra K L.1.1 := L.1.2.2
      exact connected hc L (L.1.1 ≃ₐ[K] L.1.1) (Equiv.refl _) rfl (fun _ _ => rfl)
    have hm : EssentiallySmall (AlgClosureObj K) := by
      let L := Classical.choice hn
      let : Field L.1.1 := L.1.2.1
      let : Algebra K L.1.1 := L.1.2.2
      exact ess K L.1.1 (he L)
    exact ⟨hp, hs, hn, hc, hm, he⟩
