import OMAStatements.S_mo_430780
import Mathlib

open OMA.S_mo_430780
open CategoryTheory

namespace OMA430780

lemma left_calc_general (C : Type u) [Category.{v} C] (W : MorphismProperty C)
    [W.HasLeftCalculusOfFractions] :
    (∀ (D : Type u) [Category.{v} D] (L : C ⥤ D) [L.IsLocalization W],
      (∀ {X Y : C} (f : L.obj X ⟶ L.obj Y), ∃ φ : W.LeftFraction X Y, f = φ.map L (Localization.inverts L W)) ∧
      (∀ {X Y : C} (f₁ f₂ : X ⟶ Y), L.map f₁ = L.map f₂ ↔ ∃ (Y' : C) (t : Y ⟶ Y'), W t ∧ f₁ ≫ t = f₂ ≫ t) ∧
      (∀ {X Y : C} (φ ψ : W.LeftFraction X Y),
        φ.map L (Localization.inverts L W) = ψ.map L (Localization.inverts L W) ↔
          MorphismProperty.LeftFractionRel φ ψ)) ∧
    (∀ (E : Type u) [Category.{v} E] (F : C ⥤ E) (_hF : W.IsInvertedBy F),
      ∃! G : MorphismProperty.LeftFraction.Localization W ⥤ E,
        MorphismProperty.LeftFraction.Localization.Q W ⋙ G = F) := by
  refine ⟨fun D _ L _ => ⟨?_, ?_, ?_⟩, fun E _ F hF => ?_⟩
  · intro X Y f
    exact Localization.exists_leftFraction L W f
  · intro X Y f₁ f₂
    exact (MorphismProperty.map_eq_iff_postcomp L W f₁ f₂).trans
      ⟨fun ⟨Y', t, ht, heq⟩ => ⟨Y', t, ht, heq⟩, fun ⟨Y', t, ht, heq⟩ => ⟨Y', t, ht, heq⟩⟩
  · intro X Y φ ψ
    exact MorphismProperty.LeftFraction.map_eq_iff L W φ ψ
  · refine ⟨MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.lift F hF,
      MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.fac F hF,
      fun G hG => ?_⟩
    exact MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.uniq G _
      (hG.trans (MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.fac F hF).symm)

lemma wrat_id (X : ModuleCat.{0} ℤ) : Wrat (𝟙 X) :=
  ⟨fun _ hx => ⟨1, Nat.one_pos, by simpa using hx⟩,
   fun y => ⟨1, Nat.one_pos, y, by simp⟩⟩

lemma hom_map_zsmul {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) (n : ℤ) (x : M) :
    f.hom (n • x) = n • f.hom x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_zsmul, one_zsmul, map_add, ih, add_zsmul, one_zsmul]
  | pred k ih =>
    have h1 : (-(k : ℤ) - 1) • x = -(k : ℤ) • x - x := by
      rw [sub_zsmul, one_zsmul, sub_eq_add_neg]
    have h2 : (-(k : ℤ) - 1) • f.hom x = -(k : ℤ) • f.hom x - f.hom x := by
      rw [sub_zsmul, one_zsmul, sub_eq_add_neg]
    rw [h1, h2, map_sub, ih]

lemma int_smul_eq {A : Type} [AddCommGroup A] (m : Module ℤ A) (n : ℤ) (x : A) :
    m.toDistribMulAction.toDistribSMul.toSMul.smul n x = n • x := by
  have hz : m.toDistribMulAction.toDistribSMul.toSMul.smul 0 x = 0 := m.zero_smul x
  have ho : m.toDistribMulAction.toDistribSMul.toSMul.smul 1 x = x := m.one_smul x
  have ha : ∀ a b : ℤ, m.toDistribMulAction.toDistribSMul.toSMul.smul (a + b) x =
      m.toDistribMulAction.toDistribSMul.toSMul.smul a x +
      m.toDistribMulAction.toDistribSMul.toSMul.smul b x := fun a b => m.add_smul a b x
  induction n using Int.induction_on with
  | zero => rw [hz, zero_zsmul]
  | succ k ih => rw [ha, ih, ho, add_zsmul, one_zsmul]
  | pred k ih =>
    have hsub : m.toDistribMulAction.toDistribSMul.toSMul.smul (-(k : ℤ) - 1) x + x =
        m.toDistribMulAction.toDistribSMul.toSMul.smul (-(k : ℤ)) x := by
      conv_lhs => arg 2; rw [← ho]
      rw [← ha]; congr 1; omega
    have hstep := eq_sub_of_add_eq hsub
    rw [hstep, ih, sub_zsmul, one_zsmul, sub_eq_add_neg]

lemma wrat_comp {X Y Z : ModuleCat.{0} ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Wrat f) (hg : Wrat g) : Wrat (f ≫ g) := by
  constructor
  · intro x hx
    have hgx : g (f x) = 0 := hx
    obtain ⟨m, hm, hmf⟩ := hg.1 (f x) hgx
    have hfx : f ((m : ℤ) • x) = 0 := by
      change f.hom ((m : ℤ) • x) = 0
      rw [hom_map_zsmul f (m : ℤ) x]
      exact hmf
    obtain ⟨n, hn, hnx⟩ := hf.1 ((m : ℤ) • x) hfx
    exact ⟨n * m, Nat.mul_pos hn hm, by push_cast; rw [mul_smul]; exact hnx⟩
  · intro z
    obtain ⟨m, hm, y, hy⟩ := hg.2 z
    obtain ⟨n, hn, x, hx⟩ := hf.2 y
    refine ⟨n * m, Nat.mul_pos hn hm, x, ?_⟩
    change g.hom (f.hom x) = _
    rw [show f.hom x = (n : ℤ) • y from hx,
      hom_map_zsmul g (n : ℤ) y,
      show g.hom y = (m : ℤ) • z from hy]
    push_cast; rw [mul_smul]

lemma wrat_has_left_calc : Wrat.HasLeftCalculusOfFractions :=
  { id_mem := wrat_id
    comp_mem := fun _ _ hf hg => wrat_comp hf hg
    exists_leftFraction := fun {X Y} φ => by
      let pMap : φ.X' →+ (X × Y) :=
        { toFun := fun a => (φ.s a, -(φ.f a))
          map_zero' := Prod.ext (by simp) (by simp)
          map_add' := fun a b => Prod.ext (by simp) (by
            change -(φ.f.hom (a + b)) = -(φ.f.hom a) + -(φ.f.hom b)
            rw [map_add]; abel) }
      let R : AddSubgroup (X × Y) := pMap.range
      let P : ModuleCat.{0} ℤ := ModuleCat.of ℤ ((X × Y) ⧸ R)
      let mkQ_add : (X × Y) →+ ((X × Y) ⧸ R) := QuotientAddGroup.mk' R
      let f' : X ⟶ P := ModuleCat.ofHom
        { toFun := fun x => QuotientAddGroup.mk (x, (0 : Y))
          map_add' := fun x₁ x₂ => by
            change mkQ_add (x₁ + x₂, (0 : Y)) = mkQ_add (x₁, (0 : Y)) + mkQ_add (x₂, (0 : Y))
            rw [← map_add]; congr 1; exact Prod.ext rfl (add_zero 0).symm
          map_smul' := fun r x => by
            change mkQ_add (X.isModule.toDistribMulAction.toDistribSMul.toSMul.smul r x, (0 : Y)) =
              P.isModule.toDistribMulAction.toDistribSMul.toSMul.smul r (mkQ_add (x, (0 : Y)))
            rw [int_smul_eq X.isModule r x, int_smul_eq P.isModule r _, ← map_zsmul mkQ_add r (x, (0 : Y))]
            congr 1; exact Prod.ext rfl (zsmul_zero r).symm }
      let s' : Y ⟶ P := ModuleCat.ofHom
        { toFun := fun y => QuotientAddGroup.mk ((0 : X), y)
          map_add' := fun y₁ y₂ => by
            change mkQ_add ((0 : X), y₁ + y₂) = mkQ_add ((0 : X), y₁) + mkQ_add ((0 : X), y₂)
            rw [← map_add]; congr 1; exact Prod.ext (add_zero 0).symm rfl
          map_smul' := fun r y => by
            change mkQ_add ((0 : X), Y.isModule.toDistribMulAction.toDistribSMul.toSMul.smul r y) =
              P.isModule.toDistribMulAction.toDistribSMul.toSMul.smul r (mkQ_add ((0 : X), y))
            rw [int_smul_eq Y.isModule r y, int_smul_eq P.isModule r _, ← map_zsmul mkQ_add r ((0 : X), y)]
            congr 1; exact Prod.ext (zsmul_zero r).symm rfl }
      have hcomm : φ.f ≫ s' = φ.s ≫ f' := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
        change QuotientAddGroup.mk ((0 : X), φ.f a) = QuotientAddGroup.mk (φ.s a, (0 : Y))
        rw [QuotientAddGroup.eq]
        refine ⟨a, Prod.ext ?_ ?_⟩
        · change φ.s.hom a = -0 + φ.s.hom a; simp
        · change -(φ.f.hom a) = -(φ.f.hom a) + 0; simp
      have hs' : Wrat s' := by
        constructor
        · intro y hy
          have hmem : ((0 : X), y) ∈ R := (QuotientAddGroup.eq_zero_iff ((0 : X), y)).mp hy
          obtain ⟨a, ha⟩ := hmem
          have hsa : φ.s a = 0 := congrArg Prod.fst ha
          have hfa : -(φ.f a) = y := congrArg Prod.snd ha
          obtain ⟨n, hn, hna⟩ := φ.hs.1 a hsa
          refine ⟨n, hn, ?_⟩
          rw [← hfa, zsmul_neg, ← hom_map_zsmul φ.f (n : ℤ) a,
            show (n : ℤ) • a = 0 from hna, map_zero, neg_zero]
        · intro q
          obtain ⟨⟨x, y⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
          obtain ⟨n, hn, a, ha⟩ := φ.hs.2 x
          refine ⟨n, hn, (n : ℤ) • y + φ.f a, ?_⟩
          change mkQ_add ((0 : X), (n : ℤ) • y + φ.f a) = (n : ℤ) • mkQ_add (x, y)
          rw [← map_zsmul mkQ_add (n : ℤ) (x, y)]
          change QuotientAddGroup.mk ((0 : X), (n : ℤ) • y + φ.f a) = QuotientAddGroup.mk ((n : ℤ) • x, (n : ℤ) • y)
          rw [QuotientAddGroup.eq]
          refine ⟨a, Prod.ext ?_ ?_⟩
          · change φ.s.hom a = -0 + (n : ℤ) • x; simp [show φ.s.hom a = (n : ℤ) • x from ha]
          · change -(φ.f.hom a) = -((n : ℤ) • y + φ.f.hom a) + (n : ℤ) • y; abel
      exact ⟨⟨f', s', hs'⟩, hcomm⟩
    ext := fun {X' X Y} f₁ f₂ s hs heq => by
      let K : AddSubgroup Y := (f₁.hom - f₂.hom).toAddMonoidHom.range
      let Y' : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Y ⧸ K)
      let t_add : Y →+ (Y ⧸ K) := QuotientAddGroup.mk' K
      let t : Y ⟶ Y' := ModuleCat.ofHom
        { toFun := QuotientAddGroup.mk
          map_add' := fun _ _ => rfl
          map_smul' := fun r y => by
            change t_add (Y.isModule.toDistribMulAction.toDistribSMul.toSMul.smul r y) =
              Y'.isModule.toDistribMulAction.toDistribSMul.toSMul.smul r (t_add y)
            rw [int_smul_eq Y.isModule r y, int_smul_eq Y'.isModule r _]
            exact map_zsmul t_add r y }
      have ht : Wrat t := by
        constructor
        · intro y hy
          have hmem : y ∈ K := (QuotientAddGroup.eq_zero_iff y).mp hy
          obtain ⟨x, hx⟩ := hmem
          obtain ⟨n, hn, a, ha⟩ := hs.2 x
          refine ⟨n, hn, ?_⟩
          have hsub_z : (n : ℤ) • (f₁.hom x - f₂.hom x) = f₁.hom ((n : ℤ) • x) - f₂.hom ((n : ℤ) • x) := by
            rw [zsmul_sub, hom_map_zsmul f₁ (n : ℤ) x, hom_map_zsmul f₂ (n : ℤ) x]
          rw [← hx, show (f₁.hom - f₂.hom).toAddMonoidHom x = f₁.hom x - f₂.hom x from rfl,
            hsub_z, ← show s.hom a = (n : ℤ) • x from ha]
          have : (s ≫ f₁) a = (s ≫ f₂) a := by rw [heq]
          exact sub_eq_zero.mpr this
        · intro q
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
          exact ⟨1, Nat.one_pos, y, by
            change QuotientAddGroup.mk y = (1 : ℤ) • QuotientAddGroup.mk y
            simp⟩
      have hcomp : f₁ ≫ t = f₂ ≫ t := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        change QuotientAddGroup.mk (f₁.hom x) = QuotientAddGroup.mk (f₂.hom x)
        rw [QuotientAddGroup.eq]
        refine ⟨-x, ?_⟩
        change f₁.hom (-x) - f₂.hom (-x) = -(f₁.hom x) + f₂.hom x
        rw [map_neg, map_neg]; abel
      exact ⟨Y', t, ht, hcomp⟩ }

lemma wrat_2of3 {X Y Z : ModuleCat.{0} ℤ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Wrat f → Wrat (f ≫ g) → Wrat g) ∧ (Wrat g → Wrat (f ≫ g) → Wrat f) := by
  constructor
  · intro hf hfg
    constructor
    · intro y hy
      obtain ⟨m, hm, x, hx⟩ := hf.2 y
      have hfgx : (f ≫ g) x = 0 := by
        change g.hom (f.hom x) = 0
        rw [show f.hom x = (m : ℤ) • y from hx,
          hom_map_zsmul g (m : ℤ) y,
          show g.hom y = 0 from hy, zsmul_zero]
      obtain ⟨n, hn, hnx⟩ := hfg.1 x hfgx
      refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      push_cast; rw [mul_smul, ← show f.hom x = (m : ℤ) • y from hx,
        ← hom_map_zsmul f (n : ℤ) x,
        show (n : ℤ) • x = 0 from hnx, map_zero]
    · intro z
      obtain ⟨n, hn, x, hx⟩ := hfg.2 z
      exact ⟨n, hn, f x, hx⟩
  · intro hg hfg
    constructor
    · intro x hx
      have hfgx : (f ≫ g) x = 0 := by
        change g.hom (f.hom x) = 0; rw [show f.hom x = 0 from hx, map_zero]
      exact hfg.1 x hfgx
    · intro y
      obtain ⟨m, hm, x, hx⟩ := hfg.2 (g y)
      have hsub : g (f x - (m : ℤ) • y) = 0 := by
        change g.hom (f.hom x - (m : ℤ) • y) = 0
        rw [map_sub, hom_map_zsmul g (m : ℤ) y]
        change (f ≫ g) x - (m : ℤ) • g y = 0
        rw [hx, sub_self]
      obtain ⟨n, hn, hnz⟩ := hg.1 (f x - (m : ℤ) • y) hsub
      refine ⟨n * m, Nat.mul_pos hn hm, (n : ℤ) • x, ?_⟩
      rw [zsmul_sub, ← hom_map_zsmul f (n : ℤ) x, sub_eq_zero] at hnz
      change f.hom ((n : ℤ) • x) = _
      rw [hnz]; push_cast; rw [mul_smul]

lemma wrat_mulTwo : Wrat mulTwoZ :=
  ⟨fun x hx => ⟨1, Nat.one_pos, by
      change (2 : ℤ) * x = 0 at hx
      change (1 : ℤ) * x = 0
      omega⟩,
   fun y => ⟨2, by decide, y, by change (2 : ℤ) * y = (2 : ℤ) * y; rfl⟩⟩

lemma not_isIso_mulTwo : ¬ IsIso mulTwoZ := by
  intro ⟨⟨inv, _, hright⟩⟩
  have h1 := congrArg (fun k : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => k (1 : ℤ)) hright
  change (2 : ℤ) * inv (1 : ℤ) = 1 at h1
  omega

end OMA430780

theorem OMA.solution : type_of% @OMA.S_mo_430780.main :=
  ⟨OMA430780.left_calc_general, OMA430780.wrat_has_left_calc, OMA430780.wrat_2of3,
   OMA430780.wrat_mulTwo, OMA430780.not_isIso_mulTwo⟩
