import OMAStatements.S_mo_259840
import Mathlib

namespace OMA.P_mo_259840

open CategoryTheory TopologicalSpace OMA.S_mo_259840

private lemma opensImgMono {X : Type u} [TopologicalSpace X] {U : Opens X} {V₁ V₂ : Opens U}
    (h : V₁ ≤ V₂) : opensImg U V₁ ≤ opensImg U V₂ :=
  fun _ ⟨z, hz, heq⟩ => ⟨z, h hz, heq⟩

private lemma pre_img_eq {X : Type u} [TopologicalSpace X] (U : Opens X) (V : Opens U) :
    opensPre U (opensImg U V) = V := by
  ext x; simp [opensPre, opensImg]

private lemma img_pre_le {X : Type u} [TopologicalSpace X] (U W : Opens X) :
    opensImg U (opensPre U W) ≤ W := by
  rintro x ⟨⟨y, _⟩, hyW, rfl⟩; exact hyW

private lemma img_pre_eq_of_le {X : Type u} [TopologicalSpace X] (U W : Opens X) (h : W ≤ U) :
    opensImg U (opensPre U W) = W := by
  ext x; constructor
  · rintro ⟨⟨y, _⟩, hyW, rfl⟩; exact hyW
  · intro hx; exact ⟨⟨x, h hx⟩, hx, rfl⟩

private lemma sheaf_sep {X : Type u} [TopologicalSpace X] {G : AbShPre X} (hG : IsSheaf G)
    {W : Opens X} {ι : Type u} (V : ι → Opens X) (hle : ∀ i, V i ≤ W)
    (hcov : ∀ x ∈ W, ∃ i, x ∈ V i) {a b : G.obj (Opposite.op W)}
    (heq : ∀ i, G.map (homOfLE (hle i)).op a = G.map (homOfLE (hle i)).op b) :
    a = b := by
  have hcomp : ∀ i j,
      G.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (G.map (homOfLE (hle i)).op a) =
      G.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (G.map (homOfLE (hle j)).op a) := by
    intro i j
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    congr 1
  obtain ⟨_, _, huniq⟩ := hG W ι V hle hcov (fun i => G.map (homOfLE (hle i)).op a) hcomp
  exact (huniq a fun _ => rfl).trans (huniq b fun i => (heq i).symm).symm

private def extByZero_congr_iso {X : Type u} [TopologicalSpace X] (U : Opens X)
    {F₁ F₂ : AbShPre U} (e : F₁ ≅ F₂) : extByZero U F₁ ≅ extByZero U F₂ where
  hom := extByZeroMap U e.hom
  inv := extByZeroMap U e.inv
  hom_inv_id := by
    apply NatTrans.ext; funext W; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
    exact congrArg (fun φ => φ s.1) (congrArg (fun η => η.app (Opposite.op (opensPre U W.unop))) e.hom_inv_id)
  inv_hom_id := by
    apply NatTrans.ext; funext W; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
    exact congrArg (fun φ => φ s.1) (congrArg (fun η => η.app (Opposite.op (opensPre U W.unop))) e.inv_hom_id)

private lemma extByZero_isSheaf {X : Type u} [TopologicalSpace X] (U : Opens X)
    (F : AbShPre U) (hF : IsSheaf F) : IsSheaf (extByZero U F) := by
  intro W ι V hVW hcov s hcomp
  have hpre_le : ∀ i, opensPre U (V i) ≤ opensPre U W :=
    fun i => opensPreMono (U := U) (hVW i)
  have hpre_cov : ∀ x ∈ opensPre U W, ∃ i, x ∈ opensPre U (V i) :=
    fun x hx => hcov x.1 hx
  have hpre_comp : ∀ i j,
      F.map (homOfLE (inf_le_left : opensPre U (V i) ⊓ opensPre U (V j) ≤ _)).op (s i).1 =
      F.map (homOfLE (inf_le_right : opensPre U (V i) ⊓ opensPre U (V j) ≤ _)).op (s j).1 :=
    fun i j => congrArg Subtype.val (hcomp i j)
  obtain ⟨t, ht, huniq⟩ := hF (opensPre U W) ι (fun i => opensPre U (V i))
    hpre_le hpre_cov (fun i => (s i).1) hpre_comp
  have hvan : ∀ x ∈ W, x ∉ U → ∃ O : Opens X, x ∈ O ∧ ∃ h : O ≤ W,
      F.map (homOfLE (opensPreMono (U := U) h)).op t = 0 := by
    intro x hxW hxU
    obtain ⟨i, hxi⟩ := hcov x hxW
    obtain ⟨O, hxO, hOV, h0⟩ := (s i).2 x hxi hxU
    refine ⟨O, hxO, hOV.trans (hVW i), ?_⟩
    have hc := congrArg (fun φ => φ t) (F.map_comp (homOfLE (hpre_le i)).op (homOfLE (opensPreMono (U := U) hOV)).op)
    simp only [ConcreteCategory.comp_apply] at hc
    exact hc.trans (by rw [ht i, h0])
  refine ⟨⟨t, hvan⟩, fun i => Subtype.ext (ht i), fun t' ht' =>
    Subtype.ext (huniq t'.1 fun i => congrArg Subtype.val (ht' i))⟩

private lemma resU_extByZero_iso {X : Type u} [TopologicalSpace X] (U : Opens X)
    (F : AbShPre U) : Nonempty (resU U (extByZero U F) ≅ F) := by
  refine ⟨NatIso.ofComponents (fun V => AddEquiv.toAddCommGrpIso
    { toFun := fun s => F.map (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop))) s.1
      invFun := fun x => ⟨F.map (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop).symm)) x,
        fun y hy hyU => by rcases hy with ⟨z, _, rfl⟩; exact absurd z.2 hyU⟩
      left_inv := fun s => Subtype.ext <| by
        change F.map _ (F.map _ s.1) = s.1
        rw [← Functor.map_comp_apply, eqToHom_trans, eqToHom_refl, F.map_id]; rfl
      right_inv := fun x => by
        change F.map _ (F.map _ x) = x
        rw [← Functor.map_comp_apply, eqToHom_trans, eqToHom_refl, F.map_id]; rfl
      map_add' := fun a b => map_add _ a.1 b.1 }) ?_⟩
  intro V₁ V₂ h
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
  change F.map _ (F.map _ s.1) = F.map _ (F.map _ s.1)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  congr 1

private lemma glue_ext {X : Type u} [TopologicalSpace X] (U : Opens X)
    {F : AbShPre U} {G : AbShPre X} (hG : IsSheaf G) (θ : F ⟶ resU U G)
    (W : Opens X) (s : extByZeroSub U F W) :
    ∃! g : G.obj (Opposite.op W),
      G.map (homOfLE (img_pre_le U W)).op g =
        θ.app (Opposite.op (opensPre U W)) s.1 ∧
      ∀ (V : Opens X) (hVW : V ≤ W),
        F.map (homOfLE (opensPreMono (U := U) hVW)).op s.1 = 0 →
        G.map (homOfLE hVW).op g = 0 := by
  let idx := Option { p : X // p ∈ W ∧ p ∉ U }
  let Vfam : idx → Opens X := fun o =>
    match o with
    | none => opensImg U (opensPre U W)
    | some p => (s.2 p.1 p.2.1 p.2.2).choose
  have hVle : ∀ o, Vfam o ≤ W := fun o => by
    cases o with
    | none => exact img_pre_le U W
    | some p => exact (s.2 p.1 p.2.1 p.2.2).choose_spec.2.choose
  have hVcov : ∀ x ∈ W, ∃ o, x ∈ Vfam o := fun x hxW => by
    by_cases hxU : x ∈ U
    · exact ⟨none, ⟨x, hxU⟩, hxW, rfl⟩
    · exact ⟨some ⟨x, hxW, hxU⟩, (s.2 x hxW hxU).choose_spec.1⟩
  let sfam : ∀ o, G.obj (Opposite.op (Vfam o)) := fun o =>
    match o with
    | none => θ.app (Opposite.op (opensPre U W)) s.1
    | some _ => 0
  have hzero_on : ∀ (p : { p : X // p ∈ W ∧ p ∉ U }) (Z : Opens X)
      (hZ1 : Z ≤ Vfam none) (hZ2 : Z ≤ opensImg U (opensPre U (Vfam (some p)))),
      G.map (homOfLE hZ1).op (sfam none) = 0 := by
    intro p Z hZ1 hZ2
    have hpre_le' : opensPre U (Vfam (some p)) ≤ opensPre U W :=
      opensPreMono (U := U) (s.2 p.1 p.2.1 p.2.2).choose_spec.2.choose
    have hθ0 : G.map (homOfLE (opensImgMono hpre_le' :
        opensImg U (opensPre U (Vfam (some p))) ≤ Vfam none)).op (sfam none) = 0 := by
      have hn := congrArg (fun φ => φ s.1) (θ.naturality (homOfLE hpre_le').op)
      simp only [ConcreteCategory.comp_apply] at hn
      refine hn.symm.trans ?_
      change θ.app _ (F.map (homOfLE hpre_le').op s.1) = 0
      rw [(s.2 p.1 p.2.1 p.2.2).choose_spec.2.choose_spec, map_zero]
    have hc := G.map_comp
      (homOfLE (opensImgMono hpre_le' : opensImg U (opensPre U (Vfam (some p))) ≤ Vfam none)).op
      (homOfLE hZ2).op
    have hEq : (homOfLE hZ1).op =
        (homOfLE (opensImgMono hpre_le' : opensImg U (opensPre U (Vfam (some p))) ≤ Vfam none)).op ≫
        (homOfLE hZ2).op := rfl
    rw [hEq, hc]
    change G.map (homOfLE hZ2).op (G.map _ (sfam none)) = 0
    rw [hθ0, map_zero]
  have hVcomp : ∀ i j,
      G.map (homOfLE (inf_le_left : Vfam i ⊓ Vfam j ≤ Vfam i)).op (sfam i) =
      G.map (homOfLE (inf_le_right : Vfam i ⊓ Vfam j ≤ Vfam j)).op (sfam j) := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some p =>
        rw [show sfam (some p) = 0 from rfl, map_zero]
        exact hzero_on p _ inf_le_left (by rintro x ⟨⟨⟨y, hyU⟩, _, rfl⟩, hxV⟩; exact ⟨⟨y, hyU⟩, hxV, rfl⟩)
    | some p =>
      cases j with
      | none =>
        rw [show sfam (some p) = 0 from rfl, map_zero]
        exact (hzero_on p _ inf_le_right (by rintro x ⟨hxV, ⟨⟨y, hyU⟩, _, rfl⟩⟩; exact ⟨⟨y, hyU⟩, hxV, rfl⟩)).symm
      | some q => simp [sfam]
  obtain ⟨g, hg, hguniq⟩ := hG W idx Vfam hVle hVcov sfam hVcomp
  have hVvan : ∀ (V : Opens X) (hVW : V ≤ W),
      F.map (homOfLE (opensPreMono (U := U) hVW)).op s.1 = 0 →
      G.map (homOfLE hVW).op g = 0 := by
    intro V hVW hs0
    refine sheaf_sep hG (fun o : idx => V ⊓ Vfam o) (fun _ => inf_le_left)
      (fun x hxV => let ⟨o, ho⟩ := hVcov x (hVW hxV); ⟨o, hxV, ho⟩) ?_
    intro o
    rw [map_zero]
    cases o with
    | none =>
      have hle : V ⊓ Vfam none ≤ opensImg U (opensPre U V) := by
        rintro x ⟨hxV, ⟨⟨y, hyU⟩, _, rfl⟩⟩; exact ⟨⟨y, hyU⟩, hxV, rfl⟩
      have hθ0 : G.map (homOfLE (opensImgMono (opensPreMono (U := U) hVW) :
          opensImg U (opensPre U V) ≤ Vfam none)).op (G.map (homOfLE (hVle none)).op g) = 0 := by
        rw [hg none]
        have hn := congrArg (fun φ => φ s.1) (θ.naturality (homOfLE (opensPreMono (U := U) hVW)).op)
        simp only [ConcreteCategory.comp_apply] at hn
        exact hn.symm.trans (by
          change θ.app _ (F.map (homOfLE (opensPreMono (U := U) hVW)).op s.1) = 0
          rw [hs0, map_zero])
      rw [← Functor.map_comp_apply]
      have hEq : (homOfLE hVW).op ≫ (homOfLE (inf_le_left : V ⊓ Vfam none ≤ V)).op =
          (homOfLE (hVle none)).op ≫
          (homOfLE (opensImgMono (opensPreMono (U := U) hVW) : opensImg U (opensPre U V) ≤ Vfam none)).op ≫
          (homOfLE hle).op := rfl
      rw [hEq, Functor.map_comp_apply, Functor.map_comp_apply, hθ0, map_zero]
    | some p =>
      rw [← Functor.map_comp_apply]
      have hEq : (homOfLE hVW).op ≫ (homOfLE (inf_le_left : V ⊓ Vfam (some p) ≤ V)).op =
          (homOfLE (hVle (some p))).op ≫ (homOfLE (inf_le_right : V ⊓ Vfam (some p) ≤ Vfam (some p))).op := rfl
      rw [hEq, Functor.map_comp_apply, hg (some p), show sfam (some p) = 0 from rfl, map_zero]
  exact ⟨g, ⟨hg none, hVvan⟩, fun g' ⟨hg'n, hg'v⟩ =>
    hguniq g' fun o => by
      cases o with
      | none => exact hg'n
      | some p => exact hg'v _ (s.2 p.1 p.2.1 p.2.2).choose_spec.2.choose (s.2 p.1 p.2.1 p.2.2).choose_spec.2.choose_spec⟩

set_option maxHeartbeats 800000 in
private lemma extByZero_adj {X : Type u} [TopologicalSpace X] (U : Opens X)
    (F : AbShPre U) (G : AbShPre X) (hG : IsSheaf G) :
    Nonempty ((extByZero U F ⟶ G) ≃ (F ⟶ resU U G)) := by
  let toF : (extByZero U F ⟶ G) → (F ⟶ resU U G) := fun η =>
    { app := fun V =>
        AddCommGrpCat.ofHom <| AddMonoidHom.mk'
          (fun x => η.app (Opposite.op (opensImg U V.unop))
            ⟨F.map (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop).symm)) x,
              fun y hy hyU => by rcases hy with ⟨z, _, rfl⟩; exact absurd z.2 hyU⟩)
          (fun a b => by
            have hadd : (⟨F.map (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop).symm)) (a + b),
                fun y hy hyU => by rcases hy with ⟨z, _, rfl⟩; exact absurd z.2 hyU⟩ :
                  extByZeroSub U F (opensImg U V.unop)) =
                ⟨F.map (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop).symm)) a,
                  fun y hy hyU => by rcases hy with ⟨z, _, rfl⟩; exact absurd z.2 hyU⟩ +
                ⟨F.map (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop).symm)) b,
                  fun y hy hyU => by rcases hy with ⟨z, _, rfl⟩; exact absurd z.2 hyU⟩ :=
              Subtype.ext (map_add _ a b)
            exact (congrArg (η.app (Opposite.op (opensImg U V.unop))) hadd).trans (map_add _ _ _))
      naturality := fun {V₁ V₂} h => by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
        have hn := congrArg (fun φ => φ ⟨F.map (eqToHom (congrArg Opposite.op (pre_img_eq U V₁.unop).symm)) x,
            fun y hy hyU => by rcases hy with ⟨z, _, rfl⟩; exact absurd z.2 hyU⟩)
          (η.naturality (homOfLE (opensImgMono (leOfHom h.unop))).op)
        simp only [ConcreteCategory.comp_apply] at hn
        change η.app (Opposite.op (opensImg U V₂.unop))
            ⟨F.map (eqToHom (congrArg Opposite.op (pre_img_eq U V₂.unop).symm)) (F.map h x), _⟩ =
          G.map (homOfLE (opensImgMono (leOfHom h.unop))).op
            (η.app (Opposite.op (opensImg U V₁.unop))
              ⟨F.map (eqToHom (congrArg Opposite.op (pre_img_eq U V₁.unop).symm)) x, _⟩)
        refine Eq.trans ?_ hn
        change η.app _ ⟨F.map _ (F.map h x), _⟩ = η.app _ ⟨F.map _ (F.map _ x), _⟩
        congr 1; apply Subtype.ext
        change F.map _ (F.map _ x) = F.map _ (F.map _ x)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        congr 1 }
  let fromF : (F ⟶ resU U G) → (extByZero U F ⟶ G) := fun θ =>
    { app := fun W => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
        (fun s => (glue_ext U hG θ W.unop s).choose)
        (fun a b => (glue_ext U hG θ W.unop (a + b)).unique
          (glue_ext U hG θ W.unop (a + b)).choose_spec.1
          ⟨by rw [map_add, (glue_ext U hG θ W.unop a).choose_spec.1.1,
                (glue_ext U hG θ W.unop b).choose_spec.1.1]
              exact (map_add (θ.app (Opposite.op (opensPre U W.unop))).hom a.1 b.1).symm,
           fun V hVW hs => by
             let idx := Option { p : X // p ∈ V ∧ p ∉ U }
             let Oa : ∀ p : { p : X // p ∈ V ∧ p ∉ U }, Opens X := fun p =>
               (a.2 p.1 (hVW p.2.1) p.2.2).choose
             let Ob : ∀ p : { p : X // p ∈ V ∧ p ∉ U }, Opens X := fun p =>
               (b.2 p.1 (hVW p.2.1) p.2.2).choose
             let Vfam : idx → Opens X := fun o =>
               match o with
               | none => opensImg U (opensPre U V)
               | some p => V ⊓ Oa p ⊓ Ob p
             have hVle : ∀ o, Vfam o ≤ V := fun o => by
               cases o with
               | none => exact img_pre_le U V
               | some p => exact inf_le_left.trans inf_le_left
             have hVcov : ∀ x ∈ V, ∃ o, x ∈ Vfam o := fun x hxV => by
               by_cases hxU : x ∈ U
               · exact ⟨none, ⟨x, hxU⟩, hxV, rfl⟩
               · exact ⟨some ⟨x, hxV, hxU⟩, ⟨hxV, (a.2 x (hVW hxV) hxU).choose_spec.1⟩,
                   (b.2 x (hVW hxV) hxU).choose_spec.1⟩
             refine sheaf_sep hG Vfam hVle hVcov ?_
             intro o
             rw [map_zero, map_add, map_add, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
             cases o with
             | none =>
               have hEq : (homOfLE hVW).op ≫ (homOfLE (hVle none)).op =
                   (homOfLE (img_pre_le U W.unop)).op ≫
                   (homOfLE (opensImgMono (opensPreMono (U := U) hVW))).op := rfl
               rw [hEq, Functor.map_comp_apply, Functor.map_comp_apply,
                 (glue_ext U hG θ W.unop a).choose_spec.1.1,
                 (glue_ext U hG θ W.unop b).choose_spec.1.1]
               let ga : G.obj (Opposite.op (opensImg U (opensPre U W.unop))) := θ.app _ a.1
               let gb : G.obj (Opposite.op (opensImg U (opensPre U W.unop))) := θ.app _ b.1
               change G.map (homOfLE (opensImgMono (opensPreMono (U := U) hVW))).op ga +
                 G.map (homOfLE (opensImgMono (opensPreMono (U := U) hVW))).op gb = 0
               rw [← map_add (G.map (homOfLE (opensImgMono (opensPreMono (U := U) hVW))).op).hom ga gb]
               change G.map (homOfLE (opensImgMono (opensPreMono (U := U) hVW))).op
                 (θ.app _ a.1 + θ.app _ b.1) = 0
               rw [← map_add (θ.app (Opposite.op (opensPre U W.unop))).hom a.1 b.1]
               have hn := congrArg (fun φ => φ (a.1 + b.1))
                 (θ.naturality (homOfLE (opensPreMono (U := U) hVW)).op)
               simp only [ConcreteCategory.comp_apply] at hn
               exact hn.symm.trans (by
                 change θ.app _ (F.map (homOfLE (opensPreMono (U := U) hVW)).op (a.1 + b.1)) = 0
                 have h0 : F.map (homOfLE (opensPreMono (U := U) hVW)).op (a.1 + b.1) = 0 := hs
                 rw [h0, map_zero])
             | some p =>
               have h1 : Vfam (some p) ≤ Oa p := inf_le_left.trans inf_le_right
               have h2 : Vfam (some p) ≤ Ob p := inf_le_right
               have ha0 := (glue_ext U hG θ W.unop a).choose_spec.1.2 (Oa p)
                 (a.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose
                 (a.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose_spec
               have hb0 := (glue_ext U hG θ W.unop b).choose_spec.1.2 (Ob p)
                 (b.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose
                 (b.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose_spec
               have hEa : (homOfLE hVW).op ≫ (homOfLE (hVle (some p))).op =
                   (homOfLE (a.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose).op ≫ (homOfLE h1).op := rfl
               have hEb : (homOfLE hVW).op ≫ (homOfLE (hVle (some p))).op =
                   (homOfLE (b.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose).op ≫ (homOfLE h2).op := rfl
               have hz1 : G.map ((homOfLE hVW).op ≫ (homOfLE (hVle (some p))).op)
                   (glue_ext U hG θ W.unop a).choose = 0 := by
                 rw [hEa, Functor.map_comp_apply, ha0, map_zero]
               have hz2 : G.map ((homOfLE hVW).op ≫ (homOfLE (hVle (some p))).op)
                   (glue_ext U hG θ W.unop b).choose = 0 := by
                 rw [hEb, Functor.map_comp_apply, hb0, map_zero]
               rw [hz1, hz2, add_zero]⟩)
      naturality := fun {W₁ W₂} h => by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
        let s₂ := (extByZero U F).map h s
        refine ((glue_ext U hG θ W₂.unop s₂).unique ?_ (glue_ext U hG θ W₂.unop s₂).choose_spec.1).symm
        constructor
        · change G.map _ (G.map _ _) = _
          rw [← Functor.map_comp_apply]
          have hEq : h ≫ (homOfLE (img_pre_le U W₂.unop)).op =
              (homOfLE (img_pre_le U W₁.unop)).op ≫
              (homOfLE (opensImgMono (opensPreMono (U := U) (leOfHom h.unop)))).op := rfl
          rw [hEq, Functor.map_comp_apply]
          have h1 : G.map (homOfLE (img_pre_le U W₁.unop)).op
              (glue_ext U hG θ W₁.unop s).choose =
              θ.app (Opposite.op (opensPre U W₁.unop)) s.1 :=
            (glue_ext U hG θ W₁.unop s).choose_spec.1.1
          change G.map (homOfLE (opensImgMono (opensPreMono (U := U) (leOfHom h.unop)))).op
              (G.map (homOfLE (img_pre_le U W₁.unop)).op (glue_ext U hG θ W₁.unop s).choose) = _
          rw [h1]
          exact (congrArg (fun φ => φ s.1)
            (θ.naturality (homOfLE (opensPreMono (U := U) (leOfHom h.unop))).op)).symm
        · intro V hVW₂ hs0
          change G.map _ (G.map _ _) = 0
          rw [← Functor.map_comp_apply]
          have hEq : h ≫ (homOfLE hVW₂).op = (homOfLE (hVW₂.trans (leOfHom h.unop))).op := rfl
          rw [hEq]
          exact (glue_ext U hG θ W₁.unop s).choose_spec.1.2 V (hVW₂.trans (leOfHom h.unop)) (by
            have hc := congrArg (fun φ => φ s.1) (F.map_comp
              (homOfLE (opensPreMono (U := U) (leOfHom h.unop))).op
              (homOfLE (opensPreMono (U := U) hVW₂)).op)
            exact hc.trans hs0) }
  refine ⟨{
    toFun := toF
    invFun := fromF
    left_inv := fun η => by
      apply NatTrans.ext; funext W; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
      refine (glue_ext U hG (toF η) W.unop s).unique (glue_ext U hG (toF η) W.unop s).choose_spec.1 ?_
      constructor
      · have hn := congrArg (fun φ => φ s) (η.naturality (homOfLE (img_pre_le U W.unop)).op)
        simp only [ConcreteCategory.comp_apply] at hn
        refine hn.symm.trans ?_
        change η.app _ _ = η.app _ _
        congr 1
      · intro V hVW hs0
        have hn := congrArg (fun φ => φ s) (η.naturality (homOfLE hVW).op)
        simp only [ConcreteCategory.comp_apply] at hn
        refine hn.symm.trans ?_
        change η.app _ ((extByZero U F).map (homOfLE hVW).op s) = 0
        have h0 : (extByZero U F).map (homOfLE hVW).op s = 0 := Subtype.ext hs0
        rw [h0, map_zero]
    right_inv := fun θ => by
      apply NatTrans.ext; funext V; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
      let W := opensImg U V.unop
      let s : extByZeroSub U F W :=
        ⟨F.map (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop).symm)) x,
          fun y hy hyU => by rcases hy with ⟨z, _, rfl⟩; exact absurd z.2 hyU⟩
      have hspec := (glue_ext U hG θ W s).choose_spec.1.1
      have hWU : W ≤ U := by rintro y ⟨z, _, rfl⟩; exact z.2
      have hθ := congrArg (fun φ => φ x)
        (θ.naturality (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop).symm)))
      simp only [ConcreteCategory.comp_apply] at hθ
      have hback : G.map (homOfLE (img_pre_eq_of_le U W hWU).ge).op
          (G.map (homOfLE (img_pre_le U W)).op (glue_ext U hG θ W s).choose) =
          (glue_ext U hG θ W s).choose := by
        rw [← Functor.map_comp_apply]
        have hEq : (homOfLE (img_pre_le U W)).op ≫
            (homOfLE (img_pre_eq_of_le U W hWU).ge).op = 𝟙 (Opposite.op W) := Subsingleton.elim _ _
        rw [hEq, G.map_id]; rfl
      have hstep : G.map (homOfLE (img_pre_eq_of_le U W hWU).ge).op
          ((resU U G).map (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop).symm))
            (θ.app V x)) = θ.app V x := by
        let gv : G.obj (Opposite.op (opensImg U V.unop)) := θ.app V x
        change G.map (homOfLE (img_pre_eq_of_le U W hWU).ge).op
            (G.map (homOfLE (opensImgMono (leOfHom (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop).symm)).unop))).op gv) = gv
        rw [← Functor.map_comp_apply]
        have hEq : (homOfLE (opensImgMono (leOfHom (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop).symm)).unop))).op ≫
            (homOfLE (img_pre_eq_of_le U W hWU).ge).op = 𝟙 (Opposite.op W) := Subsingleton.elim _ _
        rw [hEq, G.map_id]; rfl
      have hθ' : (θ.app (Opposite.op (opensPre U W)) s.1 :
          G.obj (Opposite.op (opensImg U (opensPre U W)))) =
          (resU U G).map (eqToHom (congrArg Opposite.op (pre_img_eq U V.unop).symm)) (θ.app V x) := hθ
      exact hback.symm.trans ((congrArg (G.map (homOfLE (img_pre_eq_of_le U W hWU).ge).op) hspec).trans
        ((congrArg (G.map (homOfLE (img_pre_eq_of_le U W hWU).ge).op) hθ').trans hstep)) }⟩

set_option maxHeartbeats 800000 in
private lemma extByZero_resU_iso {X : Type u} [TopologicalSpace X] (U : Opens X)
    (G : AbShPre X) (hG : IsSheaf G) : Nonempty (extByZero U (resU U G) ≅ subZero U G) := by
  let θ := 𝟙 (resU U G)
  have hmem : ∀ (W : Opens X) (s : extByZeroSub U (resU U G) W),
      (glue_ext U hG θ W s).choose ∈ subZeroSub U G W := by
    intro W s x hxW hxU
    obtain ⟨O, hxO, hOW, hz⟩ := s.2 x hxW hxU
    exact ⟨O, hxO, hOW, (glue_ext U hG θ W s).choose_spec.1.2 O hOW hz⟩
  refine ⟨NatIso.ofComponents (fun W => AddEquiv.toAddCommGrpIso
    { toFun := fun s => ⟨(glue_ext U hG θ W.unop s).choose, hmem W.unop s⟩
      invFun := fun g => ⟨G.map (homOfLE (img_pre_le U W.unop)).op g.1,
        fun x hxW hxU => by
          obtain ⟨O, hxO, hOW, hz⟩ := g.2 x hxW hxU
          refine ⟨O, hxO, hOW, ?_⟩
          change G.map _ (G.map _ g.1) = 0
          rw [← Functor.map_comp_apply]
          have hEq : (homOfLE (img_pre_le U W.unop)).op ≫
              (homOfLE (opensImgMono (opensPreMono (U := U) hOW))).op =
              (homOfLE hOW).op ≫ (homOfLE (img_pre_le U O)).op := rfl
          rw [hEq, Functor.map_comp_apply, hz, map_zero]⟩
      left_inv := fun s => Subtype.ext (glue_ext U hG θ W.unop s).choose_spec.1.1
      right_inv := fun g => Subtype.ext <|
        (glue_ext U hG θ W.unop
          ⟨G.map (homOfLE (img_pre_le U W.unop)).op g.1,
            fun x hxW hxU => by
              obtain ⟨O, hxO, hOW, hz⟩ := g.2 x hxW hxU
              refine ⟨O, hxO, hOW, ?_⟩
              change G.map _ (G.map _ g.1) = 0
              rw [← Functor.map_comp_apply]
              have hEq : (homOfLE (img_pre_le U W.unop)).op ≫
                  (homOfLE (opensImgMono (opensPreMono (U := U) hOW))).op =
                  (homOfLE hOW).op ≫ (homOfLE (img_pre_le U O)).op := rfl
              rw [hEq, Functor.map_comp_apply, hz, map_zero]⟩).unique
          (glue_ext U hG θ W.unop _).choose_spec.1
          ⟨rfl, fun V hVW hs0 => by
            let s' : extByZeroSub U (resU U G) W.unop := ⟨G.map (homOfLE (img_pre_le U W.unop)).op g.1,
              fun x hxW hxU => by
                obtain ⟨O, hxO, hOW, hz⟩ := g.2 x hxW hxU
                refine ⟨O, hxO, hOW, ?_⟩
                change G.map _ (G.map _ g.1) = 0
                rw [← Functor.map_comp_apply]
                have hEq : (homOfLE (img_pre_le U W.unop)).op ≫
                    (homOfLE (opensImgMono (opensPreMono (U := U) hOW))).op =
                    (homOfLE hOW).op ≫ (homOfLE (img_pre_le U O)).op := rfl
                rw [hEq, Functor.map_comp_apply, hz, map_zero]⟩
            let idx := Option { p : X // p ∈ V ∧ p ∉ U }
            let Vfam : idx → Opens X := fun o =>
              match o with
              | none => opensImg U (opensPre U V)
              | some p => V ⊓ (g.2 p.1 (hVW p.2.1) p.2.2).choose
            have hVle : ∀ o, Vfam o ≤ V := fun o => by
              cases o with
              | none => exact img_pre_le U V
              | some _ => exact inf_le_left
            have hVcov : ∀ x ∈ V, ∃ o, x ∈ Vfam o := fun x hxV => by
              by_cases hxU : x ∈ U
              · exact ⟨none, ⟨x, hxU⟩, hxV, rfl⟩
              · exact ⟨some ⟨x, hxV, hxU⟩, hxV, (g.2 x (hVW hxV) hxU).choose_spec.1⟩
            refine sheaf_sep hG Vfam hVle hVcov ?_
            intro o; rw [map_zero, ← Functor.map_comp_apply]
            cases o with
            | none =>
              have hEq : (homOfLE hVW).op ≫ (homOfLE (hVle none)).op =
                  (homOfLE (img_pre_le U W.unop)).op ≫
                  (homOfLE (opensImgMono (opensPreMono (U := U) hVW))).op := rfl
              rw [hEq, Functor.map_comp_apply]; exact hs0
            | some p =>
              have hEq : (homOfLE hVW).op ≫ (homOfLE (hVle (some p))).op =
                  (homOfLE (g.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose).op ≫
                  (homOfLE (inf_le_right : Vfam (some p) ≤ _)).op := rfl
              rw [hEq, Functor.map_comp_apply,
                (g.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose_spec, map_zero]⟩
      map_add' := fun a b => Subtype.ext <| by
        have hsum_val : (⟨(glue_ext U hG θ W.unop a).choose, hmem W.unop a⟩ +
            ⟨(glue_ext U hG θ W.unop b).choose, hmem W.unop b⟩ : subZeroSub U G W.unop).1 =
            (glue_ext U hG θ W.unop a).choose + (glue_ext U hG θ W.unop b).choose := rfl
        refine (glue_ext U hG θ W.unop (a + b)).unique
          (glue_ext U hG θ W.unop (a + b)).choose_spec.1
          ⟨by change G.map (homOfLE (img_pre_le U W.unop)).op
                ((glue_ext U hG θ W.unop a).choose + (glue_ext U hG θ W.unop b).choose) = _
              rw [map_add, (glue_ext U hG θ W.unop a).choose_spec.1.1,
                (glue_ext U hG θ W.unop b).choose_spec.1.1]; rfl,
           fun V hVW hs => by
             let idx := Option { p : X // p ∈ V ∧ p ∉ U }
             let Oa := fun p : { p : X // p ∈ V ∧ p ∉ U } => (a.2 p.1 (hVW p.2.1) p.2.2).choose
             let Ob := fun p : { p : X // p ∈ V ∧ p ∉ U } => (b.2 p.1 (hVW p.2.1) p.2.2).choose
             let Vfam : idx → Opens X := fun o =>
               match o with
               | none => opensImg U (opensPre U V)
               | some p => V ⊓ Oa p ⊓ Ob p
             have hVle : ∀ o, Vfam o ≤ V := fun o => by
               cases o with
               | none => exact img_pre_le U V
               | some _ => exact inf_le_left.trans inf_le_left
             have hVcov : ∀ x ∈ V, ∃ o, x ∈ Vfam o := fun x hxV => by
               by_cases hxU : x ∈ U
               · exact ⟨none, ⟨x, hxU⟩, hxV, rfl⟩
               · exact ⟨some ⟨x, hxV, hxU⟩, ⟨hxV, (a.2 x (hVW hxV) hxU).choose_spec.1⟩,
                   (b.2 x (hVW hxV) hxU).choose_spec.1⟩
             refine sheaf_sep hG Vfam hVle hVcov ?_
             intro o
             change G.map (homOfLE (hVle o)).op
               (G.map (homOfLE hVW).op ((glue_ext U hG θ W.unop a).choose + (glue_ext U hG θ W.unop b).choose)) =
               G.map (homOfLE (hVle o)).op 0
             rw [map_zero, map_add, map_add, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
             cases o with
             | none =>
               have hEq : (homOfLE hVW).op ≫ (homOfLE (hVle none)).op =
                   (homOfLE (img_pre_le U W.unop)).op ≫
                   (homOfLE (opensImgMono (opensPreMono (U := U) hVW))).op := rfl
               rw [hEq, Functor.map_comp_apply, Functor.map_comp_apply,
                 (glue_ext U hG θ W.unop a).choose_spec.1.1,
                 (glue_ext U hG θ W.unop b).choose_spec.1.1]
               let ga : G.obj (Opposite.op (opensImg U (opensPre U W.unop))) := a.1
               let gb : G.obj (Opposite.op (opensImg U (opensPre U W.unop))) := b.1
               change G.map (homOfLE (opensImgMono (opensPreMono (U := U) hVW))).op ga +
                 G.map (homOfLE (opensImgMono (opensPreMono (U := U) hVW))).op gb = 0
               rw [← map_add (G.map (homOfLE (opensImgMono (opensPreMono (U := U) hVW))).op).hom ga gb]
               exact hs
             | some p =>
               have hEa : (homOfLE hVW).op ≫ (homOfLE (hVle (some p))).op =
                   (homOfLE (a.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose).op ≫
                   (homOfLE (inf_le_left.trans inf_le_right : Vfam (some p) ≤ Oa p)).op := rfl
               have hEb : (homOfLE hVW).op ≫ (homOfLE (hVle (some p))).op =
                   (homOfLE (b.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose).op ≫
                   (homOfLE (inf_le_right : Vfam (some p) ≤ Ob p)).op := rfl
               have ha0 : G.map (homOfLE (hVle (some p))).op
                   (G.map (homOfLE hVW).op (glue_ext U hG θ W.unop a).choose) = 0 := by
                 rw [← Functor.map_comp_apply, hEa, Functor.map_comp_apply,
                   (glue_ext U hG θ W.unop a).choose_spec.1.2 _ _
                     (a.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose_spec, map_zero]
               have hb0 : G.map (homOfLE (hVle (some p))).op
                   (G.map (homOfLE hVW).op (glue_ext U hG θ W.unop b).choose) = 0 := by
                 rw [← Functor.map_comp_apply, hEb, Functor.map_comp_apply,
                   (glue_ext U hG θ W.unop b).choose_spec.1.2 _ _
                     (b.2 p.1 (hVW p.2.1) p.2.2).choose_spec.2.choose_spec, map_zero]
               rw [Functor.map_comp_apply, Functor.map_comp_apply, ha0, hb0, add_zero]⟩ }) ?_⟩
  intro W₁ W₂ h
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
  let s₂ := (extByZero U (resU U G)).map h s
  refine ((glue_ext U hG θ W₂.unop s₂).unique ?_ (glue_ext U hG θ W₂.unop s₂).choose_spec.1).symm
  constructor
  · let s₁ := (glue_ext U hG θ W₁.unop s).choose
    change G.map (homOfLE (img_pre_le U W₂.unop)).op (G.map (homOfLE (leOfHom h.unop)).op s₁) = _
    rw [← Functor.map_comp_apply,
      show (homOfLE (leOfHom h.unop)).op ≫ (homOfLE (img_pre_le U W₂.unop)).op =
        (homOfLE (img_pre_le U W₁.unop)).op ≫
        (homOfLE (opensImgMono (opensPreMono (U := U) (leOfHom h.unop)))).op from Subsingleton.elim _ _,
      Functor.map_comp_apply, (glue_ext U hG θ W₁.unop s).choose_spec.1.1]; rfl
  · intro V hVW₂ hs0
    change G.map _ (G.map _ _) = 0
    rw [← Functor.map_comp_apply]
    rw [show (homOfLE (leOfHom h.unop)).op ≫ (homOfLE hVW₂).op =
      (homOfLE (hVW₂.trans (leOfHom h.unop))).op from Subsingleton.elim _ _]
    exact (glue_ext U hG θ W₁.unop s).choose_spec.1.2 V (hVW₂.trans (leOfHom h.unop)) (by
      have hc := congrArg (fun φ => φ s.1) ((resU U G).map_comp
        (homOfLE (opensPreMono (U := U) (leOfHom h.unop))).op
        (homOfLE (opensPreMono (U := U) hVW₂)).op)
      exact hc.trans hs0)

end OMA.P_mo_259840

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_259840.main := by
  intro X _ U
  refine ⟨OMA.P_mo_259840.extByZero_isSheaf U,
    OMA.P_mo_259840.extByZero_adj U,
    OMA.P_mo_259840.resU_extByZero_iso U,
    OMA.P_mo_259840.extByZero_resU_iso U,
    ?_, ?_⟩
  · intro F₁ F₂ F₃ α β hF₁ hF₂ hα hβex hβα hβsurj
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro W s hs
      exact Subtype.ext (hα _ s.1 (congrArg Subtype.val hs))
    · intro W t
      exact Subtype.ext (hβα _ t.1)
    · intro W s hs
      have hs0 : β.app (Opposite.op (OMA.S_mo_259840.opensPre U W.unop)) s.1 = 0 :=
        congrArg Subtype.val hs
      let idx := { y : U // y ∈ OMA.S_mo_259840.opensPre U W.unop }
      let O : idx → TopologicalSpace.Opens U := fun y => (hβex _ s.1 hs0 y.1 y.2).choose
      have hOmem : ∀ y, y.1 ∈ O y := fun y => (hβex _ s.1 hs0 y.1 y.2).choose_spec.1
      have hOle : ∀ y, O y ≤ OMA.S_mo_259840.opensPre U W.unop :=
        fun y => (hβex _ s.1 hs0 y.1 y.2).choose_spec.2.choose
      let tfam : ∀ y, F₁.obj (Opposite.op (O y)) :=
        fun y => (hβex _ s.1 hs0 y.1 y.2).choose_spec.2.choose_spec.choose
      have hαt : ∀ y, α.app (Opposite.op (O y)) (tfam y) = F₂.map (homOfLE (hOle y)).op s.1 :=
        fun y => (hβex _ s.1 hs0 y.1 y.2).choose_spec.2.choose_spec.choose_spec
      have hcomp : ∀ y z,
          F₁.map (homOfLE (inf_le_left : O y ⊓ O z ≤ O y)).op (tfam y) =
          F₁.map (homOfLE (inf_le_right : O y ⊓ O z ≤ O z)).op (tfam z) := by
        intro y z
        refine sub_eq_zero.mp (hα _ _ ?_)
        rw [map_sub, sub_eq_zero]
        have ny := congrArg (fun φ => φ (tfam y)) (α.naturality (homOfLE (inf_le_left : O y ⊓ O z ≤ O y)).op)
        have nz := congrArg (fun φ => φ (tfam z)) (α.naturality (homOfLE (inf_le_right : O y ⊓ O z ≤ O z)).op)
        simp only [ConcreteCategory.comp_apply] at ny nz
        rw [ny, nz, hαt y, hαt z, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
        congr 1
      obtain ⟨t, ht, _⟩ := hF₁ (OMA.S_mo_259840.opensPre U W.unop) idx O hOle
        (fun y hy => ⟨⟨y, hy⟩, hOmem ⟨y, hy⟩⟩) tfam hcomp
      have hαeq : α.app (Opposite.op (OMA.S_mo_259840.opensPre U W.unop)) t = s.1 := by
        refine OMA.P_mo_259840.sheaf_sep hF₂ O hOle
          (fun y hy => ⟨⟨y, hy⟩, hOmem ⟨y, hy⟩⟩) ?_
        intro y
        have ny := congrArg (fun φ => φ t) (α.naturality (homOfLE (hOle y)).op)
        simp only [ConcreteCategory.comp_apply] at ny
        rw [← ny, ht y, hαt y]
      have hvan : t ∈ OMA.S_mo_259840.extByZeroSub U F₁ W.unop := by
        intro x hxW hxU
        obtain ⟨V, hxV, hVW, h0⟩ := s.2 x hxW hxU
        refine ⟨V, hxV, hVW, hα _ _ ?_⟩
        have hn := congrArg (fun φ => φ t)
          (α.naturality (homOfLE (OMA.S_mo_259840.opensPreMono (U := U) hVW)).op)
        simp only [ConcreteCategory.comp_apply] at hn
        exact hn.trans (by rw [hαeq, h0])
      exact ⟨⟨t, hvan⟩, Subtype.ext hαeq⟩
    · intro W s x hxW
      by_cases hxU : x ∈ U
      · obtain ⟨V, hxV, hVle, t₀, ht₀⟩ := hβsurj (OMA.S_mo_259840.opensPre U W) s.1 ⟨x, hxU⟩ hxW
        let O := OMA.S_mo_259840.opensImg U V
        have hOW : O ≤ W := by rintro y ⟨z, hzV, rfl⟩; exact hVle hzV
        let t : OMA.S_mo_259840.extByZeroSub U F₂ O :=
          ⟨F₂.map (eqToHom (congrArg Opposite.op (OMA.P_mo_259840.pre_img_eq U V).symm)) t₀,
            fun y hy hyU => by rcases hy with ⟨z, _, rfl⟩; exact absurd z.2 hyU⟩
        refine ⟨O, ⟨⟨x, hxU⟩, hxV, rfl⟩, hOW, t, Subtype.ext ?_⟩
        have hn := congrArg (fun φ => φ t₀)
          (β.naturality (eqToHom (congrArg Opposite.op (OMA.P_mo_259840.pre_img_eq U V).symm)))
        simp only [ConcreteCategory.comp_apply] at hn
        change β.app _ (F₂.map _ t₀) = F₃.map _ s.1
        rw [hn, ht₀, ← Functor.map_comp_apply]
        congr 1
      · obtain ⟨O, hxO, hOW, h0⟩ := s.2 x hxW hxU
        exact ⟨O, hxO, hOW, 0, Subtype.ext (by
          change β.app (Opposite.op (OMA.S_mo_259840.opensPre U O)) 0 =
            F₃.map (homOfLE (OMA.S_mo_259840.opensPreMono (U := U) hOW)).op s.1
          rw [map_zero, h0])⟩
  · intro DU DM hDMsh hcomm F hF
    have hG : OMA.S_mo_259840.IsSheaf (OMA.S_mo_259840.extByZero U F) :=
      OMA.P_mo_259840.extByZero_isSheaf U F hF
    obtain ⟨e1⟩ := OMA.P_mo_259840.resU_extByZero_iso U F
    obtain ⟨e3⟩ := hcomm (OMA.S_mo_259840.extByZero U F) hG
    obtain ⟨e5⟩ := OMA.P_mo_259840.extByZero_resU_iso U (DM.obj (OMA.S_mo_259840.extByZero U F))
      (hDMsh _ hG)
    let e : OMA.S_mo_259840.extByZero U (DU.obj F) ≅
        OMA.S_mo_259840.subZero U (DM.obj (OMA.S_mo_259840.extByZero U F)) :=
      OMA.P_mo_259840.extByZero_congr_iso U (DU.mapIso e1.symm ≪≫ e3) ≪≫ e5
    exact ⟨⟨e⟩, fun P hPiso hPDM hPsub hPF => hPiso _ _ ⟨e.symm⟩ (hPsub _ (hPDM _ hPF))⟩
