import OMAStatements.S_mo_280893
import Mathlib

open CategoryTheory OMA.S_mo_280893
open scoped commutatorElement

private lemma cosliceHom_ext {C : Type u} [Category.{v} C] {G : C} {X Y : CosliceObj G}
    {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := by
  exact match f, g, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

private lemma coslice_model_part :
    ∀ {C : Type u} [Category.{v} C] (G T : C) (toT : ∀ X : C, X ⟶ T)
      (uniqT : ∀ {X : C} (a b : X ⟶ T), a = b)
      (W Cof Fib : ∀ {X Y : C}, (X ⟶ Y) → Prop),
      IsModelStructure W Cof Fib →
      IsModelStructure (createdClass (G := G) W) (createdClass (G := G) Cof)
        (createdClass (G := G) Fib) ∧
      (∀ X : CosliceObj G, createdClass Cof (cosliceFromInit X) ↔ Cof X.hom) ∧
      (∀ X : CosliceObj G, createdClass Fib (cosliceToTerm toT uniqT X) ↔ Fib (toT X.obj)) ∧
      (∀ X : CosliceObj G, (∃! f : cosliceInit G ⟶ X, f = f) ∧
        (∃! f : X ⟶ cosliceTerm G T toT, f = f)) := by
  intro C _ G T toT uniqT W Cof Fib hM
  have lift_lift : ∀ {A B X Y : CosliceObj G} (l : A ⟶ B) (r : X ⟶ Y),
      LLP l.hom r.hom → LLP l r := by
    intro A B X Y l r hl u v huv
    have huv' : u.hom ≫ r.hom = l.hom ≫ v.hom := congrArg CosliceHom.hom huv
    rcases hl u.hom v.hom huv' with ⟨h, hlh, hhr⟩
    have hw : B.hom ≫ h = X.hom := by
      calc B.hom ≫ h = (A.hom ≫ l.hom) ≫ h := by rw [l.w]
        _ = A.hom ≫ (l.hom ≫ h) := Category.assoc _ _ _
        _ = A.hom ≫ u.hom := by rw [hlh]
        _ = X.hom := u.w
    refine ⟨⟨h, hw⟩, ?_, ?_⟩
    · exact cosliceHom_ext hlh
    · exact cosliceHom_ext hhr
  have ret_lift : ∀ {A B A' B' : CosliceObj G} {f : A ⟶ B} {g : A' ⟶ B'},
      IsRetract f g → IsRetract f.hom g.hom := by
    rintro A B A' B' f g ⟨iA, rA, iB, rB, h1, h2, h3, h4⟩
    exact ⟨iA.hom, rA.hom, iB.hom, rB.hom,
      congrArg CosliceHom.hom h1, congrArg CosliceHom.hom h2,
      congrArg CosliceHom.hom h3, congrArg CosliceHom.hom h4⟩
  refine ⟨?_, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_⟩
  · refine
      { two_of_three_comp := fun f g hf hg => hM.two_of_three_comp f.hom g.hom hf hg
        two_of_three_left := fun f g hf hfg => hM.two_of_three_left f.hom g.hom hf hfg
        two_of_three_right := fun f g hg hfg => hM.two_of_three_right f.hom g.hom hg hfg
        retract_W := fun hr hg => hM.retract_W (ret_lift hr) hg
        retract_Cof := fun hr hg => hM.retract_Cof (ret_lift hr) hg
        retract_Fib := fun hr hg => hM.retract_Fib (ret_lift hr) hg
        lift_cof_acfib := fun l r hl hr1 hr2 =>
          lift_lift l r (hM.lift_cof_acfib l.hom r.hom hl hr1 hr2)
        lift_accof_fib := fun l r hl1 hl2 hr =>
          lift_lift l r (hM.lift_accof_fib l.hom r.hom hl1 hl2 hr)
        factor_cof_acfib := fun {X Y} f => by
          rcases hM.factor_cof_acfib f.hom with ⟨Z, i, p, hip, hi, hp1, hp2⟩
          let Zc : CosliceObj G := ⟨Z, X.hom ≫ i⟩
          refine ⟨Zc, ⟨i, rfl⟩, ⟨p, ?_⟩, ?_, hi, hp1, hp2⟩
          · rw [Category.assoc, hip, f.w]
          · exact cosliceHom_ext hip
        factor_accof_fib := fun {X Y} f => by
          rcases hM.factor_accof_fib f.hom with ⟨Z, i, p, hip, hi1, hi2, hp⟩
          let Zc : CosliceObj G := ⟨Z, X.hom ≫ i⟩
          refine ⟨Zc, ⟨i, rfl⟩, ⟨p, ?_⟩, ?_, hi1, hi2, hp⟩
          · rw [Category.assoc, hip, f.w]
          · exact cosliceHom_ext hip }
  · intro X
    refine ⟨⟨cosliceFromInit X, rfl, fun f _ => ?_⟩,
      ⟨cosliceToTerm toT uniqT X, rfl, fun f _ => ?_⟩⟩
    · have hw := f.w
      dsimp only [cosliceFromInit, cosliceInit] at hw ⊢
      rw [Category.id_comp] at hw
      exact cosliceHom_ext hw
    · exact cosliceHom_ext (uniqT f.hom (toT X.obj))

private lemma ab_univ {G A : Type u} [Group G] [CommGroup A] (g : G →* A) :
    ∃! h : AbGrp G →* A, h.comp (QuotientGroup.mk' (commutator G)) = g := by
  have hker : commutator G ≤ g.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    change g ⁅a, b⁆ = 1
    rw [map_commutatorElement]
    simp [commutatorElement_def]
  refine ⟨QuotientGroup.lift (commutator G) g hker, ?_, ?_⟩
  · ext x; rfl
  · intro h hh
    apply MonoidHom.ext
    intro z
    induction z using QuotientGroup.induction_on with | H x =>
    exact congrArg (fun k : G →* A => k x) hh

private lemma ab_cofiber_part :
    ∀ {G H : Type u} [Group G] [Group H] (f : G →* H),
      (∀ {A : Type u} [CommGroup A] (g : G →* A),
        ∃! h : AbGrp G →* A, h.comp (QuotientGroup.mk' (commutator G)) = g) ∧
      Nonempty (AbGrp (H ⧸ Subgroup.normalClosure (Set.range f)) ≃*
        (AbGrp H ⧸ (abMap f).range)) := by
  intro G H _ _ f
  refine ⟨fun g => ab_univ g, ?_⟩
  let K : Subgroup H := Subgroup.normalClosure (Set.range f)
  let qK : H →* H ⧸ K := QuotientGroup.mk' K
  let qAbH : H →* AbGrp H := QuotientGroup.mk' (commutator H)
  let qCok : AbGrp H →* AbGrp H ⧸ (abMap f).range := QuotientGroup.mk' (abMap f).range
  -- Forward map: AbGrp (H ⧸ K) →* AbGrp H ⧸ range(abMap f)
  have hK_le : K ≤ (qCok.comp qAbH).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g, rfl⟩
    change qCok (qAbH (f g)) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨QuotientGroup.mk' (commutator G) g, rfl⟩
  let fwd0 : H ⧸ K →* AbGrp H ⧸ (abMap f).range := QuotientGroup.lift K (qCok.comp qAbH) hK_le
  rcases ab_univ fwd0 with ⟨fwd, hfwd, _⟩
  -- Inverse map: AbGrp H ⧸ range(abMap f) →* AbGrp (H ⧸ K)
  let qAbHK : H ⧸ K →* AbGrp (H ⧸ K) := QuotientGroup.mk' (commutator (H ⧸ K))
  rcases ab_univ (qAbHK.comp qK) with ⟨inv0, hinv0, _⟩
  have hR_le : (abMap f).range ≤ inv0.ker := by
    rintro _ ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with
    | H g =>
      change inv0 (abMap f (QuotientGroup.mk' (commutator G) g)) = 1
      have h1 : abMap f (QuotientGroup.mk' (commutator G) g) = qAbH (f g) := rfl
      rw [h1]
      have h2 := congrArg (fun k : H →* AbGrp (H ⧸ K) => k (f g)) hinv0
      change inv0 (qAbH (f g)) = qAbHK (qK (f g)) at h2
      rw [h2]
      have hmem : f g ∈ K := Subgroup.subset_normalClosure ⟨g, rfl⟩
      have hq1 : qK (f g) = 1 := (QuotientGroup.eq_one_iff (f g)).mpr hmem
      rw [hq1, map_one]
  let inv : AbGrp H ⧸ (abMap f).range →* AbGrp (H ⧸ K) :=
    QuotientGroup.lift (abMap f).range inv0 hR_le
  have hleft : ∀ x : AbGrp (H ⧸ K), inv (fwd x) = x := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H y =>
      induction y using QuotientGroup.induction_on with
      | H h =>
        have h1 : fwd (qAbHK (qK h)) = fwd0 (qK h) :=
          congrArg (fun k : H ⧸ K →* _ => k (qK h)) hfwd
        have h2 : fwd0 (qK h) = qCok (qAbH h) := rfl
        have h3 : inv (qCok (qAbH h)) = inv0 (qAbH h) := rfl
        have h4 : inv0 (qAbH h) = qAbHK (qK h) :=
          congrArg (fun k : H →* _ => k h) hinv0
        exact (congrArg inv (h1.trans h2)).trans (h3.trans h4)
  have hright : ∀ z : AbGrp H ⧸ (abMap f).range, fwd (inv z) = z := by
    intro z
    induction z using QuotientGroup.induction_on with
    | H y =>
      induction y using QuotientGroup.induction_on with
      | H h =>
        have h1 : inv (qCok (qAbH h)) = inv0 (qAbH h) := rfl
        have h2 : inv0 (qAbH h) = qAbHK (qK h) :=
          congrArg (fun k : H →* _ => k h) hinv0
        have h3 : fwd (qAbHK (qK h)) = fwd0 (qK h) :=
          congrArg (fun k : H ⧸ K →* _ => k (qK h)) hfwd
        have h4 : fwd0 (qK h) = qCok (qAbH h) := rfl
        exact (congrArg fwd (h1.trans h2)).trans (h3.trans h4)
  exact ⟨{ toFun := fwd, invFun := inv, left_inv := hleft, right_inv := hright, map_mul' := fwd.map_mul }⟩

private lemma mapping_cone_part :
    ∀ (A B : ChainCx.{u}) (φ : ChainMap A B) (n : ℕ),
      (∀ b, coneIncl φ n b = 0 → b = 0) ∧
      (∀ a, ∃ p, coneProj φ n p = a) ∧
      (∀ p, coneProj φ n p = 0 ↔ ∃ b, coneIncl φ n b = p) ∧
      (coneInclHomol φ n).ker = (homolMap φ (n + 1)).range ∧
      (coneDelta φ n).ker = (coneInclHomol φ n).range ∧
      (homolMap φ n).ker = (coneDelta φ n).range := by
  intro A B φ n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb; exact congrArg Prod.snd hb
  · intro a; exact ⟨(a, 0), rfl⟩
  · rintro ⟨a, b⟩
    constructor
    · intro ha; exact ⟨b, Prod.ext ha.symm rfl⟩
    · rintro ⟨b', hb'⟩; exact (congrArg Prod.fst hb').symm
  · -- ker(i_*) = range(φ_*) at H_{n+2}(B)
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H bz =>
      rcases bz with ⟨b, hb⟩
      constructor
      · intro hx
        change QuotientAddGroup.mk (⟨(0, b), _⟩ : ((mappingCone φ).d n).ker) = 0 at hx
        rw [QuotientAddGroup.eq_zero_iff] at hx
        rcases hx with ⟨⟨a', b'⟩, hab'⟩
        have ha1 : -A.d (n + 1) a' = 0 := congrArg Prod.fst hab'
        have hb1 : φ.f (n + 2) a' + B.d (n + 2) b' = b := congrArg Prod.snd hab'
        have ha_ker : A.d (n + 1) a' = 0 := neg_eq_zero.mp ha1
        refine ⟨QuotientAddGroup.mk ⟨a', ha_ker⟩, ?_⟩
        change QuotientAddGroup.mk (⟨φ.f (n + 2) a', _⟩ : (B.d (n + 1)).ker) =
          QuotientAddGroup.mk ⟨b, hb⟩
        rw [QuotientAddGroup.eq]
        refine ⟨b', ?_⟩
        change B.d (n + 2) b' = -(φ.f (n + 2) a') + b
        rw [← hb1]; abel
      · rintro ⟨y, hy⟩
        induction y using QuotientAddGroup.induction_on with
        | H az =>
          rcases az with ⟨a, ha⟩
          change coneInclHomol φ n (QuotientAddGroup.mk ⟨b, hb⟩) = 0
          rw [← hy]
          change QuotientAddGroup.mk (⟨(0, φ.f (n + 2) a), _⟩ : ((mappingCone φ).d n).ker) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          refine ⟨(a, 0), ?_⟩
          apply Prod.ext
          · change -A.d (n + 1) a = 0; rw [show A.d (n + 1) a = 0 from ha, neg_zero]
          · change φ.f (n + 2) a + B.d (n + 2) 0 = φ.f (n + 2) a; simp
  · -- ker(δ) = range(i_*) at H_{n+1}(Cone(φ))
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H pz =>
      rcases pz with ⟨⟨a, b⟩, hab⟩
      have hb_eq : φ.f (n + 1) a + B.d (n + 1) b = 0 := congrArg Prod.snd hab
      constructor
      · intro hx
        change QuotientAddGroup.mk (⟨a, _⟩ : (A.d n).ker) = 0 at hx
        rw [QuotientAddGroup.eq_zero_iff] at hx
        rcases hx with ⟨a', ha'⟩
        let b' : B.X (n + 2) := b + φ.f (n + 2) a'
        have hb'_ker : B.d (n + 1) b' = 0 := by
          calc B.d (n + 1) (b + φ.f (n + 2) a')
              = B.d (n + 1) b + φ.f (n + 1) (A.d (n + 1) a') := by rw [map_add, φ.comm]
            _ = φ.f (n + 1) a + B.d (n + 1) b := by
                rw [show A.d (n + 1) a' = a from ha']
                exact add_comm _ _
            _ = 0 := hb_eq
        refine ⟨QuotientAddGroup.mk ⟨b', hb'_ker⟩, ?_⟩
        change QuotientAddGroup.mk (⟨(0, b'), _⟩ : ((mappingCone φ).d n).ker) =
          QuotientAddGroup.mk ⟨(a, b), hab⟩
        rw [QuotientAddGroup.eq]
        refine ⟨(-a', 0), ?_⟩
        apply Prod.ext
        · change -A.d (n + 1) (-a') = -(0 : A.X (n + 1)) + a
          rw [map_neg, neg_neg, neg_zero, zero_add]; exact ha'
        · change φ.f (n + 2) (-a') + B.d (n + 2) 0 = -b' + b
          rw [map_neg, map_zero, add_zero]; dsimp only [b']; abel
      · rintro ⟨y, hy⟩
        induction y using QuotientAddGroup.induction_on with
        | H bz =>
          rcases bz with ⟨b', hb'⟩
          change coneDelta φ n (QuotientAddGroup.mk ⟨(a, b), hab⟩) = 0
          rw [← hy]; rfl
  · -- ker(φ_*) = range(δ) at H_{n+1}(A)
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H az =>
      rcases az with ⟨a, ha⟩
      constructor
      · intro hx
        change QuotientAddGroup.mk (⟨φ.f (n + 1) a, _⟩ : (B.d n).ker) = 0 at hx
        rw [QuotientAddGroup.eq_zero_iff] at hx
        rcases hx with ⟨c, hc⟩
        have hcyc : (mappingCone φ).d n (a, -c) = 0 := by
          apply Prod.ext
          · change -A.d n a = 0; rw [show A.d n a = 0 from ha, neg_zero]
          · change φ.f (n + 1) a + B.d (n + 1) (-c) = 0
            rw [map_neg, show B.d (n + 1) c = φ.f (n + 1) a from hc, add_neg_cancel]
        exact ⟨QuotientAddGroup.mk ⟨(a, -c), hcyc⟩, rfl⟩
      · rintro ⟨y, hy⟩
        induction y using QuotientAddGroup.induction_on with
        | H pz =>
          rcases pz with ⟨⟨a', b'⟩, hab'⟩
          have hb'_eq : φ.f (n + 1) a' + B.d (n + 1) b' = 0 := congrArg Prod.snd hab'
          change homolMap φ n (QuotientAddGroup.mk ⟨a, ha⟩) = 0
          rw [← hy]
          change QuotientAddGroup.mk (⟨φ.f (n + 1) a', _⟩ : (B.d n).ker) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          exact ⟨-b', by change B.d (n + 1) (-b') = φ.f (n + 1) a'; rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hb'_eq).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_280893.main :=
  ⟨coslice_model_part, ab_cofiber_part, mapping_cone_part⟩
