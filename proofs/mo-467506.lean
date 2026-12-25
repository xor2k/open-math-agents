import OMAStatements.S_mo_467506
import Mathlib

namespace OMA467506

lemma fg_iff_finset (A : Type u) [AddCommGroup A] :
    AddGroup.FG A ↔ ∃ S : Finset A, AddSubgroup.closure (S : Set A) = ⊤ := by
  rw [AddGroup.fg_iff]
  constructor
  · rintro ⟨S, hS, hfin⟩
    exact ⟨hfin.toFinset, by simpa using hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨(S : Set A), hS, S.finite_toSet⟩

lemma fg_iff_finite_z (A : Type u) [AddCommGroup A] : AddGroup.FG A ↔ Module.Finite ℤ A := by
  rw [fg_iff_finset, Module.finite_def]
  change (∃ S : Finset A, AddSubgroup.closure (S : Set A) = ⊤) ↔
    ∃ S : Finset A, Submodule.span ℤ (S : Set A) = ⊤
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, eq_top_iff.mpr fun x _ => ?_⟩
    have hx : x ∈ AddSubgroup.closure (S : Set A) := by rw [hS]; trivial
    exact AddSubgroup.closure_induction
      (p := fun y _ => y ∈ Submodule.span ℤ (S : Set A))
      (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _)
      (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun a _ ha => Submodule.neg_mem _ ha)
      hx
  · rintro ⟨S, hS⟩
    refine ⟨S, eq_top_iff.mpr fun x _ => ?_⟩
    have hx : x ∈ Submodule.span ℤ (S : Set A) := by rw [hS]; trivial
    exact Submodule.span_induction
      (p := fun y _ => y ∈ AddSubgroup.closure (S : Set A))
      (fun y hy => AddSubgroup.subset_closure hy)
      (AddSubgroup.zero_mem _)
      (fun a b _ _ ha hb => AddSubgroup.add_mem _ ha hb)
      (fun n a _ ha => AddSubgroup.zsmul_mem _ ha n)
      hx

lemma fg_of_sub_z {B : Type u} [AddCommGroup B] (hB : AddGroup.FG B) (H : AddSubgroup B) :
    AddGroup.FG H := by
  haveI : Module.Finite ℤ B := (fg_iff_finite_z B).mp hB
  haveI : IsNoetherian ℤ B := inferInstance
  let M : Submodule ℤ B := H.toIntSubmodule
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian M
  classical
  let T : Finset H := S.attach.image fun x => ⟨x.1, by
    have : x.1 ∈ M := hS ▸ Submodule.subset_span x.2
    exact this⟩
  refine (fg_iff_finset H).mpr ⟨T, eq_top_iff.mpr fun ⟨b, hb⟩ _ => ?_⟩
  have hbM : b ∈ Submodule.span ℤ (S : Set B) := by rw [hS]; exact hb
  have hmem : ∀ y, y ∈ Submodule.span ℤ (S : Set B) →
      ∀ hy : y ∈ H, (⟨y, hy⟩ : H) ∈ AddSubgroup.closure (T : Set H) := by
    intro y hySpan
    refine Submodule.span_induction
      (p := fun y _ => ∀ hy : y ∈ H, (⟨y, hy⟩ : H) ∈ AddSubgroup.closure (T : Set H))
      (fun y hyS hyH => AddSubgroup.subset_closure (by
        simp only [T, Finset.coe_image, Finset.coe_attach, Set.image_univ, Set.mem_range]
        exact ⟨⟨y, hyS⟩, rfl⟩))
      (fun _ => AddSubgroup.zero_mem _)
      (fun a b haS hbS iha ihb _ => by
        have haH : a ∈ H := by change a ∈ M; rw [← hS]; exact haS
        have hbH : b ∈ H := by change b ∈ M; rw [← hS]; exact hbS
        exact AddSubgroup.add_mem _ (iha haH) (ihb hbH))
      (fun n a haS iha _ => by
        have haH : a ∈ H := by change a ∈ M; rw [← hS]; exact haS
        exact AddSubgroup.zsmul_mem _ (iha haH) n)
      hySpan
  exact hmem b hbM hb

lemma fg_of_surj {B C : Type u} [AddCommGroup B] [AddCommGroup C]
    (g : B →+ C) (hB : AddGroup.FG B) (hg : Function.Surjective g) : AddGroup.FG C := by
  obtain ⟨S, hS⟩ := (fg_iff_finset B).mp hB
  classical
  refine (fg_iff_finset C).mpr ⟨S.image g, eq_top_iff.mpr fun c _ => ?_⟩
  obtain ⟨b, rfl⟩ := hg c
  have hb : b ∈ AddSubgroup.closure (S : Set B) := by rw [hS]; trivial
  exact AddSubgroup.closure_induction
    (p := fun x _ => g x ∈ AddSubgroup.closure ((S.image g : Finset C) : Set C))
    (fun x hx => AddSubgroup.subset_closure (by simp only [Finset.coe_image, Set.mem_image]; exact ⟨x, hx, rfl⟩))
    (by simp)
    (fun x y _ _ hx hy => by rw [map_add]; exact AddSubgroup.add_mem _ hx hy)
    (fun x _ hx => by rw [map_neg]; exact AddSubgroup.neg_mem _ hx)
    hb

lemma fg_of_inj {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hB : AddGroup.FG B) (hf : Function.Injective f) : AddGroup.FG A := by
  have hrfg : AddGroup.FG f.range := fg_of_sub_z hB f.range
  let e : A ≃+ f.range := AddEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  exact fg_of_surj e.symm.toAddMonoidHom hrfg e.symm.surjective

lemma part1 (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hex : g.ker = f.range) :
    (AddGroup.FG A → AddGroup.FG C → AddGroup.FG B) ∧
    (AddGroup.FG B → Function.Surjective g → AddGroup.FG C) ∧
    (AddGroup.FG B → Function.Injective f → AddGroup.FG A) := by
  have hext : AddGroup.FG A → AddGroup.FG C → AddGroup.FG B := by
    intro hA hC
    obtain ⟨SA, hSA⟩ := (fg_iff_finset A).mp hA
    have hRfg : AddGroup.FG g.range := fg_of_sub_z hC g.range
    obtain ⟨SR, hSR⟩ := (fg_iff_finset g.range).mp hRfg
    classical
    let liftR : g.range → B := fun r => r.2.choose
    let T : Finset B := SA.image f ∪ SR.image liftR
    have hf_mem : ∀ a : A, f a ∈ AddSubgroup.closure (T : Set B) := by
      intro a
      have ha : a ∈ AddSubgroup.closure (SA : Set A) := by rw [hSA]; trivial
      exact AddSubgroup.closure_induction
        (p := fun x _ => f x ∈ AddSubgroup.closure (T : Set B))
        (fun x hx => AddSubgroup.subset_closure (by
          simp only [T, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
          exact Or.inl ⟨x, hx, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by rw [map_add]; exact AddSubgroup.add_mem _ hx hy)
        (fun x _ hx => by rw [map_neg]; exact AddSubgroup.neg_mem _ hx)
        ha
    have hgr_mem : ∀ r : g.range, ∃ t ∈ AddSubgroup.closure (T : Set B), g t = r.1 := by
      intro r
      have hr : r ∈ AddSubgroup.closure (SR : Set g.range) := by rw [hSR]; trivial
      exact AddSubgroup.closure_induction
        (p := fun q _ => ∃ t ∈ AddSubgroup.closure (T : Set B), g t = q.1)
        (fun q hq => ⟨liftR q, AddSubgroup.subset_closure (by
          simp only [T, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
          exact Or.inr ⟨q, hq, rfl⟩), q.2.choose_spec⟩)
        ⟨0, AddSubgroup.zero_mem _, map_zero g⟩
        (fun q₁ q₂ _ _ ⟨t₁, ht₁, hg₁⟩ ⟨t₂, ht₂, hg₂⟩ =>
          ⟨t₁ + t₂, AddSubgroup.add_mem _ ht₁ ht₂, by rw [map_add, hg₁, hg₂]; rfl⟩)
        (fun q _ ⟨t, ht, hgt⟩ =>
          ⟨-t, AddSubgroup.neg_mem _ ht, by rw [map_neg, hgt]; rfl⟩)
        hr
    refine (fg_iff_finset B).mpr ⟨T, eq_top_iff.mpr fun b _ => ?_⟩
    obtain ⟨t, ht, hgt⟩ := hgr_mem ⟨g b, ⟨b, rfl⟩⟩
    have hker : b - t ∈ g.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hgt, sub_self]
    rw [hex] at hker
    obtain ⟨a, ha⟩ := hker
    have hbeq : b = f a + t := by rw [ha, sub_add_cancel]
    rw [hbeq]
    exact AddSubgroup.add_mem _ (hf_mem a) ht
  exact ⟨hext, fun hB hg => fg_of_surj g hB hg, fun hB hf => fg_of_inj f hB hf⟩

lemma part2 (A B : Type u) [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (d : ℕ) (hgf : ∀ x : A, g (f x) = d • x) :
    (AddGroup.FG B →
      (∃ S : Finset A, ∀ x : A, d • x = 0 ↔ x ∈ AddSubgroup.closure (S : Set A)) →
      AddGroup.FG A) ∧
    (AddGroup.FG B → (∀ x : A, d • x = 0 → x = 0) → Function.Injective f ∧ AddGroup.FG A) := by
  have hrange : AddGroup.FG B → AddGroup.FG f.range := fun hB => fg_of_sub_z hB f.range
  refine ⟨fun hB ⟨S, hS⟩ => ?_, fun hB htf => ?_⟩
  · let tors : AddSubgroup A :=
      { carrier := { x : A | d • x = 0 }
        zero_mem' := smul_zero d
        add_mem' := fun ha hb => by change d • (_ + _) = 0; rw [nsmul_add, ha, hb, add_zero]
        neg_mem' := fun {a} ha => by
          change d • (-a) = 0
          have h : d • (-a) = -(d • a) := by
            rw [← natCast_zsmul, ← natCast_zsmul, zsmul_neg]
          rw [h, ha, neg_zero] }
    have hker_sub : f.ker ≤ tors := fun x hx => by
      change d • x = 0; rw [← hgf x, AddMonoidHom.mem_ker.mp hx, map_zero]
    have hSub : ∀ s ∈ S, s ∈ tors := fun s hs =>
      (hS s).mpr (AddSubgroup.subset_closure hs)
    classical
    let T : Finset tors := S.attach.image fun x => ⟨x.1, hSub x.1 x.2⟩
    have hDfg : AddGroup.FG tors := by
      refine (fg_iff_finset tors).mpr ⟨T, eq_top_iff.mpr fun ⟨x, hx⟩ _ => ?_⟩
      have hx' : x ∈ AddSubgroup.closure (S : Set A) := (hS x).mp hx
      have hmem : ∀ y, (hy : y ∈ AddSubgroup.closure (S : Set A)) →
          (⟨y, (hS y).mpr hy⟩ : tors) ∈ AddSubgroup.closure (T : Set tors) := by
        intro y hy
        exact AddSubgroup.closure_induction
          (p := fun z hz => (⟨z, (hS z).mpr hz⟩ : tors) ∈ AddSubgroup.closure (T : Set tors))
          (fun z hz => AddSubgroup.subset_closure (by
            simp only [T, Finset.coe_image, Finset.coe_attach, Set.image_univ, Set.mem_range]
            exact ⟨⟨z, hz⟩, rfl⟩))
          (AddSubgroup.zero_mem _)
          (fun a b _ _ ha hb => AddSubgroup.add_mem _ ha hb)
          (fun a _ ha => AddSubgroup.neg_mem _ ha)
          hy
      exact hmem x hx'
    let inclKer : f.ker →+ tors :=
      { toFun := fun x => ⟨x.1, hker_sub x.2⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hKfg : AddGroup.FG f.ker :=
      fg_of_inj inclKer hDfg (fun x y h => Subtype.ext (show x.1 = y.1 from congrArg (fun z : tors => z.1) h))
    have hexKer : f.rangeRestrict.ker = f.ker.subtype.range := by
      ext x
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, Subtype.exists]
      constructor
      · intro hx
        have hfx : f x = 0 := congrArg Subtype.val hx
        exact ⟨x, hfx, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact Subtype.ext ha
    exact (part1 f.ker A f.range f.ker.subtype f.rangeRestrict hexKer).1 hKfg (hrange hB)
  · have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      apply htf x
      rw [← hgf x, hx, map_zero]
    exact ⟨hinj, fg_of_inj f hB hinj⟩

lemma part3 : ¬ AddGroup.FG (ℕ → ZMod 2) := by
  intro hfg
  obtain ⟨S, hS⟩ := (fg_iff_finset (ℕ → ZMod 2)).mp hfg
  let key : ℕ → (S → ZMod 2) := fun n s => s.1 n
  have hconst : ∀ f ∈ AddSubgroup.closure (S : Set (ℕ → ZMod 2)),
      ∀ m n : ℕ, key m = key n → f m = f n := by
    intro f hf
    exact AddSubgroup.closure_induction
      (p := fun g _ => ∀ m n : ℕ, key m = key n → g m = g n)
      (fun g hg m n h => congrFun h ⟨g, hg⟩)
      (fun _ _ _ => rfl)
      (fun g₁ g₂ _ _ h₁ h₂ m n h => by simp [h₁ m n h, h₂ m n h])
      (fun g _ h₁ m n h => by simp [h₁ m n h])
      hf
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite key
  let ind : ℕ → ZMod 2 := fun k => if k = m then 1 else 0
  have hind : ind ∈ AddSubgroup.closure (S : Set (ℕ → ZMod 2)) := by rw [hS]; trivial
  have hval := hconst ind hind m n heq
  simp [ind, Ne.symm hne] at hval

lemma part4 (K Pic : Type u) [AddCommGroup K] [AddCommGroup Pic]
    (incl : Pic →+ K) (rank : K →+ ℤ) (det : K →+ Pic) (sec : ℤ →+ K)
    (hrs : ∀ n, rank (sec n) = n) (hds : ∀ n, det (sec n) = 0)
    (hri : ∀ p, rank (incl p) = 0) (hdi : ∀ p, det (incl p) = p)
    (hex : rank.ker = incl.range) :
    Nonempty (K ≃+ ℤ × Pic) ∧ (AddGroup.FG K ↔ AddGroup.FG Pic) ∧ (Finite Pic → AddGroup.FG K) := by
  let e : K ≃+ ℤ × Pic :=
    { toFun := fun x => (rank x, det x)
      invFun := fun q => sec q.1 + incl q.2
      map_add' := fun x y => Prod.ext (map_add rank x y) (map_add det x y)
      left_inv := fun x => by
        change sec (rank x) + incl (det x) = x
        have hk : x - sec (rank x) ∈ rank.ker := by
          rw [AddMonoidHom.mem_ker, map_sub, hrs, sub_self]
        rw [hex] at hk
        obtain ⟨p, hp⟩ := hk
        have hdet : det x = p := by
          have := congrArg det hp
          rw [map_sub, hds, sub_zero, hdi] at this
          exact this.symm
        rw [hdet, hp, add_sub_cancel]
      right_inv := fun ⟨n, p⟩ => by
        apply Prod.ext
        · simp [map_add, hrs, hri]
        · simp [map_add, hds, hdi] }
  have hiff : AddGroup.FG K ↔ AddGroup.FG Pic := by
    constructor
    · intro hK
      exact fg_of_surj det hK (fun p => ⟨incl p, hdi p⟩)
    · intro hP
      obtain ⟨SP, hSP⟩ := (fg_iff_finset Pic).mp hP
      classical
      let T : Finset K := insert (sec 1) (SP.image incl)
      refine (fg_iff_finset K).mpr ⟨T, eq_top_iff.mpr fun x _ => ?_⟩
      have hdecomp : x = sec (rank x) + incl (det x) := (e.left_inv x).symm
      rw [hdecomp]
      have h1 : sec (rank x) ∈ AddSubgroup.closure (T : Set K) := by
        rw [show rank x = rank x • (1 : ℤ) by simp, map_zsmul]
        exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp [T])) _
      have h2 : incl (det x) ∈ AddSubgroup.closure (T : Set K) := by
        have hp : det x ∈ AddSubgroup.closure (SP : Set Pic) := by rw [hSP]; trivial
        exact AddSubgroup.closure_induction
          (p := fun p _ => incl p ∈ AddSubgroup.closure (T : Set K))
          (fun p hp => AddSubgroup.subset_closure (by
            simp only [T, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image]
            exact Or.inr ⟨p, hp, rfl⟩))
          (by simp)
          (fun a b _ _ ha hb => by rw [map_add]; exact AddSubgroup.add_mem _ ha hb)
          (fun a _ ha => by rw [map_neg]; exact AddSubgroup.neg_mem _ ha)
          hp
      exact AddSubgroup.add_mem _ h1 h2
  refine ⟨⟨e⟩, hiff, fun hfin => hiff.mpr ?_⟩
  classical
  haveI : Fintype Pic := Fintype.ofFinite Pic
  exact (fg_iff_finset Pic).mpr ⟨Finset.univ, eq_top_iff.mpr fun p _ =>
    AddSubgroup.subset_closure (Finset.mem_univ p)⟩

lemma part5 (P Q : Type u) [AddCommGroup P] [AddCommGroup Q]
    [Module.Finite ℤ P] [Module.Free ℤ P] [Module.Finite ℤ Q] [Module.Free ℤ Q] :
    (Nonempty (P ≃ₗ[ℤ] Q) ↔ Module.finrank ℤ P = Module.finrank ℤ Q) ∧
    (∀ (M : Type u) [AddCommGroup M] [Module.Finite ℤ M] [Module.Free ℤ M]
      (i : P →ₗ[ℤ] M) (p : M →ₗ[ℤ] Q),
      Function.Injective i → Function.Surjective p → LinearMap.ker p = LinearMap.range i →
      Module.finrank ℤ M = Module.finrank ℤ P + Module.finrank ℤ Q) := by
  refine ⟨⟨fun ⟨e⟩ => e.finrank_eq, fun heq => ?_⟩, fun M _ _ _ i p hi hp hex => ?_⟩
  · let bP := Module.finBasis ℤ P
    let bQ := Module.finBasis ℤ Q
    exact ⟨bP.equiv bQ (finCongr heq)⟩
  · obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    let e : (P × Q) ≃ₗ[ℤ] M :=
      LinearEquiv.ofBijective (i.coprod s) ⟨?_, ?_⟩
    · rw [← e.finrank_eq, Module.finrank_prod]
    · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      change i x₁ + s y₁ = i x₂ + s y₂ at h
      have hp_eq := congrArg p h
      have hpi : ∀ x, p (i x) = 0 := fun x => by
        have : i x ∈ LinearMap.range i := ⟨x, rfl⟩
        rw [← hex] at this; exact this
      have hps : ∀ y, p (s y) = y := fun y => LinearMap.congr_fun hs y
      rw [map_add, map_add, hpi, hpi, zero_add, zero_add, hps, hps] at hp_eq
      subst hp_eq
      have hx : i x₁ = i x₂ := add_right_cancel h
      exact Prod.ext (hi hx) rfl
    · intro m
      have hker : m - s (p m) ∈ LinearMap.ker p := by
        rw [LinearMap.mem_ker, map_sub, show p (s (p m)) = p m from LinearMap.congr_fun hs (p m),
          sub_self]
      rw [hex] at hker
      obtain ⟨x, hx⟩ := hker
      refine ⟨(x, p m), ?_⟩
      change i x + s (p m) = m
      rw [hx, sub_add_cancel]

end OMA467506

theorem OMA.solution : type_of% @OMA.S_mo_467506.main :=
  ⟨OMA467506.part1, OMA467506.part2, OMA467506.part3, OMA467506.part4, OMA467506.part5⟩
