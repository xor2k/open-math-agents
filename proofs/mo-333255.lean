import OMAStatements.S_mo_333255
import Mathlib

open CategoryTheory OMA.S_mo_333255

private lemma bousfield_part {C : Type u} [Category.{v} C]
    (W : ∀ {X Y : C}, (X ⟶ Y) → Prop) (L : C → C) (η : ∀ X : C, X ⟶ L X)
    (hL : IsLocalization W L η) :
    (∀ {X Z : C}, IsLocal W Z → ∀ f : X ⟶ Z, ∃! fbar : L X ⟶ Z, η X ≫ fbar = f) ∧
    (∀ (X Z : C) (ζ : X ⟶ Z), IsLocal W Z → W ζ → ∃! e : L X ⟶ Z, IsIso e ∧ η X ≫ e = ζ) ∧
    (∀ X : C, IsLocal W X ↔ IsIso (η X)) ∧
    (∀ X : C, IsIso (η (L X))) ∧
    (∀ (ht3 : (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W f → W g → W (f ≫ g)) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W f → W (f ≫ g) → W g) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W g → W (f ≫ g) → W f) ∧
      (∀ {X Y : C} (f : X ⟶ Y), IsIso f → W f)),
      ∃ (F : C ⥤ C) (hobj : ∀ X, F.obj X = L X),
        (∀ {X Y} (f : X ⟶ Y), η X ≫ eqToHom (hobj X).symm ≫ F.map f ≫ eqToHom (hobj Y) = f ≫ η Y) ∧
        (∀ {X Y} (f : X ⟶ Y), W f ↔ IsIso (F.map f))) := by
  have huniv : ∀ {X Z : C}, IsLocal W Z → ∀ f : X ⟶ Z, ∃! fbar : L X ⟶ Z, η X ≫ fbar = f := by
    intro X Z hZ f
    rcases (hZ (η X) (hL.isEquiv X)).2 f with ⟨fbar, hfbar⟩
    exact ⟨fbar, hfbar, fun g hg => (hZ (η X) (hL.isEquiv X)).1 (hg.trans hfbar.symm)⟩
  have huniq : ∀ (X Z : C) (ζ : X ⟶ Z), IsLocal W Z → W ζ →
      ∃! e : L X ⟶ Z, IsIso e ∧ η X ≫ e = ζ := by
    intro X Z ζ hZ hζ
    rcases huniv hZ ζ with ⟨e, he, he_uniq⟩
    rcases (hL.isLocal X ζ hζ).2 (η X) with ⟨e', he'⟩
    dsimp only at he'
    have h1 : e ≫ e' = 𝟙 (L X) :=
      (hL.isLocal X (η X) (hL.isEquiv X)).1 (by dsimp only; rw [← Category.assoc, he, he', Category.comp_id])
    have h2 : e' ≫ e = 𝟙 Z :=
      (hZ ζ hζ).1 (by dsimp only; rw [← Category.assoc, he', he, Category.comp_id])
    exact ⟨e, ⟨⟨⟨e', h1, h2⟩⟩, he⟩, fun g ⟨_, hg⟩ => he_uniq g hg⟩
  have hlocal_iff : ∀ X : C, IsLocal W X ↔ IsIso (η X) := by
    intro X
    constructor
    · intro hX
      rcases huniv hX (𝟙 X) with ⟨r, hr, _⟩
      have h2 : r ≫ η X = 𝟙 (L X) :=
        (hL.isLocal X (η X) (hL.isEquiv X)).1 (by dsimp only; rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])
      exact ⟨⟨r, hr, h2⟩⟩
    · intro hiso Y Z f hf
      let e : X ≅ L X := asIso (η X)
      constructor
      · intro g₁ g₂ h
        dsimp only at h
        have := (hL.isLocal X f hf).1 (by
          change f ≫ (g₁ ≫ e.hom) = f ≫ (g₂ ≫ e.hom)
          rw [← Category.assoc, ← Category.assoc, h])
        have := congrArg (fun k => k ≫ e.inv) this
        simpa [Category.assoc] using this
      · intro g
        rcases (hL.isLocal X f hf).2 (g ≫ e.hom) with ⟨h, hh⟩
        refine ⟨h ≫ e.inv, ?_⟩
        dsimp only at hh ⊢
        rw [← Category.assoc, hh, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hidemp : ∀ X : C, IsIso (η (L X)) := fun X => (hlocal_iff (L X)).mp (hL.isLocal X)
  refine ⟨huniv, huniq, hlocal_iff, hidemp, ?_⟩
  rintro ⟨hcomp, hleft, hright, hisoW⟩
  let mapL : ∀ {X Y : C}, (X ⟶ Y) → (L X ⟶ L Y) := fun f =>
    (huniv (hL.isLocal _) (f ≫ η _)).choose
  have hnat : ∀ {X Y : C} (f : X ⟶ Y), η X ≫ mapL f = f ≫ η Y := fun f =>
    (huniv (hL.isLocal _) (f ≫ η _)).choose_spec.1
  have huniqL : ∀ {X Y : C} (f : X ⟶ Y) (g : L X ⟶ L Y), η X ≫ g = f ≫ η Y → g = mapL f :=
    fun f g hg => (huniv (hL.isLocal _) (f ≫ η _)).choose_spec.2 g hg
  let F : C ⥤ C :=
    { obj := L
      map := mapL
      map_id := fun X => (huniqL (𝟙 X) (𝟙 (L X)) (by simp)).symm
      map_comp := fun f g => (huniqL (f ≫ g) (mapL f ≫ mapL g) (by
        rw [← Category.assoc, hnat f, Category.assoc, hnat g, Category.assoc])).symm }
  refine ⟨F, fun _ => rfl, fun f => by simpa using hnat f, fun {X Y} f => ?_⟩
  constructor
  · intro hf
    have hfη : W (f ≫ η Y) := hcomp f (η Y) hf (hL.isEquiv Y)
    rcases huniq X (L Y) (f ≫ η Y) (hL.isLocal Y) hfη with ⟨e, ⟨he_iso, he_eq⟩, _⟩
    have : mapL f = e := (huniqL f e he_eq).symm
    change IsIso (mapL f)
    rwa [this]
  · intro hiso
    have h1 : W (η X ≫ mapL f) := hcomp (η X) (mapL f) (hL.isEquiv X) (hisoW _ hiso)
    rw [hnat f] at h1
    exact hright f (η Y) (hL.isEquiv Y) h1

private lemma lcs_antitone (G : Type u) [Group G] (s : ℕ) : lcs G (s + 1) ≤ lcs G s := by
  change ⁅lcs G s, (⊤ : Subgroup G)⁆ ≤ lcs G s
  rw [Subgroup.commutator_le]
  intro a ha b _
  haveI : (lcs G s).Normal := lcsNormal G s
  have hb : b * a⁻¹ * b⁻¹ ∈ lcs G s :=
    Subgroup.Normal.conj_mem inferInstance a⁻¹ ((lcs G s).inv_mem ha) b
  simpa [commutatorElement_def, mul_assoc] using (lcs G s).mul_mem ha hb

private lemma map_lcs_le {G H : Type u} [Group G] [Group H] (f : G →* H) (s : ℕ) :
    Subgroup.map f (lcs G s) ≤ lcs H s := by
  induction s with
  | zero => exact le_top
  | succ s ih =>
    change Subgroup.map f ⁅lcs G s, (⊤ : Subgroup G)⁆ ≤ ⁅lcs H s, (⊤ : Subgroup H)⁆
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih le_top

private lemma lcs_quot_eq_bot (G : Type u) [Group G] (s : ℕ) :
    lcs (G ⧸ lcs G s) s = ⊥ := by
  have hle : ∀ t : ℕ, lcs (G ⧸ lcs G s) t ≤ Subgroup.map (QuotientGroup.mk' (lcs G s)) (lcs G t) := by
    intro t
    induction t with
    | zero =>
      rintro x _
      induction x using QuotientGroup.induction_on with | H g =>
      exact ⟨g, trivial, rfl⟩
    | succ t ih =>
      have htop : (⊤ : Subgroup (G ⧸ lcs G s)) = Subgroup.map (QuotientGroup.mk' (lcs G s)) ⊤ := by
        ext x; constructor
        · intro _; induction x using QuotientGroup.induction_on with | H g => exact ⟨g, trivial, rfl⟩
        · intro _; trivial
      calc lcs (G ⧸ lcs G s) (t + 1)
          = ⁅lcs (G ⧸ lcs G s) t, (⊤ : Subgroup (G ⧸ lcs G s))⁆ := rfl
        _ ≤ ⁅Subgroup.map (QuotientGroup.mk' (lcs G s)) (lcs G t),
             Subgroup.map (QuotientGroup.mk' (lcs G s)) ⊤⁆ := by
            rw [htop]; exact Subgroup.commutator_mono ih le_rfl
        _ = Subgroup.map (QuotientGroup.mk' (lcs G s)) ⁅lcs G t, ⊤⁆ :=
            (Subgroup.map_commutator _ _ _).symm
  rw [eq_bot_iff]
  refine (hle s).trans ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (QuotientGroup.eq_one_iff g).mpr hg

private lemma lcs_le_of_le (G : Type u) [Group G] {a b : ℕ} (h : a ≤ b) :
    lcs G b ≤ lcs G a := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (lcs_antitone G _).trans ih

theorem OMA.solution : type_of% @OMA.S_mo_333255.main := by
  refine ⟨fun W L η hL => bousfield_part W L η hL, fun G _ => ?_⟩
  refine ⟨lcs_antitone G, lcs_quot_eq_bot G, ?_, ?_⟩
  · ext g
    change toNilpComp G g = 1 ↔ g ∈ ⨅ s : ℕ, lcs G s
    rw [Subgroup.mem_iInf]
    constructor
    · intro h s
      have hs := congrFun (congrArg Subtype.val h) s
      exact (QuotientGroup.eq_one_iff g).mp hs
    · intro h
      apply Subtype.ext; funext s
      exact (QuotientGroup.eq_one_iff g).mpr (h s)
  · intro c hc
    have hproj_bij : ∀ s : ℕ, c ≤ s → Function.Bijective (lcsProj G s) := by
      intro s hs
      have hbot : lcs G s = ⊥ := eq_bot_iff.mpr ((lcs_le_of_le G hs).trans hc.le)
      have hbot1 : lcs G (s + 1) = ⊥ := eq_bot_iff.mpr ((lcs_antitone G s).trans hbot.le)
      constructor
      · intro x y hxy
        induction x using QuotientGroup.induction_on with | H g₁ =>
        induction y using QuotientGroup.induction_on with | H g₂ =>
        have h1 : (QuotientGroup.mk g₁ : G ⧸ lcs G s) = QuotientGroup.mk g₂ := hxy
        have hm : g₁⁻¹ * g₂ ∈ lcs G s := QuotientGroup.eq.mp h1
        rw [hbot, Subgroup.mem_bot] at hm
        rw [inv_mul_eq_one.mp hm]
      · intro y
        induction y using QuotientGroup.induction_on with | H g =>
        exact ⟨QuotientGroup.mk g, rfl⟩
    have hker : (toNilpComp G).ker = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      have hc' := congrFun (congrArg Subtype.val hg) c
      have hm : g ∈ lcs G c := (QuotientGroup.eq_one_iff g).mp hc'
      rwa [hc] at hm
    constructor
    · exact (MonoidHom.ker_eq_bot_iff (toNilpComp G)).mp hker
    · intro x
      rcases QuotientGroup.mk_surjective (x.1 c) with ⟨g, hg⟩
      refine ⟨g, Subtype.ext (funext fun s => ?_)⟩
      have heq_ge : ∀ k : ℕ, (QuotientGroup.mk g : G ⧸ lcs G (c + k)) = x.1 (c + k) := by
        intro k
        induction k with
        | zero => exact hg
        | succ k ih =>
          apply (hproj_bij (c + k) (Nat.le_add_right c k)).1
          exact ih.trans (x.2 (c + k)).symm
      by_cases hs : c ≤ s
      · rcases Nat.exists_eq_add_of_le hs with ⟨k, rfl⟩
        exact heq_ge k
      · have hdown : ∀ t : ℕ, (QuotientGroup.mk g : G ⧸ lcs G (s + t)) = x.1 (s + t) →
            (QuotientGroup.mk g : G ⧸ lcs G s) = x.1 s := by
          intro t
          induction t with
          | zero => exact id
          | succ t ih =>
            intro h
            apply ih
            have := congrArg (lcsProj G (s + t)) h
            exact this.trans (x.2 (s + t))
        rcases Nat.exists_eq_add_of_le (le_of_not_ge hs) with ⟨t, ht⟩
        exact hdown t (by rw [← ht]; exact hg)
