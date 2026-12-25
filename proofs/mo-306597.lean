import OMAStatements.S_mo_306597

open OMA.S_mo_306597
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_306597.main := by
  constructor
  · intro C _ R
    have h_inter : ∀ {x y : C} {f : x ⟶ y}, R.inv f → R.dir f →
        ∃ h : x = y, HEq f (𝟙 x) := by
      intro x y f hi hd
      have h1 : R.deg x ≤ R.deg y := R.dir_deg_le hd
      have h2 : R.deg y ≤ R.deg x := R.inv_deg_le hi
      exact R.dir_deg_eq_id hd (le_antisymm h1 h2)
    have h_iso : ∀ {x y : C} (e : x ≅ y),
        ∃ h : x = y, HEq e.hom (𝟙 x) := by
      intro x y e
      obtain ⟨z₁, m₁, d₁, hm₁, hd₁, hfac₁⟩ := R.factor_exists e.hom
      obtain ⟨z₂, m₂, d₂, hm₂, hd₂, hfac₂⟩ := R.factor_exists e.inv
      obtain ⟨z₃, m₃, d₃, hm₃, hd₃, hfac₃⟩ := R.factor_exists (d₁ ≫ m₂)
      have hcomp_id : (m₁ ≫ m₃) ≫ (d₃ ≫ d₂) = 𝟙 x ≫ 𝟙 x := by
        calc (m₁ ≫ m₃) ≫ (d₃ ≫ d₂)
            = m₁ ≫ (m₃ ≫ d₃) ≫ d₂ := by simp only [Category.assoc]
          _ = m₁ ≫ (d₁ ≫ m₂) ≫ d₂ := by rw [hfac₃]
          _ = (m₁ ≫ d₁) ≫ (m₂ ≫ d₂) := by simp only [Category.assoc]
          _ = e.hom ≫ e.inv := by rw [hfac₁, hfac₂]
          _ = 𝟙 x := e.hom_inv_id
          _ = 𝟙 x ≫ 𝟙 x := by simp
      obtain ⟨hz3x, hm_eq, hd_eq⟩ := R.factor_unique
        (R.inv_comp hm₁ hm₃) (R.dir_comp hd₃ hd₂)
        (R.inv_id x) (R.dir_id x) hcomp_id
      have hm_eq' : HEq (m₁ ≫ m₃) (𝟙 x) := hm_eq
      have hd_eq' : HEq (d₃ ≫ d₂) (𝟙 x) := hd_eq
      have hdeg_m1 : R.deg z₁ = R.deg x := by
        have h1 : R.deg z₁ ≤ R.deg x := R.inv_deg_le hm₁
        have h2 : R.deg z₃ ≤ R.deg z₁ := R.inv_deg_le hm₃
        have h3 : R.deg z₃ = R.deg x := by rw [hz3x]
        omega
      have hdeg_d2 : R.deg z₂ = R.deg x := by
        have h1 : R.deg z₂ ≤ R.deg x := R.dir_deg_le hd₂
        have h2 : R.deg z₃ ≤ R.deg z₂ := R.dir_deg_le hd₃
        have h3 : R.deg z₃ = R.deg x := by rw [hz3x]
        omega
      obtain ⟨hz1x, hm1_id⟩ := R.inv_deg_eq_id hm₁ hdeg_m1
      subst hz1x
      have hm1_id' : m₁ = 𝟙 x := eq_of_heq hm1_id
      have hhom_dir : R.dir e.hom := by
        rw [← hfac₁, hm1_id', Category.id_comp]; exact hd₁
      -- Symmetric factorization for e.inv ≫ e.hom = 𝟙 y to get R.inv e.hom
      obtain ⟨z₄, m₄, d₄, hm₄, hd₄, hfac₄⟩ := R.factor_exists (d₂ ≫ m₁)
      have hcomp_y : (m₂ ≫ m₄) ≫ (d₄ ≫ d₁) = 𝟙 y ≫ 𝟙 y := by
        calc (m₂ ≫ m₄) ≫ (d₄ ≫ d₁)
            = m₂ ≫ (m₄ ≫ d₄) ≫ d₁ := by simp only [Category.assoc]
          _ = m₂ ≫ (d₂ ≫ m₁) ≫ d₁ := by rw [hfac₄]
          _ = (m₂ ≫ d₂) ≫ (m₁ ≫ d₁) := by simp only [Category.assoc]
          _ = e.inv ≫ e.hom := by rw [hfac₂, hfac₁]
          _ = 𝟙 y := e.inv_hom_id
          _ = 𝟙 y ≫ 𝟙 y := by simp
      obtain ⟨hz4y, _, _⟩ := R.factor_unique
        (R.inv_comp hm₂ hm₄) (R.dir_comp hd₄ hd₁)
        (R.inv_id y) (R.dir_id y) hcomp_y
      have hdeg_d1 : R.deg x = R.deg y := by
        have h1 : R.deg x ≤ R.deg y := R.dir_deg_le hd₁
        have h2 : R.deg z₄ ≤ R.deg x := R.dir_deg_le hd₄
        have h3 : R.deg z₄ = R.deg y := by rw [hz4y]
        omega
      have hhom_inv : R.inv e.hom := by
        obtain ⟨hxy, heq⟩ := R.dir_deg_eq_id hhom_dir hdeg_d1
        subst hxy
        have : e.hom = 𝟙 x := eq_of_heq heq
        rw [this]; exact R.inv_id x
      exact h_inter hhom_inv hhom_dir
    have h_lift : ∀ {a b c d : C} {l : a ⟶ b} {r : c ⟶ d} {u : a ⟶ c} {v : b ⟶ d},
        R.inv l → R.dir r → l ≫ v = u ≫ r →
        ∃! t : b ⟶ c, l ≫ t = u ∧ t ≫ r = v := by
      intro a b c d l r u v hl hr hsq
      obtain ⟨z₁, u₁, u₂, hu₁, hu₂, hufac⟩ := R.factor_exists u
      obtain ⟨z₂, v₁, v₂, hv₁, hv₂, hvfac⟩ := R.factor_exists v
      have hfac_eq : (l ≫ v₁) ≫ v₂ = u₁ ≫ (u₂ ≫ r) := by
        calc (l ≫ v₁) ≫ v₂
            = l ≫ (v₁ ≫ v₂) := by simp only [Category.assoc]
          _ = l ≫ v := by rw [hvfac]
          _ = u ≫ r := hsq
          _ = (u₁ ≫ u₂) ≫ r := by rw [hufac]
          _ = u₁ ≫ (u₂ ≫ r) := by simp only [Category.assoc]
      obtain ⟨hz, hm_eq, hd_eq⟩ := R.factor_unique
        (R.inv_comp hl hv₁) hv₂ hu₁ (R.dir_comp hu₂ hr) hfac_eq
      subst hz
      have hm_eq' : l ≫ v₁ = u₁ := eq_of_heq hm_eq
      have hd_eq' : v₂ = u₂ ≫ r := eq_of_heq hd_eq
      refine ⟨v₁ ≫ u₂, ⟨?_, ?_⟩, ?_⟩
      · calc l ≫ (v₁ ≫ u₂) = (l ≫ v₁) ≫ u₂ := by simp only [Category.assoc]
          _ = u₁ ≫ u₂ := by rw [hm_eq']
          _ = u := hufac
      · calc (v₁ ≫ u₂) ≫ r = v₁ ≫ (u₂ ≫ r) := by simp only [Category.assoc]
          _ = v₁ ≫ v₂ := by rw [← hd_eq']
          _ = v := hvfac
      · intro t ⟨htu, htv⟩
        obtain ⟨zₜ, t₁, t₂, ht₁, ht₂, htfac⟩ := R.factor_exists t
        have h1 : (l ≫ t₁) ≫ t₂ = u₁ ≫ u₂ := by
          rw [Category.assoc, htfac, htu, hufac]
        obtain ⟨hz1, _, ht2_eq⟩ := R.factor_unique
          (R.inv_comp hl ht₁) ht₂ hu₁ hu₂ h1
        subst hz1
        have ht2_eq' : t₂ = u₂ := eq_of_heq ht2_eq
        have h2 : t₁ ≫ (u₂ ≫ r) = v₁ ≫ v₂ := by
          rw [← Category.assoc, ← ht2_eq', htfac, htv, hvfac]
        obtain ⟨hz2, ht1_eq, _⟩ := R.factor_unique
          ht₁ (R.dir_comp hu₂ hr) hv₁ hv₂ h2
        rw [← htfac, ht2_eq']
        exact congrArg (fun k => k ≫ u₂) (by cases hz2; exact eq_of_heq ht1_eq)
    exact ⟨h_inter, h_iso, h_lift⟩
  · intro G _
    constructor
    · rintro ⟨R⟩
      constructor
      intro a b
      have ha : ∃ h : SingleObj.star G = SingleObj.star G,
          HEq (a : SingleObj.star G ⟶ SingleObj.star G) (𝟙 (SingleObj.star G)) := by
        obtain ⟨z₁, m₁, d₁, hm₁, hd₁, hfac₁⟩ := R.factor_exists (a : SingleObj.star G ⟶ SingleObj.star G)
        cases z₁
        obtain ⟨_, hm1_id⟩ := R.inv_deg_eq_id hm₁ rfl
        obtain ⟨_, hd1_id⟩ := R.dir_deg_eq_id hd₁ rfl
        have hm1' : m₁ = 𝟙 (SingleObj.star G) := eq_of_heq hm1_id
        have hd1' : d₁ = 𝟙 (SingleObj.star G) := eq_of_heq hd1_id
        refine ⟨rfl, ?_⟩
        exact heq_of_eq (by rw [← hfac₁, hm1', hd1']; exact Category.id_comp (𝟙 _))
      have hb : ∃ h : SingleObj.star G = SingleObj.star G,
          HEq (b : SingleObj.star G ⟶ SingleObj.star G) (𝟙 (SingleObj.star G)) := by
        obtain ⟨z₁, m₁, d₁, hm₁, hd₁, hfac₁⟩ := R.factor_exists (b : SingleObj.star G ⟶ SingleObj.star G)
        cases z₁
        obtain ⟨_, hm1_id⟩ := R.inv_deg_eq_id hm₁ rfl
        obtain ⟨_, hd1_id⟩ := R.dir_deg_eq_id hd₁ rfl
        have hm1' : m₁ = 𝟙 (SingleObj.star G) := eq_of_heq hm1_id
        have hd1' : d₁ = 𝟙 (SingleObj.star G) := eq_of_heq hd1_id
        refine ⟨rfl, ?_⟩
        exact heq_of_eq (by rw [← hfac₁, hm1', hd1']; exact Category.id_comp (𝟙 _))
      have ha1 : a = 1 := eq_of_heq ha.2
      have hb1 : b = 1 := eq_of_heq hb.2
      rw [ha1, hb1]
    · intro hsub
      refine ⟨{
        deg := fun _ => 0
        dir := fun f => f = 𝟙 _
        inv := fun f => f = 𝟙 _
        dir_id := fun _ => rfl
        inv_id := fun _ => rfl
        dir_comp := fun hf hg => by rw [hf, hg]; exact Category.id_comp (𝟙 _)
        inv_comp := fun hf hg => by rw [hf, hg]; exact Category.id_comp (𝟙 _)
        dir_deg_le := fun _ => le_rfl
        inv_deg_le := fun _ => le_rfl
        dir_deg_eq_id := fun {x y f} hf _ => by
          cases x; cases y; exact ⟨rfl, heq_of_eq hf⟩
        inv_deg_eq_id := fun {x y f} hf _ => by
          cases x; cases y; exact ⟨rfl, heq_of_eq hf⟩
        factor_exists := fun {x y} f => by
          cases x; cases y
          exact ⟨SingleObj.star G, 𝟙 _, 𝟙 _, rfl, rfl,
            (Category.id_comp (𝟙 _)).trans (Subsingleton.elim (1 : G) f)⟩
        factor_unique := fun {x y z₁ z₂ m₁ e₁ m₂ e₂} hm₁ he₁ hm₂ he₂ _ => by
          cases x; cases y; cases z₁; cases z₂
          exact ⟨rfl, heq_of_eq (hm₁.trans hm₂.symm), heq_of_eq (he₁.trans he₂.symm)⟩
      }⟩
