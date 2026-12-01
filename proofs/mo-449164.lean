import OMAStatements.S_mo_449164

/-!
Proof of the labeled and unlabeled planar bipartite graph enumeration formulas
for given vertex color class sizes `m` and `n`.
-/

namespace OMA.S_mo_449164_Proof

open OMA.S_mo_449164 Equiv
open scoped Classical

private lemma minorModel_mono {U V : Type*} {pattern : U → U → Prop} {h₁ h₂ : V → V → Prop}
    (hsub : ∀ x y, h₁ x y → h₂ x y) (hm : minorModel pattern h₁) : minorModel pattern h₂ := by
  rcases hm with ⟨b, hne, hdisj, hconn, hadj⟩
  refine ⟨b, hne, hdisj, ?_, ?_⟩
  · intro i x hx y hy
    have hp := hconn i x hx y hy
    clear hy
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ⟨hstep.1, hstep.2.1, hsub _ _ hstep.2.2⟩
  · intro i j hij
    rcases hadj i j hij with ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, hx, y, hy, hsub x y hxy⟩

private lemma obstructed_mono {m n : ℕ} {A B : Finset (Edge m n)} (hAB : A ⊆ B)
    (hA : obstructed A) : obstructed B := by
  have hadj : ∀ x y : Vertex m n, adj A x y → adj B x y := by
    intro x y h
    cases x <;> cases y <;> simp only [adj] at h ⊢
    · exact hAB h
    · exact hAB h
  rcases hA with h5 | h33
  · exact Or.inl (minorModel_mono hadj h5)
  · exact Or.inr (minorModel_mono hadj h33)

private def vperm {m n : ℕ} (g : Relabel m n) : Perm (Vertex m n) :=
  g.1.sumCongr g.2

private lemma mem_map_rename {m n : ℕ} (g : Relabel m n) (A : Finset (Edge m n))
    (i : Fin m) (j : Fin n) :
    (g.1 i, g.2 j) ∈ A.map (rename m n g).toEmbedding ↔ (i, j) ∈ A := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    simp only [Equiv.coe_toEmbedding, rename, MonoidHom.coe_mk, OneHom.coe_mk,
      Equiv.prodCongr_apply] at h
    have ha : g.1 a = g.1 i := congrArg Prod.fst h
    have hb : g.2 b = g.2 j := congrArg Prod.snd h
    rw [g.1.injective ha, g.2.injective hb] at hab
    exact hab
  · intro hij
    exact ⟨(i, j), hij, rfl⟩

private lemma adj_map {m n : ℕ} (g : Relabel m n) (A : Finset (Edge m n)) (v w : Vertex m n) :
    adj (A.map (rename m n g).toEmbedding) (vperm g v) (vperm g w) ↔ adj A v w := by
  cases v with
  | inl i =>
    cases w with
    | inl i' => simp [vperm, adj]
    | inr j => simpa [vperm, adj] using mem_map_rename g A i j
  | inr j =>
    cases w with
    | inl i => simpa [vperm, adj] using mem_map_rename g A i j
    | inr j' => simp [vperm, adj]

private lemma reflTransGen_map {V W : Type*} {b : Set V} {h₁ : V → V → Prop} {h₂ : W → W → Prop}
    (e : V ≃ W) (he : ∀ v w, h₂ (e v) (e w) ↔ h₁ v w) {x y : V}
    (h : Relation.ReflTransGen (fun v w => v ∈ b ∧ w ∈ b ∧ h₁ v w) x y) :
    Relation.ReflTransGen (fun v' w' => v' ∈ e '' b ∧ w' ∈ e '' b ∧ h₂ v' w') (e x) (e y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨ha, hb, hab⟩
    exact Relation.ReflTransGen.tail ih ⟨⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩, (he _ _).mpr hab⟩

private lemma minorModel_equiv {U V W : Type*} {p : U → U → Prop}
    {h₁ : V → V → Prop} {h₂ : W → W → Prop} (e : V ≃ W)
    (he : ∀ v w, h₂ (e v) (e w) ↔ h₁ v w) (hm : minorModel p h₁) : minorModel p h₂ := by
  rcases hm with ⟨b, hne, hdisj, hconn, hadj⟩
  refine ⟨fun i => e '' b i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hne i).image e
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : x = y := e.injective hyx.symm
    subst hxy
    exact Set.disjoint_left.mp (hdisj i j hij) hx hy
  · intro i x' hx' y' hy'
    rcases hx' with ⟨x, hx, rfl⟩
    rcases hy' with ⟨y, hy, rfl⟩
    exact reflTransGen_map e he (hconn i x hx y hy)
  · intro i j hij
    rcases hadj i j hij with ⟨x, hx, y, hy, hxy⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (he x y).mpr hxy⟩

private lemma map_rename_mul {m n : ℕ} (g h : Relabel m n) (A : Finset (Edge m n)) :
    (A.map (rename m n h).toEmbedding).map (rename m n g).toEmbedding =
      A.map (rename m n (g * h)).toEmbedding := by
  rw [Finset.map_map]
  congr 1

private lemma map_rename_one {m n : ℕ} (A : Finset (Edge m n)) :
    A.map (rename m n 1).toEmbedding = A := by
  have hemb : (rename m n 1).toEmbedding = Function.Embedding.refl _ :=
    Function.Embedding.ext fun _ => rfl
  rw [hemb, Finset.map_refl]

private lemma obstructed_map {m n : ℕ} (g : Relabel m n) (A : Finset (Edge m n)) :
    obstructed (A.map (rename m n g).toEmbedding) ↔ obstructed A := by
  have hfwd : ∀ (h : Relabel m n) (B : Finset (Edge m n)),
      obstructed B → obstructed (B.map (rename m n h).toEmbedding) := by
    intro h B hB
    have he := adj_map h B
    rcases hB with h5 | h33
    · exact Or.inl (minorModel_equiv (vperm h) he h5)
    · exact Or.inr (minorModel_equiv (vperm h) he h33)
  constructor
  · intro h
    have h1 := hfwd g⁻¹ (A.map (rename m n g).toEmbedding) h
    rw [map_rename_mul, inv_mul_cancel, map_rename_one] at h1
    exact h1
  · exact hfwd g A

private lemma exists_minimalObstruction {m n : ℕ} (B : Finset (Edge m n)) (hB : obstructed B) :
    ∃ A ⊆ B, minimalObstruction A := by
  suffices h : ∀ k (C : Finset (Edge m n)), C.card = k → obstructed C →
      ∃ A ⊆ C, minimalObstruction A from h B.card B rfl hB
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro C hcard hC
    by_cases hmin : ∀ D ⊂ C, ¬ obstructed D
    · exact ⟨C, Finset.Subset.rfl, hC, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨D, hDC, hD⟩
      have hDcard : D.card < k := hcard ▸ Finset.card_lt_card hDC
      rcases ih D.card hDcard D rfl hD with ⟨A, hAD, hAmin⟩
      exact ⟨A, hAD.trans hDC.subset, hAmin⟩

private lemma admissible_iff_not_obstructed {m n : ℕ} (B : Finset (Edge m n)) :
    admissible B ↔ ¬ obstructed B := by
  constructor
  · intro hadm hB
    rcases exists_minimalObstruction B hB with ⟨A, hAB, hAmin⟩
    have hAforb : A ∈ forbidden m n := by
      rw [forbidden, Finset.mem_filter]
      refine ⟨Finset.mem_univ A, 1, A, hAmin, ?_⟩
      exact (map_rename_one A).symm
    exact hadm A hAforb hAB
  · intro hnotB A hA hAB
    rw [forbidden, Finset.mem_filter] at hA
    rcases hA with ⟨_, g, A₀, hA₀min, rfl⟩
    have hA₀ : obstructed A₀ := hA₀min.1
    have hAobs : obstructed (A₀.map (rename m n g).toEmbedding) := (obstructed_map g A₀).mpr hA₀
    exact hnotB (obstructed_mono hAB hAobs)

private lemma admissible_map {m n : ℕ} (g : Relabel m n) (B : Finset (Edge m n)) :
    admissible (B.map (rename m n g).toEmbedding) ↔ admissible B := by
  rw [admissible_iff_not_obstructed, admissible_iff_not_obstructed, obstructed_map]

private lemma sum_neg_one_pow_card_powerset {β : Type*} (S : Finset β) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp
  · rw [if_neg hS]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hS_eq : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
    rw [hS_eq, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcancel : ∀ T ∈ (S.erase a).powerset,
            (-1 : ℤ) ^ (insert a T).card = - ((-1 : ℤ) ^ T.card) := by
          intro T hT
          have haT : a ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
          rw [Finset.card_insert_of_notMem haT, pow_succ]
          ring
        rw [Finset.sum_congr rfl hcancel, Finset.sum_neg_distrib, add_neg_cancel]
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha₁ : a ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
        have ha₂ : a ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
        have h1 : insert a T₁ = insert a T₂ := heq
        exact (Finset.erase_insert ha₁).symm.trans (by rw [h1, Finset.erase_insert ha₂])
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_image] at hT2
      rcases hT2 with ⟨T', _, rfl⟩
      have haT : a ∈ insert a T' := Finset.mem_insert_self a T'
      exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hT1 haT)).1 rfl

private lemma card_supersets {α : Type*} [Fintype α] (U : Finset α) :
    (Finset.univ.filter (fun B : Finset α => U ⊆ B)).card = 2 ^ (Fintype.card α - U.card) := by
  have hdiff : (Finset.univ \ U).card = Fintype.card α - U.card := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    rw [Finset.card_univ] at hsum
    omega
  rw [← hdiff, ← Finset.card_powerset]
  symm
  refine Finset.card_bij (fun S _ => S ∪ U) ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.subset_union_right⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 : Disjoint S₁ U := by
      rw [Finset.disjoint_left]
      intro x hx
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS₁ hx)).2
    have h2 : Disjoint S₂ U := by
      rw [Finset.disjoint_left]
      intro x hx
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS₂ hx)).2
    have := congrArg (fun X => X \ U) heq
    simpa [Finset.union_sdiff_cancel_right h1, Finset.union_sdiff_cancel_right h2] using this
  · intro B hB
    rw [Finset.mem_filter] at hB
    refine ⟨B \ U, Finset.mem_powerset.mpr ?_, Finset.sdiff_union_of_subset hB.2⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩

private lemma card_avoiding_eq_countSum {α : Type*} [Fintype α] (F : Finset (Finset α)) :
    ((Finset.univ.filter fun B : Finset α => ∀ A ∈ F, ¬ A ⊆ B).card : ℤ) = countSum F := by
  have h1 : ((Finset.univ.filter fun B : Finset α => ∀ A ∈ F, ¬ A ⊆ B).card : ℤ) =
      ∑ B : Finset α, if F.filter (fun A => A ⊆ B) = ∅ then (1 : ℤ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hB : ∀ A ∈ F, ¬ A ⊆ B
    · have hf : F.filter (fun A => A ⊆ B) = ∅ := Finset.filter_eq_empty_iff.mpr hB
      rw [if_pos hB, Nat.cast_one, if_pos hf]
    · have hf : F.filter (fun A => A ⊆ B) ≠ ∅ := by
        intro heq
        exact hB (Finset.filter_eq_empty_iff.mp heq)
      rw [if_neg hB, Nat.cast_zero, if_neg hf]
  rw [h1]
  have h2 : ∀ B : Finset α,
      (if F.filter (fun A => A ⊆ B) = ∅ then (1 : ℤ) else 0) =
        ∑ T ∈ F.powerset, if T.biUnion id ⊆ B then (-1 : ℤ) ^ T.card else 0 := by
    intro B
    have hpow : (F.filter (fun A => A ⊆ B)).powerset =
        F.powerset.filter (fun T => T.biUnion id ⊆ B) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff,
        Finset.mem_biUnion, id_eq]
      exact ⟨fun h => ⟨fun x hx => (h hx).1, fun _ ⟨x, hx, ha⟩ => (h hx).2 ha⟩,
        fun h x hx => ⟨h.1 hx, fun _ ha => h.2 ⟨x, hx, ha⟩⟩⟩
    have hsum := sum_neg_one_pow_card_powerset (F.filter (fun A => A ⊆ B))
    rw [hpow, Finset.sum_filter] at hsum
    by_cases hE : F.filter (fun A => A ⊆ B) = ∅
    · rw [if_pos hE] at hsum ⊢
      exact hsum.symm
    · rw [if_neg hE] at hsum ⊢
      exact hsum.symm
  simp_rw [h2]
  rw [Finset.sum_comm]
  rw [countSum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, card_supersets]
  norm_cast

private lemma natCard_avoiding_eq_countSum {α : Type*} [Fintype α] (F : Finset (Finset α)) :
    (Nat.card {B : Finset α // ∀ A ∈ F, ¬ A ⊆ B} : ℤ) = countSum F := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_avoiding_eq_countSum F

private instance instMulActionAdmissible (m n : ℕ) :
    MulAction (Relabel m n) {B : Finset (Edge m n) // admissible B} where
  smul g B := ⟨B.val.map (rename m n g).toEmbedding, (admissible_map g B.val).mpr B.property⟩
  one_smul B := Subtype.ext (map_rename_one B.val)
  mul_smul g h B := Subtype.ext (map_rename_mul g h B.val).symm

private lemma sameCycle_iff_in_B {α : Type*} [Fintype α] (σ : Perm α) (B : Finset α)
    (hB : B.map σ.toEmbedding = B) :
    ∀ e₁ e₂ : α, (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) e₁ =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) e₂) → (e₁ ∈ B ↔ e₂ ∈ B) := by
  have hstep : ∀ e : α, e ∈ B ↔ σ e ∈ B := by
    intro e
    constructor
    · intro he
      rw [← hB]
      exact Finset.mem_map.mpr ⟨e, he, rfl⟩
    · intro hse
      rw [← hB] at hse
      rcases Finset.mem_map.mp hse with ⟨e', he', hee'⟩
      have : e' = e := σ.injective hee'
      rwa [← this]
  have hpow : ∀ (k : ℤ) (e : α), e ∈ B ↔ (σ ^ k) e ∈ B := by
    intro k
    induction k using Int.induction_on with
    | zero => intro e; simp
    | succ k ih =>
      intro e
      rw [add_comm, zpow_add, zpow_one, Perm.coe_mul, Function.comp_apply, ← hstep, ih e]
    | pred k ih =>
      intro e
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.coe_mul, Function.comp_apply]
      have hinv : ∀ y : α, σ ((σ⁻¹) y) = y := fun y =>
        congrFun (congrArg DFunLike.coe (mul_inv_cancel σ)) y
      have := hstep ((σ⁻¹) ((σ ^ (- (k : ℤ))) e))
      rw [hinv] at this
      rw [this, ih e]
  intro e₁ e₂ hq
  have hsc : σ.SameCycle e₁ e₂ := Quotient.exact hq
  rcases hsc with ⟨k, rfl⟩
  exact hpow k e₁

private lemma map_eq_self_of_orbit_invariant {α : Type*} [Fintype α] (σ : Perm α)
    (B : Finset α) (hB : B.map σ.toEmbedding = B) :
    Finset.univ.filter (fun e : α =>
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) e ∈
        B.image (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))) = B := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
  constructor
  · rintro ⟨e', he', heq⟩
    exact (sameCycle_iff_in_B σ B hB e' e heq).mp he'
  · intro he
    exact ⟨e, he, rfl⟩

private noncomputable def fixedByEquivAvoiding {m n : ℕ} (g : Relabel m n) :
    MulAction.fixedBy {B : Finset (Edge m n) // admissible B} g ≃
      {C : Finset (EdgeOrbit g) // ∀ P ∈ projected g, ¬ P ⊆ C} where
  toFun B :=
    ⟨B.val.val.image (@Quotient.mk (Edge m n) (Equiv.Perm.SameCycle.setoid (rename m n g))),
      by
        have hfix : B.val.val.map (rename m n g).toEmbedding = B.val.val :=
          congrArg Subtype.val B.property
        intro P hP hPC
        rw [projected, Finset.mem_image] at hP
        rcases hP with ⟨A, hA, rfl⟩
        have hAB : A ⊆ B.val.val := by
          intro e he
          have hπe : (@Quotient.mk (Edge m n)
              (Equiv.Perm.SameCycle.setoid (rename m n g)) e) ∈
                B.val.val.image (@Quotient.mk (Edge m n)
                  (Equiv.Perm.SameCycle.setoid (rename m n g))) :=
            hPC (Finset.mem_image_of_mem _ he)
          have heq := map_eq_self_of_orbit_invariant (rename m n g) B.val.val hfix
          rw [← heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hπe⟩
        exact B.val.property A hA hAB⟩
  invFun C :=
    let π := @Quotient.mk (Edge m n) (Equiv.Perm.SameCycle.setoid (rename m n g))
    let B₀ : Finset (Edge m n) := Finset.univ.filter (fun e => π e ∈ C.val)
    have hB₀_inv : B₀.map (rename m n g).toEmbedding = B₀ := by
      have hπ_step : ∀ e : Edge m n, π ((rename m n g) e) = π e := fun e => by
        symm
        exact Quotient.sound (show (rename m n g).SameCycle e ((rename m n g) e) from ⟨1, by simp⟩)
      have hπ_inv : ∀ e : Edge m n, π ((rename m n g)⁻¹ e) = π e := fun e =>
        Quotient.sound (show (rename m n g).SameCycle ((rename m n g)⁻¹ e) e from ⟨1, by simp⟩)
      ext e
      rw [Finset.mem_map]
      constructor
      · rintro ⟨e', he', rfl⟩
        rw [Finset.mem_filter] at he' ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        change π ((rename m n g) e') ∈ C.val
        rw [hπ_step e']
        exact he'.2
      · intro he
        rw [Finset.mem_filter] at he
        refine ⟨(rename m n g)⁻¹ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        change π ((rename m n g)⁻¹ e) ∈ C.val
        rw [hπ_inv e]
        exact he.2
    have hB₀_adm : admissible B₀ := by
      intro A hA hAB
      have hP : A.image π ∈ projected g := Finset.mem_image_of_mem _ hA
      have hPC : A.image π ⊆ C.val := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨e, he, rfl⟩
        exact (Finset.mem_filter.mp (hAB he)).2
      exact C.property (A.image π) hP hPC
    ⟨⟨B₀, hB₀_adm⟩, Subtype.ext hB₀_inv⟩
  left_inv B := by
    have hfix : B.val.val.map (rename m n g).toEmbedding = B.val.val :=
      congrArg Subtype.val B.property
    apply Subtype.ext
    apply Subtype.ext
    exact map_eq_self_of_orbit_invariant (rename m n g) B.val.val hfix
  right_inv C := by
    apply Subtype.ext
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (Finset.mem_filter.mp he).2
    · intro hx
      obtain ⟨e, rfl⟩ := Quotient.exists_rep x
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

private lemma fixedBy_card_eq_countSum_projected {m n : ℕ} (g : Relabel m n) :
    (Nat.card (MulAction.fixedBy {B : Finset (Edge m n) // admissible B} g) : ℤ) =
      countSum (projected g) := by
  have h1 : Nat.card (MulAction.fixedBy {B : Finset (Edge m n) // admissible B} g) =
      Nat.card {C : Finset (EdgeOrbit g) // ∀ P ∈ projected g, ¬ P ⊆ C} :=
    Nat.card_congr (fixedByEquivAvoiding g)
  rw [h1]
  convert natCard_avoiding_eq_countSum (projected g)

end OMA.S_mo_449164_Proof

section
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_449164.main := by
  intro m n
  open OMA.S_mo_449164 in
  open OMA.S_mo_449164_Proof in
  refine ⟨admissible_iff_not_obstructed, ?_, ?_⟩
  · have heq : (Finset.univ.filter fun B : Finset (Edge m n) => ¬ obstructed B).card =
        Nat.card {B : Finset (Edge m n) // ∀ A ∈ forbidden m n, ¬ A ⊆ B} := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun B => (admissible_iff_not_obstructed B).symm)
    rw [heq]
    convert natCard_avoiding_eq_countSum (forbidden m n)
  · refine ⟨MulAction.orbitRel (Relabel m n) {B : Finset (Edge m n) // admissible B}, ?_, ?_⟩
    · intro B C
      rw [MulAction.orbitRel_apply]
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨g, congrArg Subtype.val hg⟩
      · rintro ⟨g, hg⟩
        exact ⟨g, Subtype.ext hg⟩
    · have hburn : ∑ g : Relabel m n,
          Nat.card (MulAction.fixedBy {B : Finset (Edge m n) // admissible B} g) =
          Nat.card (Quotient (MulAction.orbitRel (Relabel m n)
            {B : Finset (Edge m n) // admissible B})) * Nat.card (Relabel m n) := by
        have hcongr := Nat.card_congr
          (MulAction.sigmaFixedByEquivOrbitsProdGroup (Relabel m n)
            {B : Finset (Edge m n) // admissible B})
        rw [Nat.card_sigma, Nat.card_prod] at hcongr
        exact hcongr
      have hcardG : Nat.card (Relabel m n) = m.factorial * n.factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
          Fintype.card_fin, Fintype.card_fin]
      rw [hcardG] at hburn
      have hburn_int : (Nat.card (Quotient (MulAction.orbitRel (Relabel m n)
          {B : Finset (Edge m n) // admissible B})) : ℤ) * (m.factorial * n.factorial : ℕ) =
          ∑ g : Relabel m n,
            (Nat.card (MulAction.fixedBy {B : Finset (Edge m n) // admissible B} g) : ℤ) := by
        norm_cast
        exact hburn.symm
      rw [hburn_int]
      refine Finset.sum_congr rfl fun g _ => fixedBy_card_eq_countSum_projected g

end
