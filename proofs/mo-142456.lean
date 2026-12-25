import OMAStatements.S_mo_142456

open OMA.S_mo_142456

namespace OMA.P142456

open CategoryTheory MonoidalCategory TensorProduct DirectSum

universe w u v

section one

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

theorem smul_tensor' {W X Y Z : C} (c : k) (f : W ⟶ X) (g : Y ⟶ Z) : (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by
  simp [MonoidalCategory.tensorHom_def]

theorem tensor_smul' {W X Y Z : C} (c : k) (f : W ⟶ X) (g : Y ⟶ Z) : f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  simp [MonoidalCategory.tensorHom_def]

theorem mate_add [RightRigidCategory C] {X Y : C} (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp only [rightAdjointMate, MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Preadditive.comp_add]

theorem mate_smul [RightRigidCategory C] {X Y : C} (c : k) (f : X ⟶ Y) : (c • f)ᘁ = c • fᘁ := by
  simp only [rightAdjointMate, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]

variable {V E L : Type} (B : L → C) {O O' O'' : E × Bool → C}

omit [Preadditive C] [MonoidalPreadditive C] in
theorem tmap_id (s : List ((E × Bool) ⊕ L)) : tmap B (fun h => 𝟙 (O h)) s = 𝟙 (Tens B O s) := by
  induction s with
  | nil => rfl
  | cons h s ih =>
    have e : move B (fun h => 𝟙 (O h)) h = 𝟙 (Obj B O h) := by
      rcases h with h | l <;> rfl
    show move B (fun h => 𝟙 (O h)) h ⊗ₘ tmap B (fun h => 𝟙 (O h)) s = 𝟙 (Obj B O h ⊗ Tens B O s)
    rw [e, ih, id_tensorHom_id]

omit [Preadditive C] [MonoidalPreadditive C] in
theorem tmap_comp (φ : ∀ h, O h ⟶ O' h) (ψ : ∀ h, O' h ⟶ O'' h) (s : List ((E × Bool) ⊕ L)) :
    tmap B (fun h => φ h ≫ ψ h) s = tmap B φ s ≫ tmap B ψ s := by
  induction s with
  | nil => exact (Category.comp_id _).symm
  | cons h s ih =>
    have e : move B (fun h => φ h ≫ ψ h) h = move B φ h ≫ move B ψ h := by
      rcases h with h | l
      · rfl
      · exact (Category.comp_id _).symm
    show move B (fun h => φ h ≫ ψ h) h ⊗ₘ tmap B (fun h => φ h ≫ ψ h) s =
      (move B φ h ⊗ₘ tmap B φ s) ≫ (move B ψ h ⊗ₘ tmap B ψ s)
    rw [e, ih, tensorHom_comp_tensorHom]

/-- x occurs exactly once in a list -/
def One {T : Type} (x : T) : List T → Prop
  | [] => False
  | y :: s => (y = x ∧ x ∉ s) ∨ (y ≠ x ∧ One x s)

theorem one_of_count {T : Type} (x : T) (I : ∀ y : T, Decidable (y = x)) (s : List T)
    (h : s.countP (fun y => @decide (y = x) (I y)) = 1) : One x s := by
  induction s with
  | nil => exact absurd h (by simp)
  | cons y s ih =>
    by_cases hy : y = x
    · rw [List.countP_cons_of_pos (by simpa using hy)] at h
      refine Or.inl ⟨hy, fun hx => ?_⟩
      have h0 : s.countP (fun y => @decide (y = x) (I y)) = 0 := by omega
      exact List.countP_eq_zero.1 h0 x hx (by simp)
    · rw [List.countP_cons_of_neg (by simpa using hy)] at h
      exact Or.inr ⟨hy, ih h⟩

section lin

variable [DecidableEq (E × Bool)]

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] in
theorem move_other (φ : ∀ h, O h ⟶ O' h) (h : E × Bool) (a : O h ⟶ O' h) (h' : (E × Bool) ⊕ L) (hh : h' ≠ Sum.inl h) :
    move B (Function.update φ h a) h' = move B φ h' := by
  rcases h' with h' | l
  · exact Function.update_of_ne (fun h1 => hh (congrArg Sum.inl h1)) _ _
  · rfl

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] in
theorem move_same (φ : ∀ h, O h ⟶ O' h) (h : E × Bool) (a : O h ⟶ O' h) :
    move B (Function.update φ h a) (Sum.inl h) = a := Function.update_self _ _ _

omit [Preadditive C] [MonoidalPreadditive C] in
theorem tmap_other (φ : ∀ h, O h ⟶ O' h) (h : E × Bool) (a : O h ⟶ O' h) (s : List ((E × Bool) ⊕ L))
    (hs : Sum.inl h ∉ s) : tmap B (Function.update φ h a) s = tmap B φ s := by
  induction s with
  | nil => rfl
  | cons h' s ih =>
    rw [List.mem_cons, not_or] at hs
    show move B (Function.update φ h a) h' ⊗ₘ tmap B (Function.update φ h a) s = move B φ h' ⊗ₘ tmap B φ s
    rw [ih hs.2, move_other B φ h a h' (Ne.symm hs.1)]

theorem tmap_add (φ : ∀ h, O h ⟶ O' h) (h : E × Bool) (a a' : O h ⟶ O' h)
    (s : List ((E × Bool) ⊕ L)) (hs : One (Sum.inl h) s) : tmap B (Function.update φ h (a + a')) s =
      tmap B (Function.update φ h a) s + tmap B (Function.update φ h a') s := by
  induction s with
  | nil => exact hs.elim
  | cons h' s ih =>
    show move B (Function.update φ h (a + a')) h' ⊗ₘ tmap B (Function.update φ h (a + a')) s =
      move B (Function.update φ h a) h' ⊗ₘ tmap B (Function.update φ h a) s +
      move B (Function.update φ h a') h' ⊗ₘ tmap B (Function.update φ h a') s
    rcases hs with ⟨hh, h0⟩ | ⟨hh, hs⟩
    · subst hh
      rw [tmap_other B φ h _ s h0, tmap_other B φ h _ s h0, tmap_other B φ h _ s h0, move_same, move_same, move_same]
      exact MonoidalPreadditive.add_tensor _ _ _
    · rw [ih hs, move_other B φ h _ h' hh, move_other B φ h _ h' hh, move_other B φ h _ h' hh]
      exact MonoidalPreadditive.tensor_add _ _ _

theorem tmap_smul (φ : ∀ h, O h ⟶ O' h) (h : E × Bool) (c : k) (a : O h ⟶ O' h)
    (s : List ((E × Bool) ⊕ L)) (hs : One (Sum.inl h) s) : tmap B (Function.update φ h (c • a)) s =
      c • tmap B (Function.update φ h a) s := by
  induction s with
  | nil => exact hs.elim
  | cons h' s ih =>
    show move B (Function.update φ h (c • a)) h' ⊗ₘ tmap B (Function.update φ h (c • a)) s =
      c • (move B (Function.update φ h a) h' ⊗ₘ tmap B (Function.update φ h a) s)
    rcases hs with ⟨hh, h0⟩ | ⟨hh, hs⟩
    · subst hh
      rw [tmap_other B φ h _ s h0, tmap_other B φ h _ s h0, move_same, move_same]
      exact smul_tensor' _ _ _
    · rw [ih hs, move_other B φ h _ h' hh, move_other B φ h _ h' hh]
      exact tensor_smul' _ _ _

end lin

/-! ### The action on all vertices -/

variable (k) (star : V → List ((E × Bool) ⊕ L))

/-- the action of arbitrary morphisms at the half-edges -/
noncomputable def vact (φ : ∀ h, O h ⟶ O' h) :
    (⨂[k] v : V, (𝟙_ C ⟶ Tens B O (star v))) →ₗ[k] (⨂[k] v : V, (𝟙_ C ⟶ Tens B O' (star v))) :=
  PiTensorProduct.map (fun v => Linear.rightComp k (𝟙_ C) (tmap B φ (star v)))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem vact_id : vact k B star (fun h => 𝟙 (O h)) = LinearMap.id := by
  unfold vact
  rw [← PiTensorProduct.map_id]
  congr 1
  funext v
  ext x
  show x ≫ tmap B (fun h => 𝟙 (O h)) (star v) = x
  rw [tmap_id, Category.comp_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem vact_comp (φ : ∀ h, O h ⟶ O' h) (ψ : ∀ h, O' h ⟶ O'' h) :
    vact k B star (fun h => φ h ≫ ψ h) = vact k B star ψ ∘ₗ vact k B star φ := by
  unfold vact
  rw [← PiTensorProduct.map_comp]
  congr 1
  funext v
  ext x
  show x ≫ tmap B (fun h => φ h ≫ ψ h) (star v) = (x ≫ tmap B φ (star v)) ≫ tmap B ψ (star v)
  rw [tmap_comp, Category.assoc]

theorem once_split [Fintype V] {star : V → List ((E × Bool) ⊕ L)} (hs : Once star) (h : E × Bool) :
    ∃ v₀, One (Sum.inl h) (star v₀) ∧ ∀ v ≠ v₀, Sum.inl h ∉ star v := by
  classical
  have h1 := hs h
  obtain ⟨v₀, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at h1
  refine ⟨v₀, one_of_count _ _ _ (by omega), fun v hv hx => ?_⟩
  have h4 := Finset.single_le_sum (f := fun v => (star v).countP (fun x => x = Sum.inl h)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩)
  have h3 : (star v).countP (fun x => x = Sum.inl h) = 0 := by
    have h5 : (star v).countP (fun x => x = Sum.inl h) ≤
        ∑ v ∈ Finset.univ.erase v₀, (star v).countP (fun x => x = Sum.inl h) := h4
    omega
  exact List.countP_eq_zero.1 h3 _ hx (by simp)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- the family of vertex maps after a change at one half-edge -/
theorem family_update [DecidableEq V] [DecidableEq (E × Bool)] (φ : ∀ h, O h ⟶ O' h) (h : E × Bool) (a₀ a : O h ⟶ O' h)
    (v₀ : V) (hv : ∀ v ≠ v₀, Sum.inl h ∉ star v) :
    (fun v => Linear.rightComp k (𝟙_ C) (tmap B (Function.update φ h a) (star v))) =
    Function.update (fun v => Linear.rightComp k (𝟙_ C) (tmap B (Function.update φ h a₀) (star v))) v₀
      (Linear.rightComp k (𝟙_ C) (tmap B (Function.update φ h a) (star v₀))) := by
  funext v
  by_cases h1 : v = v₀
  · subst h1
    rw [Function.update_self]
  · rw [Function.update_of_ne h1, tmap_other B φ h _ _ (hv v h1), tmap_other B φ h _ _ (hv v h1)]

omit [MonoidalLinear k C] in
theorem vact_add [Fintype V] [DecidableEq (E × Bool)] (hs : Once star) (φ : ∀ h, O h ⟶ O' h) (h : E × Bool)
    (a a' : O h ⟶ O' h) : vact k B star (Function.update φ h (a + a')) =
      vact k B star (Function.update φ h a) + vact k B star (Function.update φ h a') := by
  classical
  obtain ⟨v₀, h1, h2⟩ := once_split hs h
  unfold vact
  rw [family_update k B star φ h a (a + a') v₀ h2, family_update k B star φ h a a' v₀ h2, tmap_add B φ h a a' _ h1]
  have e : Linear.rightComp k (𝟙_ C) (tmap B (Function.update φ h a) (star v₀) + tmap B (Function.update φ h a') (star v₀)) =
      Linear.rightComp k (𝟙_ C) (tmap B (Function.update φ h a) (star v₀)) +
      Linear.rightComp k (𝟙_ C) (tmap B (Function.update φ h a') (star v₀)) := by
    ext x
    exact Preadditive.comp_add _ _ _ _ _ _
  rw [e, PiTensorProduct.map_update_add, Function.update_eq_self]

theorem vact_smul [Fintype V] [DecidableEq (E × Bool)] (hs : Once star) (φ : ∀ h, O h ⟶ O' h) (h : E × Bool)
    (c : k) (a : O h ⟶ O' h) : vact k B star (Function.update φ h (c • a)) =
      c • vact k B star (Function.update φ h a) := by
  classical
  obtain ⟨v₀, h1, h2⟩ := once_split hs h
  unfold vact
  rw [family_update k B star φ h a (c • a) v₀ h2, tmap_smul B φ h c a _ h1]
  have e : Linear.rightComp k (𝟙_ C) (c • tmap B (Function.update φ h a) (star v₀)) =
      c • Linear.rightComp k (𝟙_ C) (tmap B (Function.update φ h a) (star v₀)) := by
    ext x
    exact Linear.comp_smul _ _ _ _ _ _
  rw [e, PiTensorProduct.map_update_smul, Function.update_eq_self]

/-! ### Morphisms on the edges -/

variable [RightRigidCategory C]
variable {X X' X'' Y Y' Y'' : E → C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem act_eq (f : ∀ e, X' e ⟶ X e) (g : ∀ e, Y e ⟶ Y' e) : act k B star f g = vact k B star (slide f g) := rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem act_id (m : Cut k B star X Y) : act k B star (fun e => 𝟙 (X e)) (fun e => 𝟙 (Y e)) m = m := by
  have e : slide (fun e => 𝟙 (X e)) (fun e => 𝟙 (Y e)) = fun h => 𝟙 (ends X Y h) := by
    funext h
    rcases h with ⟨e, _ | _⟩
    · exact rightAdjointMate_id
    · rfl
  rw [act_eq, e, vact_id]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem act_act (f : ∀ e, X' e ⟶ X e) (g : ∀ e, Y e ⟶ Y' e) (f' : ∀ e, X'' e ⟶ X' e) (g' : ∀ e, Y' e ⟶ Y'' e)
    (m : Cut k B star X Y) :
    act k B star f' g' (act k B star f g m) = act k B star (fun e => f' e ≫ f e) (fun e => g e ≫ g' e) m := by
  have e : slide (fun e => f' e ≫ f e) (fun e => g e ≫ g' e) = fun h => slide f g h ≫ slide f' g' h := by
    funext h
    rcases h with ⟨e, _ | _⟩
    · exact comp_rightAdjointMate
    · rfl
  rw [act_eq k B star (fun e => f' e ≫ f e), e, vact_comp]
  rfl

omit [Preadditive C] [MonoidalPreadditive C] in
theorem slide_g [DecidableEq E] (f : ∀ e, X' e ⟶ X e) (g : ∀ e, Y e ⟶ Y' e) (e : E) (a : Y e ⟶ Y' e) :
    slide f (Function.update g e a) = (open Classical in Function.update (slide f g) (e, true) a) := by
  classical
  funext h
  rcases h with ⟨e', _ | _⟩
  · refine Eq.trans ?_ (Eq.symm (Function.update_of_ne (by simp) _ _))
    rfl
  · by_cases h1 : e' = e
    · subst h1
      refine Eq.trans ?_ (Eq.symm (Function.update_self _ _ _))
      exact Function.update_self _ _ _
    · have h2 : ((e', true) : E × Bool) ≠ (e, true) := fun h3 => h1 (congrArg Prod.fst h3)
      refine Eq.trans ?_ (Eq.symm (Function.update_of_ne h2 _ _))
      exact Function.update_of_ne h1 _ _

omit [Preadditive C] [MonoidalPreadditive C] in
theorem slide_f [DecidableEq E] (f : ∀ e, X' e ⟶ X e) (g : ∀ e, Y e ⟶ Y' e) (e : E) (a : X' e ⟶ X e) :
    slide (Function.update f e a) g = (open Classical in Function.update (slide f g) (e, false) (aᘁ)) := by
  classical
  funext h
  rcases h with ⟨e', _ | _⟩
  · by_cases h1 : e' = e
    · subst h1
      refine Eq.trans ?_ (Eq.symm (Function.update_self _ _ _))
      exact congrArg rightAdjointMate (Function.update_self _ _ _)
    · have h2 : ((e', false) : E × Bool) ≠ (e, false) := fun h3 => h1 (congrArg Prod.fst h3)
      refine Eq.trans ?_ (Eq.symm (Function.update_of_ne h2 _ _))
      exact congrArg rightAdjointMate (Function.update_of_ne h1 _ _)
  · refine Eq.trans ?_ (Eq.symm (Function.update_of_ne (by simp) _ _))
    rfl

/-- the action at the starts is multilinear -/
noncomputable def cov [Fintype V] (hs : Once star) (f : ∀ e, X' e ⟶ X e) :
    MultilinearMap k (fun e => Y e ⟶ Y' e) (Cut k B star X Y →ₗ[k] Cut k B star X' Y') where
  toFun g := act k B star f g
  map_update_add' g e a a' := by
    simp only [act_eq, slide_g]
    exact vact_add k B star hs _ _ _ _
  map_update_smul' g e c a := by
    simp only [act_eq, slide_g]
    exact vact_smul k B star hs _ _ _ _

/-- the action at the ends is multilinear -/
noncomputable def con [Fintype V] (hs : Once star) (g : ∀ e, Y e ⟶ Y' e) :
    MultilinearMap k (fun e => X' e ⟶ X e) (Cut k B star X Y →ₗ[k] Cut k B star X' Y') where
  toFun f := act k B star f g
  map_update_add' f e a a' := by
    simp only [act_eq, slide_f, mate_add]
    exact vact_add k B star hs _ _ _ _
  map_update_smul' f e c a := by
    simp only [act_eq, slide_f, mate_smul]
    exact vact_smul k B star hs _ _ _ _

end one

/-! ### The basis -/

theorem dbasis {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {η : ι → Type*} (b : ∀ i, Module.Basis (η i) R (M i)) (i : ι) (j : η i) :
    DFinsupp.basis b ⟨i, j⟩ = DFinsupp.single i (b i j) := by
  classical
  rw [Module.Basis.apply_eq_iff]
  show (sigmaFinsuppLequivDFinsupp R).symm
    (DFinsupp.mapRange.linearEquiv (fun i => (b i).repr) (DFinsupp.single i (b i j))) = _
  rw [LinearEquiv.symm_apply_eq]
  have e1 : DFinsupp.mapRange.linearEquiv (fun i => (b i).repr) (DFinsupp.single i (b i j)) =
      DFinsupp.single i ((b i).repr (b i j)) :=
    DFinsupp.mapRange_single (hf := fun i => map_zero (b i).repr)
  rw [e1, Module.Basis.repr_self]
  exact (sigmaFinsuppEquivDFinsupp_single ⟨i, j⟩ 1).symm

section two

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] {I : Type} (S : I → C)
  {V E L : Type} (star : V → List ((E × Bool) ⊕ L)) (B : L → C)

/-- the direct sum over the simple labellings -/
abbrev D : Type (max v w) := ⨁ x : E → I, Cut k B star (fun e => S (x e)) (fun e => S (x e))

open Classical in
/-- the inclusion of one simple labelling -/
noncomputable def inc (x : E → I) : Cut k B star (fun e => S (x e)) (fun e => S (x e)) →ₗ[k] D k S star B :=
  DirectSum.lof k (E → I) (fun x => Cut k B star (fun e => S (x e)) (fun e => S (x e))) x

open Classical in
/-- maps out of the sum over the simple labellings -/
noncomputable def outD {N : Type*} [AddCommGroup N] [Module k N]
    (F : ∀ x : E → I, Cut k B star (fun e => S (x e)) (fun e => S (x e)) →ₗ[k] N) : D k S star B →ₗ[k] N :=
  DirectSum.toModule k (E → I) N F

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem outD_inc {N : Type*} [AddCommGroup N] [Module k N]
    (F : ∀ x : E → I, Cut k B star (fun e => S (x e)) (fun e => S (x e)) →ₗ[k] N) (x : E → I)
    (m : Cut k B star (fun e => S (x e)) (fun e => S (x e))) : outD k S star B F (inc k S star B x m) = F x m := by
  classical
  exact DirectSum.toModule_lof k (M := fun x : E → I => Cut k B star (fun e => S (x e)) (fun e => S (x e))) x m

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem extD {N : Type*} [AddCommGroup N] [Module k N] (F G : D k S star B →ₗ[k] N)
    (h : ∀ x m, F (inc k S star B x m) = G (inc k S star B x m)) : F = G := by
  classical
  exact DirectSum.linearMap_ext k (fun x => LinearMap.ext (h x))

open Classical in
/-- maps out of the sum over all labellings -/
noncomputable def outG {N : Type*} [AddCommGroup N] [Module k N] (F : ∀ X : E → C, Cut k B star X X →ₗ[k] N) :
    (⨁ X : E → C, Cut k B star X X) →ₗ[k] N :=
  DirectSum.toModule k (E → C) N F

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem outG_graph {N : Type*} [AddCommGroup N] [Module k N] (F : ∀ X : E → C, Cut k B star X X →ₗ[k] N) (X : E → C)
    (m : Cut k B star X X) : outG k star B F (graph k B star X m) = F X m := by
  classical
  exact DirectSum.toModule_lof k (M := fun X : E → C => Cut k B star X X) X m

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem extG {N : Type*} [AddCommGroup N] [Module k N] (F G : (⨁ X : E → C, Cut k B star X X) →ₗ[k] N)
    (h : ∀ X m, F (graph k B star X m) = G (graph k B star X m)) : F = G := by
  classical
  exact DirectSum.linearMap_ext k (fun X => LinearMap.ext (h X))

variable [Fintype V] [Fintype E]

theorem key (hS : IsSemisimple k S) (hs : Once star) (x y : E → I) (g : ∀ e, S (x e) ⟶ S (y e))
    (m : Cut k B star (fun e => S (y e)) (fun e => S (x e))) :
    inc k S star B x (act k B star g (fun e => 𝟙 (S (x e))) m) =
      inc k S star B y (act k B star (fun e => 𝟙 (S (y e))) g m) := by
  by_cases hxy : x = y
  · subst hxy
    choose c hc using fun e => hS.2.1 (x e) (g e)
    have e : g = fun e => c e • 𝟙 (S (x e)) := funext hc
    have h1 := (con k B star hs (X := fun e => S (x e)) (X' := fun e => S (x e)) (fun e => 𝟙 (S (x e)))).map_smul_univ c
      (fun e => 𝟙 (S (x e)))
    have h2 := (cov k B star hs (Y := fun e => S (x e)) (Y' := fun e => S (x e)) (fun e => 𝟙 (S (x e)))).map_smul_univ c
      (fun e => 𝟙 (S (x e)))
    rw [e]
    exact congrArg _ (LinearMap.congr_fun (h1.trans h2.symm) m)
  · obtain ⟨e, he⟩ := Function.ne_iff.1 hxy
    have h0 := hS.1 _ _ he (g e)
    have h1 := (con k B star hs (Y := fun e => S (x e)) (Y' := fun e => S (x e)) (X := fun e => S (y e))
      (fun e => 𝟙 (S (x e)))).map_coord_zero (m := g) e h0
    have h2 := (cov k B star hs (X := fun e => S (y e)) (X' := fun e => S (y e)) (Y := fun e => S (x e))
      (fun e => 𝟙 (S (y e)))).map_coord_zero (m := g) e h0
    have h3 : act k B star g (fun e => 𝟙 (S (x e))) m = 0 := LinearMap.congr_fun h1 m
    have h4 : act k B star (fun e => 𝟙 (S (y e))) g m = 0 := LinearMap.congr_fun h2 m
    rw [h3, h4, map_zero, map_zero]

set_option maxHeartbeats 2000000 in
theorem basis_exists (hS : IsSemisimple k S) (hs : Once star) : ∃ Φ : D k S star B ≃ₗ[k] Skein k B star,
    ∀ x m, Φ (inc k S star B x m) = (relations k B star).mkQ (graph k B star (fun e => S (x e)) m) := by
  classical
  choose n x i p hip using hS.2.2
  -- the pieces of a family of objects
  let A : (E → C) → Type := fun X => ∀ e, Fin (n (X e))
  let xx : ∀ X : E → C, A X → E → I := fun X a e => x (X e) (a e)
  let ii : ∀ (X : E → C) (a : A X) (e : E), S (xx X a e) ⟶ X e := fun X a e => i (X e) (a e)
  let pp : ∀ (X : E → C) (a : A X) (e : E), X e ⟶ S (xx X a e) := fun X a e => p (X e) (a e)
  have expcov : ∀ (X X' Y Y' Z : E → C) (f : ∀ e, X' e ⟶ X e) (q : ∀ e, Y e ⟶ Z e) (u : ∀ e, Z e ⟶ Y' e)
      (m : Cut k B star X Y), ∑ a : A Z, act k B star f (fun e => (q e ≫ pp Z a e) ≫ (ii Z a e ≫ u e)) m =
        act k B star f (fun e => q e ≫ u e) m := by
    intro X X' Y Y' Z f q u m
    have h := (cov k B star hs (Y := Y) (Y' := Y') f).map_sum
      (fun e (j : Fin (n (Z e))) => (q e ≫ p (Z e) j) ≫ (i (Z e) j ≫ u e))
    have e1 : (fun e => ∑ j : Fin (n (Z e)), (q e ≫ p (Z e) j) ≫ (i (Z e) j ≫ u e)) = fun e => q e ≫ u e := by
      funext e
      have h2 : ∀ j : Fin (n (Z e)), (q e ≫ p (Z e) j) ≫ (i (Z e) j ≫ u e) = q e ≫ (p (Z e) j ≫ i (Z e) j) ≫ u e := by
        intro j
        simp only [Category.assoc]
      rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Preadditive.comp_sum, ← Preadditive.sum_comp, hip, Category.id_comp]
    rw [e1] at h
    have h3 := LinearMap.congr_fun h m
    rw [LinearMap.sum_apply] at h3
    exact h3.symm
  have expcon : ∀ (X X' Y Y' Z : E → C) (q : ∀ e, X' e ⟶ Z e) (u : ∀ e, Z e ⟶ X e) (g : ∀ e, Y e ⟶ Y' e)
      (m : Cut k B star X Y), ∑ a : A Z, act k B star (fun e => (q e ≫ pp Z a e) ≫ (ii Z a e ≫ u e)) g m =
        act k B star (fun e => q e ≫ u e) g m := by
    intro X X' Y Y' Z q u g m
    have h := (con k B star hs (X := X) (X' := X') g).map_sum
      (fun e (j : Fin (n (Z e))) => (q e ≫ p (Z e) j) ≫ (i (Z e) j ≫ u e))
    have e1 : (fun e => ∑ j : Fin (n (Z e)), (q e ≫ p (Z e) j) ≫ (i (Z e) j ≫ u e)) = fun e => q e ≫ u e := by
      funext e
      have h2 : ∀ j : Fin (n (Z e)), (q e ≫ p (Z e) j) ≫ (i (Z e) j ≫ u e) = q e ≫ (p (Z e) j ≫ i (Z e) j) ≫ u e := by
        intro j
        simp only [Category.assoc]
      rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Preadditive.comp_sum, ← Preadditive.sum_comp, hip, Category.id_comp]
    rw [e1] at h
    have h3 := LinearMap.congr_fun h m
    rw [LinearMap.sum_apply] at h3
    exact h3.symm
  -- the two maps
  let Φ : D k S star B →ₗ[k] Skein k B star := outD k S star B
    (fun x => (relations k B star).mkQ ∘ₗ graph k B star (fun e => S (x e)))
  have hΦ : ∀ x m, Φ (inc k S star B x m) = (relations k B star).mkQ (graph k B star (fun e => S (x e)) m) :=
    fun x m => outD_inc k S star B _ x m
  let Ψ₀ : (⨁ X : E → C, Cut k B star X X) →ₗ[k] D k S star B := outG k star B
    (fun X => ∑ a : A X, inc k S star B (xx X a) ∘ₗ act k B star (ii X a) (pp X a))
  have hΨ₀ : ∀ X m, Ψ₀ (graph k B star X m) = ∑ a : A X, inc k S star B (xx X a) (act k B star (ii X a) (pp X a) m) := by
    intro X m
    refine (outG_graph k star B _ X m).trans ?_
    rw [LinearMap.sum_apply]
    rfl
  have hrel : relations k B star ≤ LinearMap.ker Ψ₀ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨X, Y, f, m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΨ₀, hΨ₀, sub_eq_zero]
    have e1 : ∀ a : A X, inc k S star B (xx X a) (act k B star (ii X a) (pp X a) (act k B star f (fun e => 𝟙 (X e)) m)) =
        ∑ b : A Y, inc k S star B (xx X a) (act k B star (fun e => (ii X a e ≫ f e) ≫ pp Y b e)
          (fun e => 𝟙 (S (xx X a e))) (act k B star (ii Y b) (pp X a) m)) := by
      intro a
      rw [← map_sum, act_act]
      congr 1
      have h := expcon Y (fun e => S (xx X a e)) X (fun e => S (xx X a e)) Y (fun e => ii X a e ≫ f e) (fun e => 𝟙 (Y e))
        (pp X a) m
      simp only [Category.comp_id] at h
      simp only [Category.id_comp]
      rw [← h]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [act_act]
      simp only [Category.comp_id]
    have e2 : ∀ b : A Y, inc k S star B (xx Y b) (act k B star (ii Y b) (pp Y b) (act k B star (fun e => 𝟙 (Y e)) f m)) =
        ∑ a : A X, inc k S star B (xx Y b) (act k B star (fun e => 𝟙 (S (xx Y b e)))
          (fun e => (ii X a e ≫ f e) ≫ pp Y b e) (act k B star (ii Y b) (pp X a) m)) := by
      intro b
      rw [← map_sum, act_act]
      congr 1
      have h := expcov Y (fun e => S (xx Y b e)) X (fun e => S (xx Y b e)) X (ii Y b) (fun e => 𝟙 (X e))
        (fun e => f e ≫ pp Y b e) m
      simp only [Category.id_comp] at h
      simp only [Category.comp_id]
      rw [← h]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [act_act]
      simp only [Category.id_comp, Category.assoc]
    rw [Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_congr rfl (fun b _ => e2 b), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => key k S star B hS hs _ _ _ _))
  let Ψ : Skein k B star →ₗ[k] D k S star B := (relations k B star).liftQ Ψ₀ hrel
  have hΨ : ∀ r, Ψ ((relations k B star).mkQ r) = Ψ₀ r := fun r => Submodule.liftQ_apply _ _ _
  have hΨΦ : Ψ ∘ₗ Φ = LinearMap.id := by
    refine extD k S star B _ _ (fun x m => ?_)
    show Ψ (Φ (inc k S star B x m)) = inc k S star B x m
    rw [hΦ, hΨ, hΨ₀]
    have e1 : ∀ a : A (fun e => S (x e)), inc k S star B (xx (fun e => S (x e)) a)
        (act k B star (ii (fun e => S (x e)) a) (pp (fun e => S (x e)) a) m) =
        inc k S star B x (act k B star (fun e => 𝟙 (S (x e)))
          (fun e => pp (fun e => S (x e)) a e ≫ ii (fun e => S (x e)) a e) m) := by
      intro a
      have h := key k S star B hS hs _ x (ii (fun e => S (x e)) a)
        (act k B star (fun e => 𝟙 (S (x e))) (pp (fun e => S (x e)) a) m)
      rw [act_act, act_act] at h
      simp only [Category.comp_id] at h
      exact h
    rw [Finset.sum_congr rfl (fun a _ => e1 a), ← map_sum]
    have h := expcov (fun e => S (x e)) (fun e => S (x e)) (fun e => S (x e)) (fun e => S (x e)) (fun e => S (x e))
      (fun e => 𝟙 (S (x e))) (fun e => 𝟙 (S (x e))) (fun e => 𝟙 (S (x e))) m
    simp only [Category.id_comp, Category.comp_id] at h
    rw [h, act_id]
  have hΦΨ : Φ ∘ₗ Ψ = LinearMap.id := by
    refine Submodule.linearMap_qext _ (extG k star B _ _ (fun X m => ?_))
    show Φ (Ψ ((relations k B star).mkQ (graph k B star X m))) = (relations k B star).mkQ (graph k B star X m)
    rw [hΨ, hΨ₀, map_sum]
    have e1 : ∀ a : A X, Φ (inc k S star B (xx X a) (act k B star (ii X a) (pp X a) m)) =
        (relations k B star).mkQ (graph k B star X (act k B star (fun e => 𝟙 (X e)) (fun e => pp X a e ≫ ii X a e) m)) := by
      intro a
      rw [hΦ]
      have h : graph k B star (fun e => S (xx X a e)) (act k B star (ii X a) (fun e => 𝟙 (S (xx X a e)))
            (act k B star (fun e => 𝟙 (X e)) (pp X a) m)) -
          graph k B star X (act k B star (fun e => 𝟙 (X e)) (ii X a) (act k B star (fun e => 𝟙 (X e)) (pp X a) m)) ∈
          relations k B star := Submodule.subset_span ⟨_, _, ii X a, _, rfl⟩
      rw [act_act, act_act] at h
      simp only [Category.comp_id] at h
      exact (Submodule.Quotient.eq _).2 h
    rw [Finset.sum_congr rfl (fun a _ => e1 a), ← map_sum, ← map_sum]
    have h := expcov X X X X X (fun e => 𝟙 (X e)) (fun e => 𝟙 (X e)) (fun e => 𝟙 (X e)) m
    simp only [Category.id_comp, Category.comp_id] at h
    rw [h, act_id]
  exact ⟨LinearEquiv.ofLinearMap Φ Ψ hΦΨ hΨΦ, hΦ⟩

end two

end OMA.P142456

theorem OMA.P142456.inc_basis {k : Type*} [Field k] {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    {η : ι → Type*} (b : ∀ i, Module.Basis (η i) k (M i)) :
    ∃ β : Module.Basis (Σ i, η i) k (DirectSum ι M), ∀ i j,
      β ⟨i, j⟩ = (open Classical in DirectSum.lof k ι M i (b i j)) := by
  classical
  refine ⟨DFinsupp.basis b, fun i j => ?_⟩
  exact OMA.P142456.dbasis b i j

theorem OMA.solution : type_of% @OMA.S_mo_142456.main := by
  intro k _ C _ _ _ _ _ _ _ I S hS V E L _ _ star hs B J b
  obtain ⟨Φ, hΦ⟩ := OMA.P142456.basis_exists k S star B hS hs
  obtain ⟨β₀, hβ⟩ := OMA.P142456.inc_basis (fun x => Basis.piTensorProduct (b x))
  refine ⟨β₀.map Φ, fun x j => ?_⟩
  rw [Module.Basis.map_apply, ← hΦ, hβ, Basis.piTensorProduct_apply (b x) j]
  rfl
