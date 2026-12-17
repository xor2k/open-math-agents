import OMAStatements.S_mse_2728171

namespace OMA.S_mse_2728171.Helper

theorem inv_id' (G : SmallGroupoid) (x : G.Obj) :
    G.inv (G.id x) = G.id x := by
  calc
    G.inv (G.id x) = G.comp (G.inv (G.id x)) (G.id x) := (G.comp_id _).symm
    _ = G.id x := G.inv_comp _

theorem act_inv_act (G : SmallGroupoid) (F : GpdAction G)
    {x y : G.Obj} (g : G.Hom x y) (s : F.stalk x) :
    F.act (G.inv g) (F.act g s) = s := by
  rw [← F.act_comp, G.inv_comp, F.act_id]

theorem act_act_inv (G : SmallGroupoid) (F : GpdAction G)
    {x y : G.Obj} (g : G.Hom x y) (t : F.stalk y) :
    F.act g (F.act (G.inv g) t) = t := by
  rw [← F.act_comp, G.comp_inv, F.act_id]

theorem hom_ext {G : SmallGroupoid} {F₁ F₂ : GpdAction G} (f g : GpdActionHom F₁ F₂)
    (h : f.app = g.app) : f = g := by
  cases f; cases g; cases h; rfl

def ex : SmallGroupoid where
  Obj := Bool
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun h g => xor h g
  inv := fun g => g
  id_comp := fun g => by cases g <;> rfl
  comp_id := fun g => by cases g <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
  inv_comp := fun g => by cases g <;> rfl
  comp_inv := fun g => by cases g <;> rfl

def exC : GpdAction ex where
  stalk := fun _ => Bool
  act := fun g s => xor g s
  act_id := fun _ s => by cases s <;> rfl
  act_comp := fun h g s => by cases h <;> cases g <;> cases s <;> rfl

def exT : GpdAction ex where
  stalk := fun _ => Bool
  act := fun _ s => s
  act_id := fun _ _ => rfl
  act_comp := fun _ _ _ => rfl

end OMA.S_mse_2728171.Helper

open OMA.S_mse_2728171 OMA.S_mse_2728171.Helper in
theorem OMA.solution : type_of% @OMA.S_mse_2728171.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G F x y g
    exact ⟨act_inv_act G F g, act_act_inv G F g⟩
  · intro G x₀ γ hγ
    have loop : ∀ g : G.Hom x₀ x₀, G.comp (G.inv (γ x₀)) (G.comp g (γ x₀)) = g := by
      intro g; rw [hγ, inv_id', G.comp_id, G.id_comp]
    refine ⟨?_, ?_, ?_⟩
    · intro S
      refine ⟨⟨fun _ s => s, ?_⟩, ⟨fun _ s => s, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
      · rintro ⟨⟩ ⟨⟩ g s
        exact congrArg (fun k : G.Hom x₀ x₀ => S.act (x := ()) (y := ()) k s) (loop g)
      · rintro ⟨⟩ ⟨⟩ g s
        exact (congrArg (fun k : G.Hom x₀ x₀ => S.act (x := ()) (y := ()) k s) (loop g)).symm
    · intro F
      refine ⟨⟨fun x s => F.act (γ x) s, ?_⟩, ⟨fun x t => F.act (G.inv (γ x)) t, ?_⟩, ?_, ?_⟩
      · intro x y g s
        have key : ∀ s : F.stalk x₀,
            F.act (γ y) (F.act (G.comp (G.inv (γ y)) (G.comp g (γ x))) s)
              = F.act g (F.act (γ x) s) := by
          intro s
          rw [← F.act_comp, ← F.act_comp, G.comp_assoc, G.comp_inv, G.id_comp]
        exact key s
      · intro x y g s
        have key : ∀ s : F.stalk x,
            F.act (G.inv (γ y)) (F.act g s)
              = F.act (G.comp (G.inv (γ y)) (G.comp g (γ x))) (F.act (G.inv (γ x)) s) := by
          intro s
          rw [← F.act_comp, ← F.act_comp, ← G.comp_assoc, ← G.comp_assoc, G.comp_inv,
            G.comp_id]
        exact key s
      · intro x s; exact act_inv_act G F (γ x) s
      · intro x s; exact act_act_inv G F (γ x) s
    · intro F₁ F₂
      have geq : ∀ (g : GpdActionHom (resAction G x₀ F₁) (resAction G x₀ F₂))
          (k : G.Hom x₀ x₀) (s : F₁.stalk x₀),
          g.app () (F₁.act k s) = F₂.act k (g.app () s) :=
        fun g k s => g.equivar (x := ()) (y := ()) k s
      refine ⟨fun f => ⟨fun _ s => f.app x₀ s, fun g s => f.equivar g s⟩,
        fun g => ⟨fun x t => F₂.act (γ x) (g.app () (F₁.act (G.inv (γ x)) t)), ?_⟩, ?_, ?_⟩
      · intro x y h t
        have e := geq g (G.comp (G.inv (γ y)) (G.comp h (γ x))) (F₁.act (G.inv (γ x)) t)
        rw [← F₁.act_comp, ← G.comp_assoc, ← G.comp_assoc, G.comp_inv, G.comp_id] at e
        have aux : ∀ v : F₂.stalk x₀,
            F₂.act (γ y) (F₂.act (G.comp (G.inv (γ y)) (G.comp h (γ x))) v)
              = F₂.act h (F₂.act (γ x) v) := by
          intro v
          rw [← F₂.act_comp, ← F₂.act_comp, G.comp_assoc, G.comp_inv, G.id_comp]
        have key : F₂.act (γ y) (g.app () (F₁.act (G.inv (γ y)) (F₁.act h t)))
            = F₂.act h (F₂.act (γ x) (g.app () (F₁.act (G.inv (γ x)) t))) := by
          rw [← F₁.act_comp, e]
          exact aux _
        exact key
      · intro f
        apply hom_ext
        funext x t
        have key : F₂.act (γ x) (f.app x₀ (F₁.act (G.inv (γ x)) t)) = f.app x t := by
          rw [← f.equivar, act_act_inv]
        exact key
      · intro g
        apply hom_ext
        funext u t
        cases u
        have key : ∀ t : F₁.stalk x₀,
            F₂.act (γ x₀) (g.app () (F₁.act (G.inv (γ x₀)) t)) = g.app () t := by
          intro t
          rw [hγ, inv_id', F₁.act_id]
          exact F₂.act_id x₀ _
        exact key t
  · intro G x₀ S s₀
    have ac : ∀ (h k : G.Hom x₀ x₀) (s : S.stalk ()),
        S.act (x := ()) (y := ()) (G.comp h k) s =
          S.act (x := ()) (y := ()) h (S.act (x := ()) (y := ()) k s) :=
      fun h k s => S.act_comp (x := ()) (y := ()) (z := ()) h k s
    have ai : ∀ (k : G.Hom x₀ x₀) (s : S.stalk ()),
        S.act (x := ()) (y := ()) (G.inv k) (S.act (x := ()) (y := ()) k s) = s :=
      fun k s => act_inv_act _ S (x := ()) (y := ()) k s
    have ia : ∀ (k : G.Hom x₀ x₀) (s : S.stalk ()),
        S.act (x := ()) (y := ()) k (S.act (x := ()) (y := ()) (G.inv k) s) = s :=
      fun k s => act_act_inv _ S (x := ()) (y := ()) k s
    refine ⟨S.act_id () s₀, ?_, ?_, ?_⟩
    · intro g₁ g₂ h₁ h₂
      rw [ac, h₂, h₁]
    · intro g h
      have := ai g s₀
      rw [h] at this
      exact this
    · intro g₁ g₂
      rw [ac]
      constructor
      · intro h
        rw [h]; exact ai g₂ s₀
      · intro h
        have := congrArg (S.act (x := ()) (y := ()) g₂) h
        rw [ia] at this
        exact this
  · refine ⟨ex, false, true, exC, exT, Bool.false_ne_true, ?_, ?_, ?_, ?_⟩
    · intro a b
      exact ⟨xor a b, by cases a <;> cases b <;> rfl⟩
    · intro g ⟨a, ha⟩
      change xor g a = a at ha
      change g = false
      cases g <;> cases a <;> first | rfl | simp_all
    · exact ⟨false, true, Bool.false_ne_true, fun _ => rfl⟩
    · rintro ⟨φ, ψ, h⟩
      have e := φ.equivar (x := false) (y := false) true false
      have h1 := h false false
      have h2 := h false true
      change φ.app false true = φ.app false false at e
      change ψ.app false (φ.app false true) = true at h2
      rw [e, h1] at h2
      exact Bool.false_ne_true h2
