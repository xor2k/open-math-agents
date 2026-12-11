import OMAStatements.S_mo_261651

namespace DiamondCounterexample
open CategoryTheory CategoryTheory.Limits OMA.S_mo_261651

private def D := Bool × Bool

private noncomputable instance : Lattice D := inferInstanceAs (Lattice (Bool × Bool))
private instance : BoundedOrder D := inferInstanceAs (BoundedOrder (Bool × Bool))
private instance : DecidableLE D := inferInstanceAs (DecidableLE (Bool × Bool))
private instance : DecidableEq D := inferInstanceAs (DecidableEq (Bool × Bool))
private instance : Fintype D := inferInstanceAs (Fintype (Bool × Bool))

private def a : D := (true, false)
private def b : D := (false, true)

/-- The source forgets the first coordinate everywhere. The target forgets it on the bottom row. -/
private def collapse (source : Bool) (x : D) : D :=
  (x.1 && (!source && x.2), x.2)

private def cof (source : Bool) (x y : D) : Prop :=
  if source then x.1 = y.1 else ¬ (x = ⊥ ∧ y = a)

private instance (s : Bool) (x y : D) : Decidable (cof s x y) := by
  unfold cof
  infer_instance

private def W (s : Bool) : MorphismProperty D :=
  fun x y _ => collapse s x = collapse s y

private def C (s : Bool) : MorphismProperty D :=
  fun x y _ => cof s x y

private theorem cof_refl : ∀ (s : Bool) (x : D), cof s x x := by decide

private theorem cof_trans : ∀ (s : Bool) (x y z : D),
    x ≤ y → y ≤ z → cof s x y → cof s y z → cof s x z := by decide

private theorem lift_le : ∀ (s : Bool) (x y u v : D),
    x ≤ y → u ≤ v → cof s x y → collapse s u = collapse s v →
    x ≤ u → y ≤ v → y ≤ u := by decide

private theorem triv_cof_eq : ∀ (s : Bool) (x y : D),
    x ≤ y → cof s x y → collapse s x = collapse s y → x = y := by decide

private theorem factor_le : ∀ (s : Bool) (x y : D), x ≤ y →
    ∃ z : D, x ≤ z ∧ z ≤ y ∧ cof s x z ∧ collapse s z = collapse s y := by decide

private theorem retract_stable (P : MorphismProperty D) : P.IsStableUnderRetracts where
  of_retract {x y u v f g} h hg := by
    have hx : x = u := le_antisymm (leOfHom h.i.left) (leOfHom h.r.left)
    have hy : y = v := le_antisymm (leOfHom h.i.right) (leOfHom h.r.right)
    subst u
    subst v
    exact (Subsingleton.elim g f) ▸ hg

private def model (s : Bool) : ModelCategoryData D where
  weakEquiv := W s
  cofib := C s
  fib := ⊤
  hasFiniteLimits := inferInstance
  hasFiniteColimits := inferInstance
  weakEquiv_mul := {
    id_mem := fun _ => rfl
    comp_mem := fun _ _ hf hg => Eq.trans hf hg }
  cofib_mul := {
    id_mem := fun x => cof_refl s x
    comp_mem := fun f g hf hg => cof_trans s _ _ _ (leOfHom f) (leOfHom g) hf hg }
  fib_mul := inferInstance
  twoOutOfThree := {
    comp_mem := fun _ _ hf hg => Eq.trans hf hg
    of_postcomp := fun _ _ hg hfg => Eq.trans hfg (Eq.symm hg)
    of_precomp := fun _ _ hf hfg => Eq.trans (Eq.symm hf) hfg }
  weakEquiv_retract := retract_stable _
  cofib_retract := retract_stable _
  fib_retract := retract_stable _
  llp_cofib_trivFib := by
    intro x y u v i p hi _ hp
    refine ⟨fun {f} {g} _ => ⟨⟨⟨homOfLE ?_, ?_, ?_⟩⟩⟩⟩
    · exact lift_le s x y u v (leOfHom i) (leOfHom p) hi hp (leOfHom f) (leOfHom g)
    · apply Subsingleton.elim
    · apply Subsingleton.elim
  llp_trivCof_fib := by
    intro x y u v i p hi hw _
    have e := triv_cof_eq s x y (leOfHom i) hi hw
    subst y
    refine ⟨fun {f} {_} _ => ⟨⟨⟨f, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩⟩
  factor_cofib_trivFib := by
    intro x y f
    obtain ⟨z, hx, hy, hc, hw⟩ := factor_le s x y (leOfHom f)
    exact ⟨z, homOfLE hx, homOfLE hy, hc, trivial, hw, Subsingleton.elim _ _⟩
  factor_trivCof_fib := by
    intro x y f
    exact ⟨x, 𝟙 x, f, cof_refl s x, rfl, trivial, Category.id_comp f⟩

private theorem pushout_eq_sup {x y z p : D} {f : y ⟶ x} {g : y ⟶ z}
    {l : x ⟶ p} {r : z ⟶ p} (h : IsPushout f g l r) : p = x ⊔ z :=
  le_antisymm
    (leOfHom (h.desc (homOfLE le_sup_left) (homOfLE le_sup_right) (Subsingleton.elim _ _)))
    (sup_le (leOfHom l) (leOfHom r))

private theorem proper_row : ∀ (x y z : D), y ≤ x → y ≤ z →
    cof true y z → collapse true y = collapse true x →
    collapse true z = collapse true (x ⊔ z) := by decide

private theorem left_proper : IsLeftProper (model true) := by
  intro x y z p f g l r hc hw hp
  change collapse true z = collapse true p
  rw [pushout_eq_sup hp]
  exact proper_row x y z (leOfHom f) (leOfHom g) hc hw

private theorem preserves_cof : ∀ (x y : D), cof true x y → cof false x y := by decide

private theorem quillen :
    IsQuillenAdjunction (model true) (model false) (𝟭 D) (𝟭 D) Adjunction.id := by
  constructor
  · intro x y f hf
    exact preserves_cof x y hf
  · intro x y f hc hw
    exact ⟨preserves_cof x y hc, congrArg (collapse false) (triv_cof_eq true x y (leOfHom f) hc hw)⟩

private theorem span_pushout :
    IsPushout (homOfLE (bot_le : (⊥ : D) ≤ a)) (homOfLE (bot_le : (⊥ : D) ≤ b))
      (homOfLE (le_top : a ≤ (⊤ : D))) (homOfLE (le_top : b ≤ (⊤ : D))) := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (Subsingleton.elim _ _) ?_
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _))
  intro s
  have h : a ⊔ b = (⊤ : D) := by decide
  exact homOfLE (h ▸ sup_le (leOfHom s.inl) (leOfHom s.inr))

private theorem replacement_left : ∀ x : D, cof false ⊥ x →
    collapse false x = collapse false a → x = ⊥ := by decide

private theorem replacement_right : ∀ z : D, collapse false z = collapse false b → z = b :=
  by decide

private theorem no_replacement :
    ¬ IsHomotopyPushout (model false)
      (homOfLE (bot_le : (⊥ : D) ≤ a)) (homOfLE (bot_le : (⊥ : D) ≤ b))
      (homOfLE (le_top : a ≤ (⊤ : D))) (homOfLE (le_top : b ≤ (⊤ : D))) := by
  rintro ⟨x, y, z, p, f, g, wx, wy, wz, l, r, cmp, hx, _, _, _, hwx, _, hwz, _, _, hp, _, _, hcmp⟩
  have ex : x = ⊥ := replacement_left x (hx (Preorder.isInitialBot D)) hwx
  have ez : z = b := replacement_right z hwz
  have ep : p = b := by rw [pushout_eq_sup hp, ex, ez, bot_sup_eq]
  have hw : collapse false p = collapse false (⊤ : D) := hcmp
  rw [ep] at hw
  exact (by decide : collapse false b ≠ collapse false (⊤ : D)) hw

end DiamondCounterexample

open CategoryTheory DiamondCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261651.main) := by
  intro h
  exact no_replacement
    (h (model true) (model false) (𝟭 D) (𝟭 D) Adjunction.id left_proper quillen
      _ _ _ _ (by decide : cof true ⊥ b) span_pushout)
