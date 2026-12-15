import OMAStatements.S_mo_476353

open OMA.S_mo_476353

namespace OMA.RelativeForms

variable {T : TopSpace} (D : DeRhamComplex T) (N : T.X → Prop)

private theorem nearZero (k : Nat) : VanishesNearNbhd T D N k (D.zero k) :=
  ⟨fun _ => True, ⟨T.isOpen_univ, fun _ _ => trivial⟩, D.vanishes_zero k _⟩

private theorem nearAdd (k : Nat) (a b : D.Form k)
    (ha : VanishesNearNbhd T D N k a) (hb : VanishesNearNbhd T D N k b) :
    VanishesNearNbhd T D N k (D.add k a b) := by
  obtain ⟨U, ⟨hu, hnu⟩, h₁⟩ := ha
  obtain ⟨V, ⟨hv, hnv⟩, h₂⟩ := hb
  refine ⟨fun x => U x ∧ V x,
    ⟨T.isOpen_inter U V hu hv, fun x hx => ⟨hnu x hx, hnv x hx⟩⟩, ?_⟩
  exact D.vanishes_add k a b (fun x => U x ∧ V x)
    (D.vanishes_mono k a U _ (fun _ h => h.1) h₁)
    (D.vanishes_mono k b V _ (fun _ h => h.2) h₂)

private theorem nearNeg (k : Nat) (a : D.Form k) (ha : VanishesNearNbhd T D N k a) :
    VanishesNearNbhd T D N k (D.neg k a) := by
  obtain ⟨U, hu, h⟩ := ha
  exact ⟨U, hu, D.vanishes_neg k a U h⟩

private theorem nearD (k : Nat) (a : D.Form k) (ha : VanishesNearNbhd T D N k a) :
    VanishesNearNbhd T D N (k + 1) (D.d k a) := by
  obtain ⟨U, hu, h⟩ := ha
  exact ⟨U, hu, D.vanishes_d k a U hu.1 h⟩

private theorem nearCongr (k : Nat) (a b : D.Form k) (h : GermRel T D N k a b) :
    VanishesNearNbhd T D N k a = VanishesNearNbhd T D N k b := by
  let c := D.add k a (D.neg k b)
  have hc : VanishesNearNbhd T D N k c := h
  have e : D.add k c b = a := by
    unfold c
    rw [D.add_assoc, D.add_comm k (D.neg k b) b, D.add_neg_cancel, D.add_comm, D.zero_add]
  apply propext
  constructor
  · intro ha
    have hs := nearAdd D N k _ _ (nearNeg D N k c hc) ha
    have eq : D.add k (D.neg k c) a = b := by
      calc
        _ = D.add k (D.neg k c) (D.add k c b) := congrArg (D.add k (D.neg k c)) e.symm
        _ = b := by
          rw [← D.add_assoc, D.add_comm k (D.neg k c) c, D.add_neg_cancel, D.zero_add]
    rw [eq] at hs
    exact hs
  · intro hb
    exact e ▸ nearAdd D N k c b hc hb

private theorem exactForms (k : Nat) :
    IsShortExact (Subtype.val : RelForm T D N k → D.Form k)
      (Quot.mk (GermRel T D N k)) (D.zero k) := by
  refine ⟨fun _ _ h => Subtype.ext h, ?_, ?_⟩
  · intro z
    induction z using Quot.ind with
    | _ a => exact ⟨a, rfl⟩
  · intro b
    constructor
    · intro h
      let P : GermForm T D N k → Prop :=
        Quot.lift (VanishesNearNbhd T D N k) (nearCongr D N k)
      have hb : VanishesNearNbhd T D N k b := (congrArg P h).mpr (nearZero D N k)
      exact ⟨⟨b, hb⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact Quot.sound (nearAdd D N k _ _ x.2 (nearNeg D N k _ (nearZero D N k)))

private def germD (m : Nat) : GermForm T D N m → GermForm T D N (m + 1) :=
  Quot.lift (fun a => Quot.mk (GermRel T D N (m + 1)) (D.d m a)) (by
    intro a b h
    apply Quot.sound
    have hd := nearD D N m (D.add m a (D.neg m b)) h
    rw [D.d_add, D.d_neg] at hd
    exact hd)

private def discrete : TopSpace where
  X := Bool
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial

private def exampleComplex : DeRhamComplex discrete where
  Form := fun _ => Bool → Bool
  zero := fun _ _ => false
  add := fun _ f g x => xor (f x) (g x)
  neg := fun _ f => f
  add_assoc := fun _ f g h => funext fun x => Bool.xor_assoc (f x) (g x) (h x)
  add_comm := fun _ f g => funext fun x => Bool.xor_comm (f x) (g x)
  zero_add := fun _ f => funext fun x => Bool.false_xor (f x)
  add_neg_cancel := fun _ f => funext fun x => Bool.xor_self (f x)
  d := fun _ _ _ => false
  d_add := fun _ _ _ => rfl
  d_neg := fun _ _ => rfl
  d_comp := fun _ _ => rfl
  VanishesOn := fun _ f U => ∀ x, U x → f x = false
  vanishes_zero := fun _ _ _ _ => rfl
  vanishes_add := fun _ f g U hf hg x hx => by
    change xor (f x) (g x) = false
    rw [hf x hx, hg x hx]
    rfl
  vanishes_neg := fun _ _ _ hf => hf
  vanishes_mono := fun _ _ _ _ h hf x hx => hf x (h x hx)
  vanishes_d := fun _ _ _ _ _ _ _ => rfl

end OMA.RelativeForms

open OMA.RelativeForms in
theorem OMA.solution : type_of% @OMA.S_mo_476353.main := by
  constructor
  · intro T D N k
    refine ⟨nearZero D N k, nearAdd D N k, nearNeg D N k, nearD D N k, ?_,
      exactForms D N k, germD D N, fun _ _ => rfl, ?_⟩
    · exact ⟨fun m x => ⟨D.d m x.1, nearD D N m x.1 x.2⟩,
        fun _ _ => rfl, fun m x => D.d_comp m x.1⟩
    · intro m z
      induction z using Quot.ind with
      | _ a => exact congrArg (Quot.mk (GermRel T D N (m + 2))) (D.d_comp m a)
  · refine ⟨discrete, exampleComplex, fun b => b = true, ?_, ?_⟩
    · refine ⟨⟨Bool.not, fun b => b = true, ⟨trivial, fun _ hx => hx⟩, ?_⟩, ?_⟩
      · intro x hx
        change Bool.not x = false
        rw [hx]
        rfl
      · intro h
        have hf : true = false := congrFun h false
        cases hf
    · refine ⟨fun _ => true, ?_⟩
      rintro ⟨U, ⟨_, hsub⟩, hv⟩
      have ht : true = false := hv true (hsub true rfl)
      cases ht
