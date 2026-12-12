import OMAStatements.S_mo_186597
import Mathlib.Tactic.Tauto

open OMA.S_mo_186597

namespace GermProof

variable {X : Type} {i : Set X → Set X}

lemma mono (h : ∀ S T, i (S ∩ T) = i S ∩ i T)
    {S T : Set X} (e : S ⊆ T) : i S ⊆ i T := by
  have a := h S T
  rw [Set.inter_eq_self_of_subset_left e] at a
  intro x hx
  exact (show x ∈ i S ∩ i T from a ▸ hx).2

lemma formula (h : IsLTOperator i) (S : Set X) : i S = S ∪ i ∅ := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    by_cases e : x ∈ S
    · exact Or.inl e
    right
    have a : x ∈ i (S ∩ Sᶜ) := by
      rw [h.2.2]
      exact ⟨hx, h.1 _ e⟩
    have z : S ∩ Sᶜ = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h.2 h.1
    rwa [z] at a
  · rintro (hx | hx)
    · exact h.1 _ hx
    · exact mono h.2.2 (Set.empty_subset S) hx

def nucleus (B : Set X) : {j : Set X → Set X // IsLTOperator j} :=
  ⟨fun S => S ∪ B, fun _ _ h => Or.inl h, by
    intro S
    simp [Set.union_assoc], by
    intro S T
    exact Set.inter_union_distrib_right _ _ _⟩

def opens (j : {i : Set X → Set X // IsInteriorOp i}) :
    {O : Set (Set X) // IsTopology O} := by
  refine ⟨{S | j.val S = S}, j.property.2.2.1, ?_, ?_⟩
  · intro U V (hu : j.val U = U) (hv : j.val V = V)
    change j.val (U ∩ V) = U ∩ V
    rw [j.property.2.2.2, hu, hv]
  · intro F hf
    apply Set.Subset.antisymm (j.property.1 _)
    rintro x ⟨U, hu, hx⟩
    have a : j.val U = U := hf U hu
    exact mono j.property.2.2.2 (S := U) (T := {x | ∃ V ∈ F, x ∈ V}) (fun y hy => ⟨U, hu, hy⟩) (a.symm ▸ hx)

def inside (O : Set (Set X)) (S : Set X) : Set X :=
  {x | ∃ U ∈ O, U ⊆ S ∧ x ∈ U}

lemma isOpenInside {O : Set (Set X)} (h : IsTopology O) (S : Set X) :
    inside O S ∈ O := by
  have a := h.2.2 {U | U ∈ O ∧ U ⊆ S} (fun _ hu => hu.1)
  simpa only [inside, Set.mem_ofPred_eq, and_assoc] using a

lemma fixed {O : Set (Set X)} {S : Set X} (h : S ∈ O) : inside O S = S := by
  apply Set.Subset.antisymm
  · rintro x ⟨U, _, e, hx⟩
    exact e hx
  · exact fun _ hx => ⟨S, h, Set.Subset.rfl, hx⟩

def interiorOf (O : {O : Set (Set X) // IsTopology O}) :
    {i : Set X → Set X // IsInteriorOp i} := by
  refine ⟨inside O.val, ?_, fun S => fixed (isOpenInside O.property S),
    fixed O.property.1, ?_⟩
  · rintro S x ⟨U, _, e, hx⟩
    exact e hx
  · intro S T
    apply Set.Subset.antisymm
    · rintro x ⟨U, hu, e, hx⟩
      exact ⟨⟨U, hu, fun _ hy => (e hy).1, hx⟩, ⟨U, hu, fun _ hy => (e hy).2, hx⟩⟩
    · rintro x ⟨⟨U, hu, e, hx⟩, ⟨V, hv, d, hy⟩⟩
      exact ⟨U ∩ V, O.property.2.1 U V hu hv, fun _ hz => ⟨e hz.1, d hz.2⟩, hx, hy⟩

lemma sier (a : X) : IsInteriorOp (sierpinskiInt a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro S x (h | ⟨rfl, h⟩)
    · exact h x
    · exact h
  · intro S
    apply Set.ext
    intro x
    simp only [sierpinskiInt, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact h x
      · simpa using h
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl fun _ => Or.inl h
      · exact Or.inr ⟨rfl, Or.inr ⟨trivial, h⟩⟩
  · apply Set.ext
    intro x
    simp [sierpinskiInt]
  · intro S T
    apply Set.ext
    intro x
    simp only [sierpinskiInt, Set.mem_ofPred_eq, Set.mem_inter_iff, forall_and]
    constructor
    · tauto
    · rintro ⟨(h | h), (k | k)⟩
      · exact Or.inl ⟨h, k⟩
      · exact Or.inr ⟨k.1, h a, k.2⟩
      · exact Or.inr ⟨h.1, h.2, k a⟩
      · exact Or.inr ⟨h.1, h.2, k.2⟩

lemma products (h : IsInteriorOp i) (F G : X → Type) (x : X) :
    Nonempty (GermCarrier i h (fun y => F y × G y) x ≃
      GermCarrier i h F x × GermCarrier i h G x) := by
  let split : GermCarrier i h (fun y => F y × G y) x →
      GermCarrier i h F x × GermCarrier i h G x :=
    fun p => (germMap h (fun _ => Prod.fst) x p, germMap h (fun _ => Prod.snd) x p)
  refine ⟨Equiv.ofBijective split ⟨?_, ?_⟩⟩
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro u v e
    have e₁ := Quotient.exact (congrArg Prod.fst e)
    have e₂ := Quotient.exact (congrArg Prod.snd e)
    obtain ⟨U, hu, xu, up, uq, eu⟩ := e₁
    obtain ⟨V, hv, xv, vp, vq, ev⟩ := e₂
    apply Quotient.sound
    refine ⟨U ∩ V, ?_, ⟨xu, xv⟩, fun _ hy => up hy.1, fun _ hy => uq hy.1,
      fun y hy => Prod.ext (eu y hy.1) (ev y hy.2)⟩
    rw [h.2.2.2, hu, hv]
  · rintro ⟨p, q⟩
    refine Quotient.inductionOn₂ p q ?_
    intro u v
    have ho : i (u.1.1 ∩ v.1.1) = u.1.1 ∩ v.1.1 := by
      rw [h.2.2.2, u.1.2.1, v.1.2.1]
    have hx : x ∈ u.1.1 ∩ v.1.1 := ⟨u.1.2.2, v.1.2.2⟩
    refine ⟨Quotient.mk (germSetoid i h (fun y => F y × G y) x)
      ⟨⟨_, ho, hx⟩, fun y hy => (u.2 y hy.1, v.2 y hy.2)⟩, Prod.ext ?_ ?_⟩
    · exact Quotient.sound ⟨_, ho, hx, fun _ hy => hy, fun _ hy => hy.1, fun _ _ => rfl⟩
    · exact Quotient.sound ⟨_, ho, hx, fun _ hy => hy, fun _ hy => hy.2, fun _ _ => rfl⟩

end GermProof

open GermProof

theorem OMA.solution : type_of% @OMA.S_mo_186597.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨⟨⟨fun j => j.val ∅, nucleus, ?_, ?_⟩⟩, ?_⟩
    · intro j
      exact Subtype.ext (funext fun S => (formula j.property S).symm)
    · intro B
      exact Set.empty_union B
    · intro j h
      refine ⟨formula h, fun S T => ?_⟩
      rw [formula h (S ∪ T), formula h S, formula h T]
      apply Set.ext
      intro x
      simp only [Set.mem_union]
      tauto
  · intro X
    refine ⟨⟨opens, interiorOf, ?_, ?_⟩⟩
    · intro j
      apply Subtype.ext
      funext S
      change inside (opens j).val S = j.val S
      apply Set.Subset.antisymm
      · rintro x ⟨U, (hu : j.val U = U), e, hx⟩
        exact mono j.property.2.2.2 e (hu.symm ▸ hx)
      · exact fun _ hx => ⟨j.val S, j.property.2.1 S, j.property.1 S, hx⟩
    · intro O
      apply Subtype.ext
      apply Set.ext
      intro S
      change inside O.val S = S ↔ S ∈ O.val
      exact ⟨fun e => e ▸ isOpenInside O.property S, fixed⟩
  · intro X a b hab
    refine ⟨sier a, ?_, ?_⟩
    · refine ⟨{a}, {a}ᶜ, fun e => ?_⟩
      have hb : b ∈ sierpinskiInt a ({a} ∪ {a}ᶜ) :=
        Or.inl fun y => Classical.em (y ∈ ({a} : Set X))
      rw [e] at hb
      rcases hb with (h | h) | (h | h)
      · exact hab (Eq.symm (h b))
      · exact hab h.1.symm
      · exact h a rfl
      · exact hab h.1.symm
    · intro A
      by_cases hb : b ∈ A
      · refine ⟨{b}, fun e => ?_⟩
        have m : b ∈ sierpinskiInt a {b} := e.symm ▸ (show b ∈ ({b} : Set X) ∩ A from ⟨rfl, hb⟩)
        exact m.elim (fun h => hab (h a)) (fun h => hab h.1.symm)
      · refine ⟨Set.univ, fun e => ?_⟩
        rw [(sier a).2.2.1, Set.univ_inter] at e
        exact hb (e ▸ Set.mem_univ b)
  · intro X i h
    refine ⟨?_, ?_, products h, ?_⟩
    · intro F x g
      refine Quotient.inductionOn g ?_
      intro p
      exact ⟨rfl, rfl, rfl⟩
    · intro x
      refine ⟨⟨fun _ => (), fun _ => Quotient.mk (germSetoid i h (fun _ => Unit) x)
        ⟨⟨Set.univ, h.2.2.1, Set.mem_univ x⟩, fun _ _ => ()⟩, ?_, fun _ => rfl⟩⟩
      intro g
      refine Quotient.inductionOn g ?_
      intro p
      exact Quotient.sound ⟨p.1.1, p.1.2.1, p.1.2.2, fun _ _ => trivial,
        fun _ hy => hy, fun _ _ => rfl⟩
    · intro S
      apply Set.ext
      intro x
      constructor
      · rintro ⟨g⟩
        refine Quotient.inductionOn g ?_
        intro p
        have e : p.1.1 ⊆ S := fun y hy => (p.2 y hy).down
        apply mono h.2.2.2 e
        rw [p.1.2.1]
        exact p.1.2.2
      · intro hx
        exact ⟨Quotient.mk (germSetoid i h (fun y => PLift (y ∈ S)) x)
          ⟨⟨i S, h.2.1 S, hx⟩, fun _ hy => ⟨h.1 S hy⟩⟩⟩
