import OMAStatements.S_mo_371292

open OMA.S_mo_371292

theorem OMA.solution : type_of% @OMA.S_mo_371292.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A X _ _ m
    constructor
    · intro h a b hab
      have hfg : m ∘ (fun _ : Unit => a) = m ∘ (fun _ : Unit => b) :=
        funext (fun _ => hab)
      exact congrFun (h Unit (fun _ => a) (fun _ => b) hfg) ()
    · intro hm T _ f g hfg
      exact funext (fun x => hm (congrFun hfg x))
  · intro X _ s
    refine ⟨↥s, inferInstance, Subtype.val, Subtype.val_injective, ?_⟩
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  · intro A B X _ _ _ m n hm hn
    constructor
    · intro hr
      have hex : ∀ a : A, ∃ b : B, n b = m a := by
        intro a
        have ha : m a ∈ Set.range m := ⟨a, rfl⟩
        rw [hr] at ha
        exact ha
      choose f hf using hex
      have hfi : Function.Injective f := by
        intro a b hab
        apply hm
        rw [← hf a, ← hf b, hab]
      have hfs : Function.Surjective f := by
        intro b
        have hb : n b ∈ Set.range n := ⟨b, rfl⟩
        rw [← hr] at hb
        obtain ⟨a, ha⟩ := hb
        exact ⟨a, hn ((hf a).trans ha)⟩
      exact ⟨Equiv.ofBijective f ⟨hfi, hfs⟩, funext hf⟩
    · rintro ⟨e, he⟩
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨e a, congrFun he a⟩
      · rintro ⟨b, rfl⟩
        obtain ⟨a, rfl⟩ := e.surjective b
        exact ⟨a, (congrFun he a).symm⟩
  · let χ (X : Type) [Countable X] : Set X ≃ (X → Bool) :=
      { toFun := fun s x => if x ∈ s then true else false
        invFun := fun f => f ⁻¹' {true}
        left_inv := by
          intro s
          ext x
          change ((if x ∈ s then true else false) ∈ ({true} : Set Bool)) ↔ x ∈ s
          by_cases h : x ∈ s <;> simp [h]
        right_inv := by
          intro f
          funext x
          cases h : f x <;> simp [h] }
    refine ⟨χ, ?_, ?_⟩
    · intro X _ s
      exact ((χ X).left_inv s).symm
    · intro X Y _ _ f s
      rfl
  · intro X _ a b c
    refine ⟨Set.inter_assoc a b c, Set.inter_comm a b, Set.inter_univ a, ?_⟩
    intro S
    ext x
    constructor
    · rintro ⟨ha, hx⟩
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
      exact Set.mem_sUnion.mpr ⟨a ∩ s, ⟨s, hs, rfl⟩, ⟨ha, hxs⟩⟩
    · intro hx
      obtain ⟨t, ⟨s, hs, rfl⟩, ha, hxs⟩ := Set.mem_sUnion.mp hx
      exact ⟨ha, Set.mem_sUnion.mpr ⟨s, hs, hxs⟩⟩
  · intro X Y _ _ f a b S
    refine ⟨rfl, rfl, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp (show f x ∈ ⋃₀ S from hx)
      exact Set.mem_sUnion.mpr ⟨f ⁻¹' s, ⟨s, hs, rfl⟩, hxs⟩
    · intro hx
      obtain ⟨t, ⟨s, hs, rfl⟩, hxs⟩ := Set.mem_sUnion.mp hx
      exact Set.mem_sUnion.mpr ⟨s, hs, hxs⟩
  · intro E _ ev hev
    rcases (inferInstance : Countable E) with ⟨⟨code, hcode⟩⟩
    let d (k : ℕ) : Bool :=
      if h : ∃ e : E, code e = k then !(ev h.choose k) else false
    obtain ⟨e, he⟩ := hev d
    have hex : ∃ a : E, code a = code e := ⟨e, rfl⟩
    have hc : hex.choose = e := hcode hex.choose_spec
    have h : ev e (code e) = d (code e) := congrFun he (code e)
    rw [show d (code e) = !(ev e (code e)) by simp only [d, dif_pos hex, hc]] at h
    cases hb : ev e (code e) <;> simp [hb] at h
