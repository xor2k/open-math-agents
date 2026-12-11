import OMAStatements.S_mo_353999

namespace OMA.DescentProof

open QuotientAddGroup

private theorem card_eq_range_mul_ker {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (p : X →+ Y) : Nat.card X = Nat.card p.range * Nat.card p.ker := by
  calc
    Nat.card X = Nat.card (X ⧸ p.ker) * Nat.card p.ker := p.ker.index_mul_card.symm
    _ = _ := by rw [Nat.card_congr (quotientKerEquivRange p).toEquiv]

private theorem descent {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (f : A →+ B) (g : B →+ A) (h : ∀ a, g (f a) = m • a) :
    OMA.S_mo_353999.Descent m f g := by
  let t := nsmulAddMonoidHom (α := A) m
  let D := (t.ker.map f).comap g.ker.subtype
  let C := g.ker ⧸ D
  let Q := A ⧸ t.range
  let U := B ⧸ f.range
  let V := A ⧸ g.range
  have ht (a : A) : t a = g (f a) := (h a).symm
  let k : g.ker →+ U := (mk' f.range).comp g.ker.subtype
  have hD : D = k.ker := by
    ext x
    change (x : B) ∈ t.ker.map f ↔ (mk (x : B) : U) = 0
    rw [eq_zero_iff, AddSubgroup.mem_map, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_, ha⟩
      change t a = 0
      rw [ht, ha]
      exact x.property
  let i : C →+ U := lift D k hD.le
  let j : U →+ Q := map f.range t.range g (by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, ht a⟩)
  let q : Q →+ V := map t.range g.range (AddMonoidHom.id A) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, (ht a).symm⟩)
  have hi : Function.Injective i := (injective_lift_iff D k hD.le).2 hD
  have hij : i.range = j.ker := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      obtain ⟨x, rfl⟩ := mk'_surjective D c
      change (mk (g x) : Q) = 0
      exact (eq_zero_iff _).2 (by
        rw [show g (x : B) = 0 from x.property]
        exact t.range.zero_mem)
    · intro u hu
      obtain ⟨b, rfl⟩ := mk'_surjective f.range u
      change (mk (g b) : Q) = 0 at hu
      obtain ⟨a, ha⟩ := (eq_zero_iff _).1 hu
      have hb : b - f a ∈ g.ker := by
        change g (b - f a) = 0
        rw [map_sub, ← ht, ha, sub_self]
      refine ⟨mk (⟨b - f a, hb⟩ : g.ker), ?_⟩
      change mk' f.range (b - f a) = mk' f.range b
      rw [map_sub, show mk' f.range (f a) = 0 from (eq_zero_iff _).2 ⟨a, rfl⟩,
        sub_zero]
  have hjq : j.range = q.ker := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      obtain ⟨b, rfl⟩ := mk'_surjective f.range u
      change (mk (g b) : V) = 0
      exact (eq_zero_iff _).2 ⟨b, rfl⟩
    · intro x hx
      obtain ⟨a, rfl⟩ := mk'_surjective t.range x
      change (mk a : V) = 0 at hx
      obtain ⟨b, hb⟩ := (eq_zero_iff _).1 hx
      exact ⟨mk b, congrArg (mk' t.range) hb⟩
  have hq : Function.Surjective q := by
    intro v
    obtain ⟨a, rfl⟩ := mk'_surjective g.range v
    exact ⟨mk a, rfl⟩
  refine ⟨⟨i, j, q, fun _ => rfl, fun _ => rfl, fun _ => rfl, hi, hij, hjq, hq⟩, ?_, ?_⟩
  · have hC : Nat.card C = Nat.card i.range := Nat.card_congr (Equiv.ofInjective i hi)
    have hQ : Nat.card Q = Nat.card V * Nat.card q.ker := by
      calc
        Nat.card Q = Nat.card (Q ⧸ q.ker) * Nat.card q.ker := q.ker.index_mul_card.symm
        _ = _ := by rw [Nat.card_congr (quotientKerEquivOfSurjective q hq).toEquiv]
    change Nat.card Q * Nat.card C = Nat.card U * Nat.card V
    rw [hQ, card_eq_range_mul_ker j, ← hij, ← hC, ← hjq]
    ac_rfl
  · intro S T hS hT
    let H : AddSubgroup Q := AddSubgroup.closure (mk' t.range '' (g '' S ∪ T))
    have hjH : j.range ≤ H := by
      have hc : AddSubgroup.closure (mk' f.range '' S) ≤ H.comap j :=
        (AddSubgroup.closure_le _).2 (by
          rintro _ ⟨b, hb, rfl⟩
          exact AddSubgroup.subset_closure ⟨g b, Or.inl ⟨b, hb, rfl⟩, rfl⟩)
      rw [hS] at hc
      rintro _ ⟨u, rfl⟩
      exact hc (AddSubgroup.mem_top u)
    have hqH : H.map q = ⊤ := by
      apply top_unique
      rw [← hT]
      apply (AddSubgroup.closure_le _).2
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨mk a, AddSubgroup.subset_closure ⟨a, Or.inr ha, rfl⟩, rfl⟩
    have hc := AddSubgroup.comap_map_eq_self (f := q) (H := H) (hjq ▸ hjH)
    rw [hqH, AddSubgroup.comap_top] at hc
    exact hc.symm

end OMA.DescentProof

theorem OMA.solution : type_of% @OMA.S_mo_353999.main := by
  constructor
  · intro K _ _ _ E E' _ _ m φ ψ _ h
    exact OMA.DescentProof.descent m φ ψ h
  · intro m _
    constructor
    · rw [Int.index_zmultiples, ← Int.natCast_succ]
      exact Int.natAbs_natCast _
    · intro x
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨z, by simp⟩
