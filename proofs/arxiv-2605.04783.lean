import OMAStatements.S_arxiv_2605_04783

open OMA.S_arxiv_2605_04783

namespace OMA.ArXiv260504783Proof

variable {k : ℕ}

lemma degree (a : V k) : deg a = k - 1 := by
  classical
  let e : Fin k ↪ V k :=
    ⟨fun x => (a.1, x), fun _ _ h => congrArg Prod.snd h⟩
  have he :
      Finset.univ.filter (fun v => adj a v) =
        (Finset.univ.erase a.2).map e := by
    ext v
    constructor
    · intro hv
      have h := (Finset.mem_filter.mp hv).2
      refine Finset.mem_map.mpr ⟨v.2, Finset.mem_erase.mpr ⟨h.2.symm, Finset.mem_univ _⟩, ?_⟩
      exact Prod.ext h.1 rfl
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨rfl, (Finset.mem_erase.mp hx).1.symm⟩⟩
  rw [deg, he, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

lemma zero_matching (S : Finset (V k)) :
    nu S = 0 ↔ ∀ u ∈ S, ∀ v ∈ S, ¬ adj u v := by
  classical
  constructor
  · intro hn u hu v hv hadj
    let M : Finset (V k × V k) := {(u, v)}
    have hm : IsMatchingIn S M := by
      constructor
      · intro e he
        have he' : e = (u, v) := Finset.mem_singleton.mp he
        subst e
        exact ⟨hu, hv, hadj⟩
      · intro e he f hf hne
        exact (hne ((Finset.mem_singleton.mp he).trans
          (Finset.mem_singleton.mp hf).symm)).elim
    have hc : M.card ≤ nu S := by
      unfold nu
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hm⟩)
    have hcard : M.card = 1 := Finset.card_singleton _
    omega
  · intro h
    apply Nat.eq_zero_of_le_zero
    unfold nu
    apply Finset.sup_le
    intro M hM
    have hm := (Finset.mem_filter.mp hM).2
    have he : M = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨h₁, h₂, ha⟩ := hm.1 e he
      exact h e.1 h₁ e.2 h₂ ha
    simp [he]

lemma mem_left {R : Finset (V k × V k)} {a b : V k} :
    b ∈ NA R a ↔ (a, b) ∈ R := by
  constructor
  · intro h
    obtain ⟨⟨a', b'⟩, hp, hb⟩ := Finset.mem_image.mp h
    obtain ⟨hr, ha⟩ := Finset.mem_filter.mp hp
    change a' = a at ha
    change b' = b at hb
    subst a'
    subst b'
    exact hr
  · intro h
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

lemma mem_right {R : Finset (V k × V k)} {a b : V k} :
    a ∈ NB R b ↔ (a, b) ∈ R := by
  constructor
  · intro h
    obtain ⟨⟨a', b'⟩, hp, ha⟩ := Finset.mem_image.mp h
    obtain ⟨hr, hb⟩ := Finset.mem_filter.mp hp
    change a' = a at ha
    change b' = b at hb
    subst a'
    subst b'
    exact hr
  · intro h
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

lemma eq_of_not_adj {u v : V k} (h : ¬ adj u v) (hi : u.1 = v.1) : u = v := by
  apply Prod.ext hi
  by_contra hn
  exact h ⟨hi, hn⟩

lemma edge_bound (R : Finset (V k × V k))
    (h : ∀ a b b' : V k, (a, b) ∈ R → (a, b') ∈ R → b.1 = b'.1 → b = b') :
    R.card ≤ 4 * k := by
  classical
  let f : (↥R) → V k × Fin 2 := fun p => (p.val.1, p.val.2.1)
  have hf : Function.Injective f := by
    intro p q hpq
    have ha : p.val.1 = q.val.1 := congrArg (fun x : V k × Fin 2 => x.1) hpq
    have hi : p.val.2.1 = q.val.2.1 := congrArg (fun x : V k × Fin 2 => x.2) hpq
    have hp : (p.val.1, p.val.2) ∈ R := p.property
    have hq : (p.val.1, q.val.2) ∈ R := by
      rw [ha]
      exact q.property
    exact Subtype.ext (Prod.ext ha (h _ _ _ hp hq hi))
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hc
  omega

def edgeEmbedding (k : ℕ) : V k × Fin 2 ↪ V k × V k :=
  ⟨fun p => (p.1, (p.2, p.1.2)), fun _ _ h => Prod.ext
    (congrArg (fun q : V k × V k => q.1) h) (congrArg (fun q : V k × V k => q.2.1) h)⟩

def extremal (k : ℕ) : Finset (V k × V k) :=
  Finset.univ.map (edgeEmbedding k)

lemma extremal_coordinates {a b : V k} (h : (a, b) ∈ extremal k) : a.2 = b.2 := by
  obtain ⟨p, _, hp⟩ := Finset.mem_map.mp h
  have hl : p.1 = a := congrArg Prod.fst hp
  have hr : p.1.2 = b.2 := congrArg (fun q : V k × V k => q.2.2) hp
  exact (congrArg Prod.snd hl).symm.trans hr

lemma extremal_admissible (k : ℕ) : Admissible (extremal k) := by
  constructor
  · intro a
    have hn : nu (NA (extremal k) a) = 0 := by
      apply (zero_matching _).mpr
      intro b hb b' hb' ha
      have h₁ := extremal_coordinates (mem_left.mp hb)
      have h₂ := extremal_coordinates (mem_left.mp hb')
      exact ha.2 (h₁.symm.trans h₂)
    simp [degree, hn]
  · intro b
    have hn : nu (NB (extremal k) b) = 0 := by
      apply (zero_matching _).mpr
      intro a ha a' ha' hadj
      have h₁ := extremal_coordinates (mem_right.mp ha)
      have h₂ := extremal_coordinates (mem_right.mp ha')
      exact hadj.2 (h₁.trans h₂.symm)
    simp [degree, hn]

lemma extremal_card (k : ℕ) : (extremal k).card = 4 * k := by
  simp only [extremal, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  omega

end OMA.ArXiv260504783Proof

open OMA.ArXiv260504783Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_04783.main := by
  intro k _ _
  constructor
  · intro R hR
    have hleft : ∀ a b b' : V k, (a, b) ∈ R → (a, b') ∈ R → b.1 = b'.1 → b = b' := by
      intro a b b' hb hb' hi
      have hn : nu (NA R a) = 0 := by
        have h := hR.1 a
        rw [degree] at h
        omega
      exact eq_of_not_adj ((zero_matching _).mp hn b (mem_left.mpr hb)
        b' (mem_left.mpr hb')) hi
    have hright : ∀ a a' b : V k, (a, b) ∈ R → (a', b) ∈ R → a.1 = a'.1 → a = a' := by
      intro a a' b ha ha' hi
      have hn : nu (NB R b) = 0 := by
        have h := hR.2 b
        rw [degree] at h
        omega
      exact eq_of_not_adj ((zero_matching _).mp hn a (mem_right.mpr ha)
        a' (mem_right.mpr ha')) hi
    exact ⟨hleft, hright, edge_bound R hleft⟩
  · exact ⟨extremal k, extremal_admissible k, extremal_card k⟩
