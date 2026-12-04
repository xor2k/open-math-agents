import OMAStatements.S_mo_322075
open OMA.S_mo_322075
namespace Mo322075

abbrev V := Fin 3 ⊕ Fin 9

def side : V → Bool
  | .inl _ => false
  | .inr _ => true

def bip : SimpleGraph V where
  Adj u v := side u ≠ side v
  symm := by
    constructor
    intro u v h
    exact Ne.symm h
  loopless := by
    constructor
    intro u h
    exact h rfl

lemma outside (X : Finset V) (hX : X.card < 3) (b : Bool) :
    ∃ v, v ∉ X ∧ side v = b := by
  classical
  cases b
  · by_contra! h
    have hs : (Finset.univ.image (Sum.inl : Fin 3 → V)) ⊆ X := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      by_contra hv
      exact (h _ hv) rfl
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ Sum.inl_injective] at hc
    simp at hc
    omega
  · by_contra! h
    have hs : (Finset.univ.image (Sum.inr : Fin 9 → V)) ⊆ X := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      by_contra hv
      exact (h _ hv) rfl
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ Sum.inr_injective] at hc
    simp at hc
    omega

lemma bip_connected : IsKConnected 3 bip := by
  refine ⟨by decide, ?_⟩
  intro X hx
  obtain ⟨w, hw, _⟩ := outside X hx false
  haveI : Nonempty ↥((X : Set V)ᶜ) := ⟨⟨w, hw⟩⟩
  constructor
  intro u v
  by_cases huv : side u.val = side v.val
  · obtain ⟨z, hz, hzs⟩ := outside X hx (!side u.val)
    have hne : side u.val ≠ side z := by rw [hzs]; cases side u.val <;> decide
    let z' : ↥((X : Set V)ᶜ) := ⟨z, hz⟩
    have h₁ : (bip.induce ((X : Set V)ᶜ)).Adj u z' := hne
    have h₂ : (bip.induce ((X : Set V)ᶜ)).Adj z' v := by
      change side z ≠ side v.val
      rw [← huv]
      exact hne.symm
    exact h₁.reachable.trans h₂.reachable
  · have h₁ : (bip.induce ((X : Set V)ᶜ)).Adj u v := huv
    exact h₁.reachable

lemma neighbor_out {H : SimpleGraph V} (h : IsKConnected 2 H)
    (X : Finset V) (hx : X.card < 2) (u : V) (hu : u ∉ X) :
    ∃ v, H.Adj u v ∧ v ∉ X := by
  obtain ⟨w, hw, hs⟩ := outside X (by omega) (!side u)
  have hn : side u ≠ side w := by rw [hs]; cases side u <;> decide
  let u' : ↥((X : Set V)ᶜ) := ⟨u, hu⟩
  let w' : ↥((X : Set V)ᶜ) := ⟨w, hw⟩
  have hne : u' ≠ w' := fun e => hn (congrArg (fun z => side z.val) e)
  have hr := (h.2 X hx).1 u' w'
  obtain ⟨p⟩ := hr
  generalize he : w' = t at p hne
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ v _ a p => exact ⟨v.val, a, v.property⟩

lemma two_neighbors {H : SimpleGraph V} (h : IsKConnected 2 H) (u : V) :
    ∃ v w, H.Adj u v ∧ H.Adj u w ∧ v ≠ w := by
  classical
  obtain ⟨v, hv, _⟩ := neighbor_out h ∅ (by simp) u (by simp)
  obtain ⟨w, hw, hne⟩ := neighbor_out h {v} (by simp) u (by
    simpa [eq_comm] using hv.ne)
  exact ⟨v, w, hv, hw, by simpa [eq_comm] using hne⟩

end Mo322075
namespace Mo322075

variable {H : SimpleGraph V}

instance (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective (fun d : G.Dart => d.toProd) (fun d e he => SimpleGraph.Dart.ext d e he)

abbrev Right (H : SimpleGraph V) := {d : H.Dart // side d.fst = true}
abbrev Nbr (H : SimpleGraph V) (i : Fin 9) :=
  {a : Fin 3 // H.Adj (Sum.inr i) (Sum.inl a)}

lemma right_edge_count (h : H ≤ bip) : Nat.card (Right H) = Nat.card H.edgeSet := by
  apply Nat.card_congr
  refine Equiv.ofBijective (fun d => ⟨d.val.edge, d.val.edge_mem⟩) ⟨?_, ?_⟩
  · intro d e he
    have hde : s(d.val.fst, d.val.snd) = s(e.val.fst, e.val.snd) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp hde with hh | hh
    · exact Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext hh.1 hh.2))
    · have hne : side e.val.fst ≠ side e.val.snd := h e.val.adj
      rw [e.property, ← hh.1, d.property] at hne
      exact (hne rfl).elim
  · rintro ⟨e, he⟩
    revert he
    refine Sym2.inductionOn e ?_
    intro u v huv
    have ha := H.mem_edgeSet.mp huv
    have hne : side u ≠ side v := h ha
    by_cases hu : side u = true
    · exact ⟨⟨⟨(u, v), ha⟩, hu⟩, rfl⟩
    · have hv : side v = true := by
        cases hv : side v
        · exact (hu (by simpa [hv] using hne)).elim
        · rfl
      refine ⟨⟨⟨(v, u), ha.symm⟩, hv⟩, Subtype.ext ?_⟩
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

lemma right_neighbor_count (h : H ≤ bip) :
    Nat.card (Right H) = ∑ i : Fin 9, Nat.card (Nbr H i) := by
  rw [← Nat.card_sigma]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective
    (fun p : Σ i : Fin 9, Nbr H i => (⟨⟨(Sum.inr p.1, Sum.inl p.2.val), p.2.property⟩, rfl⟩ : Right H))
    ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ e
    have h₁ : (Sum.inr i : V) = Sum.inr j :=
      congrArg (fun d : Right H => d.val.fst) e
    have h₂ : (Sum.inl a.val : V) = Sum.inl b.val :=
      congrArg (fun d : Right H => d.val.snd) e
    obtain rfl := Sum.inr.inj h₁
    obtain rfl : a = b := Subtype.ext (Sum.inl.inj h₂)
    rfl
  · rintro ⟨⟨⟨u, v⟩, huv⟩, hu⟩
    have hne : side u ≠ side v := h huv
    cases u with
    | inl a => cases hu
    | inr i =>
      cases v with
      | inl a => exact ⟨⟨i, ⟨a, huv⟩⟩, rfl⟩
      | inr j => exact (hne rfl).elim

lemma two_card {α : Type} [Finite α] (a b : α) (h : a ≠ b) : 2 ≤ Nat.card α := by
  classical
  letI := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  simpa [h] using (Finset.card_le_univ ({a, b} : Finset α))

lemma three_card {α : Type} [Finite α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ Nat.card α := by
  classical
  letI := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  simpa [hab, hac, hbc] using (Finset.card_le_univ ({a, b, c} : Finset α))

lemma nbr_card (h : H ≤ bip) (hc : IsKConnected 2 H) (i : Fin 9) :
    2 ≤ Nat.card (Nbr H i) := by
  obtain ⟨u, v, hu, hv, hne⟩ := two_neighbors hc (Sum.inr i)
  have h₁ : side (Sum.inr i) ≠ side u := h hu
  have h₂ : side (Sum.inr i) ≠ side v := h hv
  cases u with
  | inr j => exact (h₁ rfl).elim
  | inl a =>
    cases v with
    | inr j => exact (h₂ rfl).elim
    | inl b =>
      exact two_card ⟨a, hu⟩ ⟨b, hv⟩ (fun e => hne (congrArg (fun x : Nbr H i => Sum.inl x.val) e))

lemma full_card (i : Fin 9) (h : ∀ a : Fin 3, H.Adj (Sum.inr i) (Sum.inl a)) :
    3 ≤ Nat.card (Nbr H i) :=
  three_card ⟨0, h 0⟩ ⟨1, h 1⟩ ⟨2, h 2⟩
    (fun e => (by decide : (0 : Fin 3) ≠ 1) (congrArg Subtype.val e))
    (fun e => (by decide : (0 : Fin 3) ≠ 2) (congrArg Subtype.val e))
    (fun e => (by decide : (1 : Fin 3) ≠ 2) (congrArg Subtype.val e))

end Mo322075
namespace Mo322075

variable {H : SimpleGraph V}

abbrev Face (ρ : RotationSystem H) := Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)

def face (ρ : RotationSystem H) (d : H.Dart) : Face ρ :=
  Quotient.mk _ d

abbrev Fiber (ρ : RotationSystem H) (f : Face ρ) :=
  {d : Right H // face ρ d.val = f}

lemma step_fst (ρ : RotationSystem H) (d : H.Dart) :
    (ρ.facePerm d).fst = d.snd := ρ.fst_rot d.symm

lemma step_face (ρ : RotationSystem H) (d : H.Dart) :
    face ρ (ρ.facePerm d) = face ρ d :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl ρ.facePerm d).apply_left)

lemma step_side (h : H ≤ bip) (ρ : RotationSystem H) (d : H.Dart) :
    side (ρ.facePerm d).fst ≠ side d.fst := by
  rw [step_fst]
  exact Ne.symm (h d.adj)

lemma rot_ne (hc : IsKConnected 2 H) (ρ : RotationSystem H) (d : H.Dart) :
    ρ.rot d ≠ d := by
  intro hd
  have he (e : H.Dart) (hf : e.fst = d.fst) : e = d := by
    obtain ⟨n, hn⟩ := ρ.sameCycle d e hf.symm
    exact hn.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hd n)
  obtain ⟨u, v, hu, hv, hne⟩ := two_neighbors hc d.fst
  have h₁ := he (⟨(d.fst, u), hu⟩ : H.Dart) rfl
  have h₂ := he (⟨(d.fst, v), hv⟩ : H.Dart) rfl
  exact hne (congrArg (fun x : H.Dart => x.snd) (h₁.trans h₂.symm))

lemma step_no_back (hc : IsKConnected 2 H) (ρ : RotationSystem H) (d : H.Dart) :
    (ρ.facePerm d).snd ≠ d.fst := by
  intro he
  apply rot_ne hc ρ d.symm
  exact SimpleGraph.Dart.ext _ _ (Prod.ext (step_fst ρ d) he)

lemma true_of_diff (a b : Bool) (hne : a ≠ b) (ha : a = false) : b = true := by
  cases b
  · exact (hne ha).elim
  · rfl

lemma false_of_diff (a b : Bool) (hne : a ≠ b) (ha : a = true) : b = false := by
  cases b
  · rfl
  · exact (hne ha).elim

lemma face_two (h : H ≤ bip) (hc : IsKConnected 2 H) (ρ : RotationSystem H)
    (f : Face ρ) : 2 ≤ Nat.card (Fiber ρ f) := by
  have hex : ∃ d : H.Dart, side d.fst = true ∧ face ρ d = f := by
    obtain ⟨d, rfl⟩ := Quotient.exists_rep f
    cases hs : side d.fst
    · exact ⟨ρ.facePerm d, true_of_diff _ _ (step_side h ρ d).symm hs, step_face ρ d⟩
    · exact ⟨d, hs, rfl⟩
  obtain ⟨d, hd, hf⟩ := hex
  have hnext := false_of_diff _ _ (step_side h ρ d).symm hd
  have hnext₂ := true_of_diff _ _ (step_side h ρ (ρ.facePerm d)).symm hnext
  refine two_card ⟨⟨d, hd⟩, hf⟩
    ⟨⟨ρ.facePerm (ρ.facePerm d), hnext₂⟩, (step_face ρ _).trans ((step_face ρ d).trans hf)⟩ ?_
  intro e
  have he : d.fst = (ρ.facePerm (ρ.facePerm d)).fst :=
    congrArg (fun x : Fiber ρ f => x.val.val.fst) e
  rw [step_fst] at he
  exact step_no_back hc ρ d he.symm

lemma face_three (h : H ≤ bip) (hc : IsKConnected 2 H) (ρ : RotationSystem H)
    (i : Fin 9) (a : Fin 3) (hna : ¬ H.Adj (Sum.inr i) (Sum.inl a))
    (hf : ρ.Cofacial (Sum.inr i) (Sum.inl a)) :
    ∃ d : Right H, d.val.fst = Sum.inr i ∧ 3 ≤ Nat.card (Fiber ρ (face ρ d.val)) := by
  obtain ⟨d, e, hd, he, hde⟩ := hf
  let t := ρ.facePerm.symm d
  let s := ρ.facePerm d
  have ht : ρ.facePerm t = d := ρ.facePerm.apply_symm_apply d
  have hts : t.snd = Sum.inr i := (step_fst ρ t).symm.trans ((congrArg (fun x : H.Dart => x.fst) ht).trans hd)
  have hs : s.fst = d.snd := step_fst ρ d
  have htf : face ρ t = face ρ d := by simpa only [ht] using (step_face ρ t).symm
  have hsf : face ρ s = face ρ d := step_face ρ d
  have hef : face ρ e = face ρ d := Quotient.sound hde.symm
  have htr : side t.fst = false := by
    apply false_of_diff (side t.snd) _ (Ne.symm (h t.adj))
    rw [hts]
    rfl
  have hdr : side d.fst = true := by rw [hd]; rfl
  have hsr : side s.fst = false := false_of_diff _ _ (step_side h ρ d).symm hdr
  have her : side e.fst = false := by rw [he]; rfl
  have hst : s.fst ≠ t.fst := by
    have hh := step_no_back hc ρ t
    rw [ht] at hh
    exact fun eq => hh (hs.symm.trans eq)
  have hte : t.fst ≠ e.fst := by
    intro eq
    apply hna
    have ha := t.adj.symm
    rwa [hts, eq, he] at ha
  have hse : s.fst ≠ e.fst := by
    intro eq
    apply hna
    have ha := d.adj
    rwa [hd, ← hs, eq, he] at ha
  let q : Right H := ⟨d, hdr⟩
  let step (x : H.Dart) (hx : side x.fst = false) (hxf : face ρ x = face ρ d) :
      Fiber ρ (face ρ q.val) :=
    ⟨⟨ρ.facePerm x, true_of_diff _ _ (step_side h ρ x).symm hx⟩, (step_face ρ x).trans hxf⟩
  have step_ne (x y : H.Dart) (hx hy hxf hyf) (hxy : x.fst ≠ y.fst) :
      step x hx hxf ≠ step y hy hyf := by
    intro eq
    have heq : ρ.facePerm x = ρ.facePerm y :=
      congrArg (fun z : Fiber ρ (face ρ q.val) => z.val.val) eq
    exact hxy (congrArg (fun x : H.Dart => x.fst) (ρ.facePerm.injective heq))
  exact ⟨q, hd, three_card (step t htr htf) (step s hsr hsf) (step e her hef)
    (step_ne t s htr hsr htf hsf hst.symm) (step_ne t e htr her htf hef hte)
    (step_ne s e hsr her hsf hef hse)⟩

end Mo322075
namespace Mo322075

variable {H : SimpleGraph V}

abbrev Full (H : SimpleGraph V) :=
  {i : Fin 9 // ∀ a : Fin 3, H.Adj (Sum.inr i) (Sum.inl a)}

abbrev Large (ρ : RotationSystem H) :=
  {d : Right H // 3 ≤ Nat.card (Fiber ρ (face ρ d.val))}

lemma count_by_fiber {A B : Type} [Finite A] [Fintype B] (f : A → B) (w : B → ℕ)
    (hw : ∀ b, Nat.card {a // f a = b} ≤ w b) :
    Nat.card A ≤ ∑ b, w b := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  exact Finset.sum_le_sum fun b _ => hw b

lemma sum_excess {A : Type} [Fintype A] (c : A → ℕ) (h : ∀ a, 2 ≤ c a) :
    (∑ a, (c a - 2)) + 2 * Fintype.card A = ∑ a, c a := by
  calc
    _ = (∑ a, (c a - 2)) + ∑ _ : A, (2 : ℕ) := by simp [Nat.mul_comm]
    _ = ∑ a, (c a - 2 + 2) := Finset.sum_add_distrib.symm
    _ = _ := Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (h a)

lemma count_full :
    Nat.card (Full H) ≤ ∑ i : Fin 9, (Nat.card (Nbr H i) - 2) := by
  apply count_by_fiber (fun x : Full H => x.val)
  intro i
  let A := {x : Full H // x.val = i}
  change Nat.card A ≤ _
  by_cases hn : Nonempty A
  · obtain ⟨x⟩ := hn
    have hc : 3 ≤ Nat.card (Nbr H i) := by
      apply full_card
      rw [← x.property]
      exact x.val.property
    have ht : Nat.card A ≤ Nat.card Unit := by
      apply Nat.card_le_card_of_injective (fun _ : A => ())
      intro y z _
      exact Subtype.ext (Subtype.ext (y.property.trans z.property.symm))
    simp at ht
    omega
  · letI : IsEmpty A := ⟨fun x => hn ⟨x⟩⟩
    simp

lemma count_large (ρ : RotationSystem H) [Fintype (Face ρ)] :
    Nat.card (Large ρ) ≤ 3 * ∑ f : Face ρ, (Nat.card (Fiber ρ f) - 2) := by
  rw [Finset.mul_sum]
  apply count_by_fiber (fun d : Large ρ => face ρ d.val.val)
  intro f
  let A := {d : Large ρ // face ρ d.val.val = f}
  change Nat.card A ≤ _
  by_cases hn : Nonempty A
  · obtain ⟨d⟩ := hn
    have hc : 3 ≤ Nat.card (Fiber ρ f) := by
      rw [← d.property]
      exact d.val.property
    have hle : Nat.card A ≤ Nat.card (Fiber ρ f) := by
      apply Nat.card_le_card_of_injective (fun x : A => ⟨x.val.val, x.property⟩)
      intro x y he
      exact Subtype.ext (Subtype.ext (congrArg (fun z : Fiber ρ f => z.val) he))
    omega
  · letI : IsEmpty A := ⟨fun x => hn ⟨x⟩⟩
    simp

lemma count_vertices (ρ : RotationSystem H)
    (h : ∀ i : Fin 9, ¬ (∀ a : Fin 3, H.Adj (Sum.inr i) (Sum.inl a)) →
      ∃ d : Large ρ, d.val.val.fst = Sum.inr i) :
    9 ≤ Nat.card (Full H) + Nat.card (Large ρ) := by
  classical
  let f (i : Fin 9) : Full H ⊕ Large ρ :=
    if hi : ∀ a : Fin 3, H.Adj (Sum.inr i) (Sum.inl a) then
      Sum.inl ⟨i, hi⟩
    else
      Sum.inr (Classical.choose (h i hi))
  have hf : Function.Injective f := by
    intro i j he
    unfold f at he
    split at he <;> split at he
    · exact congrArg Subtype.val (Sum.inl.inj he)
    · contradiction
    · contradiction
    · rename_i hi hj
      have hh := congrArg (fun d : Large ρ => d.val.val.fst) (Sum.inr.inj he)
      rw [Classical.choose_spec (h i hi), Classical.choose_spec (h j hj)] at hh
      exact Sum.inr.inj hh
  have hc := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_sum] using hc

lemma bip_not_local : ¬ LocallyNonplanar bip := by
  classical
  rintro ⟨H, h, hc, ρ, hp, hco⟩
  letI : Fintype (Face ρ) := Fintype.ofFinite _
  have hn := right_neighbor_count h
  have he := right_edge_count h
  have hs : Nat.card (Right H) = ∑ f : Face ρ, Nat.card (Fiber ρ f) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun d : Right H => face ρ d.val)), Nat.card_sigma]
  have h₁ := sum_excess (fun i : Fin 9 => Nat.card (Nbr H i)) (nbr_card h hc)
  have h₂ := sum_excess (fun f : Face ρ => Nat.card (Fiber ρ f)) (face_two h hc ρ)
  have h₃ := count_full (H := H)
  have h₄ := count_large ρ
  have h₅ := count_vertices ρ (by
    intro i hi
    push_neg at hi
    obtain ⟨a, ha⟩ := hi
    have hab : bip.Adj (Sum.inr i) (Sum.inl a) := by
      change true ≠ false
      decide
    obtain ⟨d, hd, hdf⟩ := face_three h hc ρ i a ha (hco _ _ hab ha)
    exact ⟨⟨d, hdf⟩, hd⟩)
  change Nat.card (Face ρ) + Fintype.card V = Nat.card H.edgeSet + 2 at hp
  rw [Nat.card_eq_fintype_card] at hp
  have hv : Fintype.card V = 12 := by decide
  rw [hv] at hp
  simp only [Fintype.card_fin] at h₁
  omega

end Mo322075

theorem OMA.solution : type_of% @OMA.S_mo_322075.main := by
  exact ⟨Mo322075.V, inferInstance, Mo322075.bip, Mo322075.bip_connected, Mo322075.bip_not_local⟩
