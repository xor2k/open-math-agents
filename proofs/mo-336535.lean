import OMAStatements.S_mo_336535

open Finset OMA.S_mo_336535

namespace OMA.P_mo_336535

/-- Assigning an index to each element is equivalent to assigning an element to each used index. -/
private theorem partial_iff_assignment {E I : Type*} [DecidableEq E]
    (F : I → Finset E) (S : Finset E) :
    IsPartialTransversal F S ↔
      ∃ g : S → I, Function.Injective g ∧ ∀ x : S, x.val ∈ F (g x) := by
  classical
  constructor
  · rintro ⟨J, f, hf, hmem, himage⟩
    let fS : J → S := fun j =>
      ⟨f j, himage ▸ mem_image_of_mem f (mem_attach J j)⟩
    have hs : Function.Surjective fS := by
      intro x
      have hx : x.val ∈ J.attach.image f := by rw [himage]; exact x.property
      obtain ⟨j, _, hj⟩ := mem_image.mp hx
      exact ⟨j, Subtype.ext hj⟩
    let e := Equiv.ofBijective fS ⟨fun _ _ h => hf (congrArg Subtype.val h), hs⟩
    refine ⟨fun x => (e.symm x).val, Subtype.val_injective.comp e.symm.injective, ?_⟩
    intro x
    have hx : f (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    exact hx ▸ hmem (e.symm x)
  · rintro ⟨g, hg, hmem⟩
    let J := S.attach.image g
    let gJ : S → J := fun x => ⟨g x, mem_image_of_mem g (mem_attach S x)⟩
    have hs : Function.Surjective gJ := by
      intro j
      obtain ⟨x, _, hx⟩ := mem_image.mp j.property
      exact ⟨x, Subtype.ext hx⟩
    let e := Equiv.ofBijective gJ ⟨fun _ _ h => hg (congrArg Subtype.val h), hs⟩
    refine ⟨J, fun j => (e.symm j).val, Subtype.val_injective.comp e.symm.injective, ?_, ?_⟩
    · intro j
      have hj : g (e.symm j) = j.val := congrArg Subtype.val (e.apply_symm_apply j)
      exact hj ▸ hmem (e.symm j)
    · ext x
      constructor
      · intro hx
        obtain ⟨j, _, rfl⟩ := mem_image.mp hx
        exact (e.symm j).property
      · intro hx
        let z : S := ⟨x, hx⟩
        exact mem_image.mpr ⟨e z, mem_attach J _, congrArg Subtype.val (e.symm_apply_apply z)⟩

private theorem repeated_of_union {E I : Type*} [DecidableEq E] {d : ℕ}
    (F : I → Finset E) (X : Fin d → Finset E) (S : Finset E)
    (hX : ∀ k, IsPartialTransversal F (X k)) (hS : univ.biUnion X = S) :
    IsPartialTransversal (repeatFamily d F) S := by
  have hp (x : S) : ∃ k, x.val ∈ X k := by
    have hx : x.val ∈ univ.biUnion X := by rw [hS]; exact x.property
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hx
    exact ⟨k, hk⟩
  choose k hk using hp
  choose g hg hmem using fun j => (partial_iff_assignment F (X j)).mp (hX j)
  apply (partial_iff_assignment _ _).mpr
  refine ⟨fun x => (g (k x) ⟨x.val, hk x⟩, k x), ?_, fun x => hmem (k x) ⟨x.val, hk x⟩⟩
  have same (x y : E) (i j : Fin d) (hx : x ∈ X i) (hy : y ∈ X j)
      (h : (g i ⟨x, hx⟩, i) = (g j ⟨y, hy⟩, j)) : x = y := by
    have hij : i = j := congrArg Prod.snd h
    subst j
    exact congrArg (fun z : X i => z.val) (hg i (congrArg Prod.fst h))
  intro x y h
  exact Subtype.ext (same x.val y.val (k x) (k y) (hk x) (hk y) h)

/-- A positive regular bipartite multigraph on two copies of a finite vertex set
has a matching meeting every vertex on both sides. -/
private theorem regular_matching {Edge V : Type*} [DecidableEq Edge] [DecidableEq V]
    [Finite V] (s : Finset Edge) (a b : Edge → V) {d : ℕ} (hd : 0 < d)
    (ha : ∀ v, (s.filter fun e => a e = v).card = d)
    (hb : ∀ v, (s.filter fun e => b e = v).card = d) :
    ∃ pick : V → Edge, (∀ v, pick v ∈ s) ∧
      Function.Bijective (a ∘ pick) ∧ Function.Bijective (b ∘ pick) := by
  let N (v : V) := (s.filter fun e => a e = v).image b
  have hall (U : Finset V) : U.card ≤ (U.biUnion N).card := by
    let W := U.biUnion N
    have hsub : (s.filter fun e => a e ∈ U) ⊆ (s.filter fun e => b e ∈ W) := by
      intro e he
      obtain ⟨hes, hea⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hes, mem_biUnion.mpr
        ⟨a e, hea, mem_image_of_mem b (mem_filter.mpr ⟨hes, rfl⟩)⟩⟩
    have hle := card_le_card hsub
    rw [← sum_card_fiberwise_eq_card_filter, ← sum_card_fiberwise_eq_card_filter,
      sum_const_nat (fun v _ => ha v), sum_const_nat (fun v _ => hb v)] at hle
    exact Nat.le_of_mul_le_mul_right hle hd
  obtain ⟨f, hf, hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have hx (v : V) : ∃ e, e ∈ s ∧ a e = v ∧ b e = f v := by
    obtain ⟨e, he, h⟩ := mem_image.mp (hN v)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, h⟩
  choose pick hmem hleft hright using hx
  have h₁ : a ∘ pick = id := funext hleft
  have h₂ : b ∘ pick = f := funext hright
  exact ⟨pick, hmem, h₁.symm ▸ Function.bijective_id,
    h₂.symm ▸ ⟨hf, Finite.injective_iff_surjective.mp hf⟩⟩

/-- Removing the matching lowers both degrees by one and frees one color for the matching. -/
private theorem color_regular {Edge V : Type*} [DecidableEq Edge] [DecidableEq V]
    [Fintype V] (a b : Edge → V) (d : ℕ) (s : Finset Edge)
    (ha : ∀ v, (s.filter fun e => a e = v).card = d)
    (hb : ∀ v, (s.filter fun e => b e = v).card = d) :
    ∃ c : s → Fin d, ∀ {i j : s}, c i = c j → (a i = a j ∨ b i = b j) → i = j := by
  induction d generalizing s with
  | zero =>
    have hempty (e : s) : False := by
      have hpos : 0 < (s.filter fun x => a x = a e).card :=
        card_pos.mpr ⟨e.val, mem_filter.mpr ⟨e.property, rfl⟩⟩
      rw [ha (a e)] at hpos
      exact (Nat.lt_irrefl 0) hpos
    exact ⟨fun e => (hempty e).elim, fun {i} _ _ _ => (hempty i).elim⟩
  | succ d ih =>
    obtain ⟨pick, hmem, hleft, hright⟩ := regular_matching s a b (Nat.zero_lt_succ d) ha hb
    let M := univ.image pick
    have hMs : M ⊆ s := by
      intro e he
      obtain ⟨v, _, rfl⟩ := mem_image.mp he
      exact hmem v
    have hInj (g : Edge → V) (hg : Function.Injective (g ∘ pick)) :
        Set.InjOn g (M : Set Edge) := by
      intro e he e' he' h
      obtain ⟨v, _, rfl⟩ := mem_image.mp (show e ∈ M from he)
      obtain ⟨w, _, rfl⟩ := mem_image.mp (show e' ∈ M from he')
      exact congrArg pick (hg h)
    have hrem (g : Edge → V) (hg : Function.Bijective (g ∘ pick))
        (hdeg : ∀ v, (s.filter fun e => g e = v).card = d + 1) (v : V) :
        ((s \ M).filter fun e => g e = v).card = d := by
      obtain ⟨w, hw⟩ := hg.2 v
      have hwM : pick w ∈ M := mem_image_of_mem pick (mem_univ w)
      have hsingle : (M.filter fun e => g e = v) = {pick w} := by
        ext e
        simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨he, hev⟩ => hInj g hg.1 he hwM (hev.trans hw.symm),
          fun h => h.symm ▸ ⟨hwM, hw⟩⟩
      have heq : ((s \ M).filter fun e => g e = v) =
          (s.filter fun e => g e = v) \ (M.filter fun e => g e = v) := by
        ext e
        simp only [mem_sdiff, mem_filter]
        tauto
      rw [heq, card_sdiff_of_subset (filter_subset_filter _ hMs), hdeg, hsingle, card_singleton,
        Nat.add_sub_cancel]
    obtain ⟨c, hc⟩ := ih (s \ M) (hrem a hleft ha) (hrem b hright hb)
    classical
    let color (e : s) : Fin (d + 1) :=
      if h : e.val ∈ M then 0 else (c ⟨e.val, mem_sdiff.mpr ⟨e.property, h⟩⟩).succ
    refine ⟨color, ?_⟩
    intro i j hcolor hends
    by_cases hi : i.val ∈ M <;> by_cases hj : j.val ∈ M
    · apply Subtype.ext
      exact hends.elim (hInj a hleft.1 hi hj) (hInj b hright.1 hi hj)
    · simp only [color, dif_pos hi, dif_neg hj] at hcolor
      exact (Fin.succ_ne_zero _ hcolor.symm).elim
    · simp only [color, dif_neg hi, dif_pos hj] at hcolor
      exact (Fin.succ_ne_zero _ hcolor).elim
    · simp only [color, dif_neg hi, dif_neg hj, Fin.succ_inj] at hcolor
      exact Subtype.ext (congrArg (fun e : ↥(s \ M) => e.val) (hc hcolor hends))

/-- Put a copy of each original edge in the opposite direction and add diagonal
edges in the unused slots. Swapping the two slots used by each original edge
encodes this regular bipartite multigraph as a permutation. -/
private theorem color_slots {Edge L R : Type*} [Fintype L] [Fintype R] {d : ℕ}
    (l : Edge → L × Fin d) (r : Edge → R × Fin d)
    (hl : Function.Injective l) (hr : Function.Injective r) :
    ∃ c : Edge → Fin d, ∀ {i j : Edge},
      c i = c j → ((l i).1 = (l j).1 ∨ (r i).1 = (r j).1) → i = j := by
  classical
  let V := L ⊕ R
  let left (e : Edge) : V × Fin d := (Sum.inl (l e).1, (l e).2)
  let right (e : Edge) : V × Fin d := (Sum.inr (r e).1, (r e).2)
  let distrib := (Equiv.sumProdDistrib L R (Fin d)).symm
  let slot : Edge ⊕ Edge → V × Fin d := distrib ∘ Sum.map l r
  have hslot : Function.Injective slot := distrib.injective.comp (hl.sumMap hr)
  let swap : Equiv.Perm (V × Fin d) :=
    Equiv.Perm.extendDomain (Equiv.sumComm Edge Edge) (Equiv.ofInjective slot hslot)
  have hswap (e : Edge) : swap (left e) = right e :=
    Equiv.Perm.extendDomain_apply_image
      (Equiv.sumComm Edge Edge) (Equiv.ofInjective slot hslot) (Sum.inl e)
  let s : Finset (V × Fin d) := univ
  have ha (v : V) : (s.filter fun e => e.1 = v).card = d := by
    calc
      (s.filter fun e => e.1 = v).card =
          ((univ.filter fun w : V => w = v) ×ˢ (univ : Finset (Fin d))).card :=
        congrArg Finset.card (filter_product_left (s := univ) (t := univ) (fun w : V => w = v))
      _ = d := by simp [Finset.filter_eq']
  have hb (v : V) : (s.filter fun e => (swap e).1 = v).card = d := by
    calc
      (s.filter fun e => (swap e).1 = v).card = (s.filter fun e => e.1 = v).card :=
        card_equiv swap (fun e => by simp [s])
      _ = d := ha v
  obtain ⟨c, hc⟩ := color_regular Prod.fst (fun e => (swap e).1) d s ha hb
  let edge (e : Edge) : s := ⟨left e, mem_univ _⟩
  refine ⟨c ∘ edge, ?_⟩
  intro i j hcolor hends
  have he : edge i = edge j := by
    apply hc hcolor
    rcases hends with h | h
    · exact Or.inl (congrArg Sum.inl h)
    · apply Or.inr
      change (swap (left i)).1 = (swap (left j)).1
      rw [hswap, hswap]
      exact congrArg Sum.inr h
  exact Sum.inl.inj (hslot (congrArg (fun e : s => e.val) he :
    slot (Sum.inl i) = slot (Sum.inl j)))

private def colorClass {E : Type*} [DecidableEq E] {d : ℕ}
    (S : Finset E) (c : S → Fin d) (k : Fin d) : Finset E :=
  (S.attach.filter fun x => c x = k).image Subtype.val

private theorem mem_colorClass {E : Type*} [DecidableEq E] {d : ℕ}
    {S : Finset E} {c : S → Fin d} {k : Fin d} {x : E} :
    x ∈ colorClass S c k ↔ ∃ hx : x ∈ S, c ⟨x, hx⟩ = k := by
  unfold colorClass
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact ⟨z.property, (mem_filter.mp hz).2⟩
  · rintro ⟨hx, hk⟩
    exact mem_image.mpr ⟨⟨x, hx⟩, mem_filter.mpr ⟨mem_attach S _, hk⟩, rfl⟩

private theorem partial_color_class {E I : Type*} [DecidableEq E] {d : ℕ}
    (F : I → Finset E) {S : Finset E} {c : S → Fin d} (k : Fin d)
    (g : S → I) (hmem : ∀ x : S, x.val ∈ F (g x))
    (hinj : ∀ {i j : S}, c i = c j → g i = g j → i = j) :
    IsPartialTransversal F (colorClass S c k) := by
  have hX (x : colorClass S c k) : ∃ hx : x.val ∈ S, c ⟨x.val, hx⟩ = k :=
    mem_colorClass.mp x.property
  choose hx hk using hX
  apply (partial_iff_assignment _ _).mpr
  refine ⟨fun x => g ⟨x.val, hx x⟩, ?_, fun x => hmem ⟨x.val, hx x⟩⟩
  intro x y h
  have he := hinj ((hk x).trans (hk y).symm) h
  exact Subtype.ext (congrArg (fun z : S => z.val) he)

end OMA.P_mo_336535

open OMA.P_mo_336535 in
theorem OMA.solution : type_of% @OMA.S_mo_336535.main := by
  intro E _ d m n A B S
  constructor
  · rintro ⟨X, hX, hS⟩
    exact ⟨repeated_of_union A X S (fun k => (hX k).1) hS,
      repeated_of_union B X S (fun k => (hX k).2) hS⟩
  · rintro ⟨hA, hB⟩
    obtain ⟨l, hl, hleft⟩ := (partial_iff_assignment (repeatFamily d A) S).mp hA
    obtain ⟨r, hr, hright⟩ := (partial_iff_assignment (repeatFamily d B) S).mp hB
    obtain ⟨c, hc⟩ := color_slots l r hl hr
    refine ⟨colorClass S c, fun k => ⟨?_, ?_⟩, ?_⟩
    · exact partial_color_class A k (Prod.fst ∘ l) hleft (fun h h' => hc h (Or.inl h'))
    · exact partial_color_class B k (Prod.fst ∘ r) hright (fun h h' => hc h (Or.inr h'))
    · ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_colorClass]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨c ⟨x, hx⟩, hx, rfl⟩⟩
