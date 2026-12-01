import OMAStatements.S_mo_283886

namespace OMA.P_mo_283886

open OMA.S_mo_283886

variable {n : ℕ}

private def Fits (S : Finset (Edge n)) (closed : Bool) (budget : Fin n → ℕ) (k : ℕ)
    (f : Edge n → ℕ) : Prop :=
  (∀ e ∈ S, f e < k) ∧
  (∀ v, ((S.filter (fun e => v ∈ e)).image f).card ≤ budget v) ∧
  (∀ a b c d : Fin n, IsSequence closed a b c d →
    s(a,b) ∈ S → s(b,c) ∈ S → s(c,d) ∈ S →
    ¬ (f s(a,b) = f s(b,c) ∧ f s(b,c) = f s(c,d)))

-- A color class contributes one color exactly at the vertices it touches.
private theorem palette_split {S C : Finset (Edge n)} {f : Edge n → ℕ} {k : ℕ}
    (hC : C ⊆ S) (hcolor : ∀ e ∈ C, f e = k)
    (hrest : ∀ e ∈ S \ C, f e < k) (v : Fin n) :
    ((S.filter (fun e => v ∈ e)).image f).card =
      (((S \ C).filter (fun e => v ∈ e)).image f).card + touch C v := by
  have hdisjoint : Disjoint (((S \ C).filter (fun e => v ∈ e)).image f)
      ((C.filter (fun e => v ∈ e)).image f) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hj
    have hl := hrest e (Finset.mem_filter.mp he).1
    have hr := hcolor e' (Finset.mem_filter.mp he').1
    omega
  have hcard : ((C.filter (fun e => v ∈ e)).image f).card = touch C v := by
    unfold touch
    split_ifs with h
    · obtain ⟨e, he, hv⟩ := h
      have heq : (C.filter (fun e => v ∈ e)).image f = {k} := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨e', ⟨he', _⟩, rfl⟩
          exact hcolor e' he'
        · rintro rfl
          exact ⟨e, ⟨he, hv⟩, hcolor e he⟩
      rw [heq, Finset.card_singleton]
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨e, he, _⟩ := Finset.mem_image.mp hi
      exact h ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  conv_lhs => rw [← Finset.sdiff_union_of_subset hC, Finset.filter_union, Finset.image_union]
  rw [Finset.card_union_eq_card_add_card.mpr hdisjoint, hcard]

-- Removing the last color and restoring it are inverse operations on the edge set.
private theorem search_iff_fits (closed : Bool) (k : ℕ) (S : Finset (Edge n))
    (budget : Fin n → ℕ) : search closed k S budget = true ↔ ∃ f, Fits S closed budget k f := by
  induction k generalizing S budget with
  | zero =>
      rw [search, decide_eq_true_eq]
      constructor
      · rintro rfl
        exact ⟨fun _ => 0, by simp [Fits]⟩
      · rintro ⟨f, hbound, _, _⟩
        exact Finset.eq_empty_iff_forall_notMem.mpr fun e he => Nat.not_lt_zero _ (hbound e he)
  | succ k ih =>
      rw [search, decide_eq_true_eq]
      constructor
      · rintro ⟨C, hC, hgood, htouch, hsearch⟩
        have hsubset := Finset.mem_powerset.mp hC
        obtain ⟨g, hg, hlocal, hseq⟩ := (ih _ _).mp hsearch
        let f : Edge n → ℕ := fun e => if e ∈ C then k else g e
        have hagree (e : Edge n) (he : e ∈ S \ C) : f e = g e :=
          if_neg (Finset.mem_sdiff.mp he).2
        have hcolor (e : Edge n) (he : e ∈ C) : f e = k := if_pos he
        have hrest (e : Edge n) (he : e ∈ S \ C) : f e < k := by
          rw [hagree e he]
          exact hg e he
        have hclass (e : Edge n) (he : e ∈ S) : f e = k ↔ e ∈ C := by
          refine ⟨fun hf => ?_, hcolor e⟩
          by_contra h
          exact (hrest e (Finset.mem_sdiff.mpr ⟨he, h⟩)).ne hf
        refine ⟨f, ?_, ?_, ?_⟩
        · intro e he
          by_cases hc : e ∈ C
          · rw [hcolor e hc]
            exact Nat.lt_succ_self k
          · exact (hrest e (Finset.mem_sdiff.mpr ⟨he, hc⟩)).trans (Nat.lt_succ_self k)
        · intro v
          have himage : ((S \ C).filter (fun e => v ∈ e)).image f =
              ((S \ C).filter (fun e => v ∈ e)).image g := by
            apply Finset.image_congr
            intro e he
            exact hagree e (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1
          rw [palette_split hsubset hcolor hrest v, himage]
          have hlocalV := hlocal v
          change _ ≤ budget v - touch C v at hlocalV
          have := htouch v
          omega
        · intro a b c d habcd h₁ h₂ h₃ ⟨heq₁, heq₂⟩
          by_cases hc₁ : s(a,b) ∈ C
          · have hc₂ := (hclass _ h₂).mp (heq₁.symm.trans (hcolor _ hc₁))
            have hc₃ := (hclass _ h₃).mp (heq₂.symm.trans (hcolor _ hc₂))
            exact hgood a b c d habcd hc₁ hc₂ hc₃
          · have hc₂ : s(b,c) ∉ C := fun hc => hc₁ ((hclass _ h₁).mp (heq₁.trans (hcolor _ hc)))
            have hc₃ : s(c,d) ∉ C := fun hc => hc₂ ((hclass _ h₂).mp (heq₂.trans (hcolor _ hc)))
            have hr₁ := Finset.mem_sdiff.mpr ⟨h₁, hc₁⟩
            have hr₂ := Finset.mem_sdiff.mpr ⟨h₂, hc₂⟩
            have hr₃ := Finset.mem_sdiff.mpr ⟨h₃, hc₃⟩
            rw [hagree _ hr₁, hagree _ hr₂] at heq₁
            rw [hagree _ hr₂, hagree _ hr₃] at heq₂
            exact hseq a b c d habcd hr₁ hr₂ hr₃ ⟨heq₁, heq₂⟩
      · rintro ⟨f, hbound, hlocal, hseq⟩
        let C := S.filter (fun e => f e = k)
        have hsubset : C ⊆ S := Finset.filter_subset _ _
        have hcolor (e : Edge n) (he : e ∈ C) : f e = k := (Finset.mem_filter.mp he).2
        have hrest (e : Edge n) (he : e ∈ S \ C) : f e < k := by
          obtain ⟨heS, heC⟩ := Finset.mem_sdiff.mp he
          have hne : f e ≠ k := fun heq => heC (Finset.mem_filter.mpr ⟨heS, heq⟩)
          have := hbound e heS
          omega
        have hbudget (v : Fin n) :
            (((S \ C).filter (fun e => v ∈ e)).image f).card + touch C v ≤ budget v := by
          rw [← palette_split hsubset hcolor hrest v]
          exact hlocal v
        refine ⟨C, Finset.mem_powerset.mpr hsubset, ?_, ?_, (ih _ _).mpr ⟨f, hrest, ?_, ?_⟩⟩
        · intro a b c d habcd h₁ h₂ h₃
          exact hseq a b c d habcd (hsubset h₁) (hsubset h₂) (hsubset h₃)
            ⟨(hcolor _ h₁).trans (hcolor _ h₂).symm, (hcolor _ h₂).trans (hcolor _ h₃).symm⟩
        · intro v
          have := hbudget v
          omega
        · intro v
          change _ ≤ budget v - touch C v
          have := hbudget v
          omega
        · intro a b c d habcd h₁ h₂ h₃
          exact hseq a b c d habcd (Finset.mem_sdiff.mp h₁).1
            (Finset.mem_sdiff.mp h₂).1 (Finset.mem_sdiff.mp h₃).1

-- Relabeling the colors that occur gives a coloring with at most one label per edge.
private theorem compress {G : Finset (Edge n)} {closed : Bool} {s k : ℕ}
    {f : Edge n → ℕ} (hf : Admissible G closed s k f) :
    ∃ g, Admissible G closed s (G.image f).card g := by
  let T := G.image f
  let label (i : ℕ) : ℕ := if hi : i ∈ T then (T.equivFin ⟨i, hi⟩).val else 0
  have hlabel {i : ℕ} (hi : i ∈ T) : label i = (T.equivFin ⟨i, hi⟩).val := dif_pos hi
  have hinj {i j : ℕ} (hi : i ∈ T) (hj : j ∈ T) (heq : label i = label j) : i = j := by
    rw [hlabel hi, hlabel hj] at heq
    exact congrArg Subtype.val (T.equivFin.injective (Fin.ext heq))
  refine ⟨label ∘ f, ?_, ?_, ?_⟩
  · intro e he
    have heT : f e ∈ T := Finset.mem_image_of_mem f he
    change label (f e) < T.card
    rw [hlabel heT]
    exact (T.equivFin ⟨f e, heT⟩).isLt
  · intro v
    rw [← Finset.image_image]
    exact Finset.card_image_le.trans (hf.2.1 v)
  · intro a b c d habcd h₁ h₂ h₃ ⟨heq₁, heq₂⟩
    have h₁T := Finset.mem_image_of_mem f h₁
    have h₂T := Finset.mem_image_of_mem f h₂
    have h₃T := Finset.mem_image_of_mem f h₃
    exact hf.2.2 a b c d habcd h₁ h₂ h₃ ⟨hinj h₁T h₂T heq₁, hinj h₂T h₃T heq₂⟩

private theorem mem_candidates_iff {G : Finset (Edge n)} {closed : Bool} {s k : ℕ} :
    k ∈ candidates n G closed s ↔ k ≤ G.card ∧ ∃ f, Admissible G closed s k f := by
  unfold candidates
  rw [Finset.mem_filter, Finset.mem_range, search_iff_fits]
  exact and_congr_left' Nat.lt_succ_iff

private theorem candidates_nonempty {G : Finset (Edge n)} {closed : Bool} {s k : ℕ}
    (hk : ∃ f, Admissible G closed s k f) : (candidates n G closed s).Nonempty := by
  obtain ⟨f, hf⟩ := hk
  exact ⟨(G.image f).card, mem_candidates_iff.mpr ⟨Finset.card_image_le, compress hf⟩⟩

end OMA.P_mo_283886

open OMA.S_mo_283886 OMA.P_mo_283886 in
theorem OMA.solution : type_of% @OMA.S_mo_283886.main := by
  intro n G closed s _ _
  let T := candidates n G closed s
  have hsolve : solve n G closed s = (if h : T.Nonempty then some (T.min' h) else none) := rfl
  rw [hsolve]
  constructor
  · constructor
    · intro hnone k hk
      have hT : T.Nonempty := candidates_nonempty hk
      simp [hT] at hnone
    · intro hnone
      split
      · rename_i hT
        obtain ⟨k, hk⟩ := hT
        exact (hnone k (mem_candidates_iff.mp hk).2).elim
      · rfl
  · intro k
    constructor
    · split
      · rename_i hT
        intro heq
        obtain rfl := Option.some.inj heq
        have hm := mem_candidates_iff.mp (Finset.min'_mem T hT)
        refine ⟨hm.2, fun j hj hjf => ?_⟩
        have hjT : j ∈ T := mem_candidates_iff.mpr ⟨hj.le.trans hm.1, hjf⟩
        exact (Finset.min'_le T j hjT).not_gt hj
      · simp
    · rintro ⟨hk, hleast⟩
      obtain ⟨l, hl⟩ := candidates_nonempty hk
      have hkl : k ≤ l := le_of_not_gt fun h => hleast l h (mem_candidates_iff.mp hl).2
      have hkT : k ∈ T := mem_candidates_iff.mpr ⟨hkl.trans (mem_candidates_iff.mp hl).1, hk⟩
      have hT : T.Nonempty := ⟨k, hkT⟩
      have hm : T.min' hT = k := by
        apply le_antisymm (Finset.min'_le T k hkT)
        exact le_of_not_gt fun h =>
          hleast _ h (mem_candidates_iff.mp (Finset.min'_mem T hT)).2
      rw [dif_pos hT, hm]
