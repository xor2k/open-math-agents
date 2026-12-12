import OMAStatements.S_mo_393256
import Mathlib.Data.List.Induction
import Mathlib.Data.Fin.Basic

namespace OMA.Mo393256

open OMA.S_mo_393256

private lemma sub_trans {V : Type} {a b c : V → Bool}
    (hab : sSubset a b) (hbc : sSubset b c) : sSubset a c :=
  fun v hv => hbc v (hab v hv)

private lemma strict_ne {V : Type} {a b : V → Bool} (h : sStrict a b) : a ≠ b := by
  rintro rfl
  obtain ⟨v, ht, hf⟩ := h.2
  simp [ht] at hf

private lemma strict_of_sub_ne {V : Type} {a b : V → Bool}
    (h : sSubset a b) (hne : a ≠ b) : sStrict a b := by
  refine ⟨h, ?_⟩
  by_contra hn
  apply hne
  funext v
  cases ha : a v with
  | true => exact (h v ha).symm
  | false =>
    cases hb : b v with
    | false => rfl
    | true => exact False.elim (hn ⟨v, hb, ha⟩)

private lemma strict_sub {V : Type} {a b c : V → Bool}
    (hab : sStrict a b) (hbc : sSubset b c) : sStrict a c := by
  obtain ⟨v, hb, ha⟩ := hab.2
  exact ⟨sub_trans hab.1 hbc, v, hbc v hb, ha⟩

private lemma desc_pair {V : Type} :
    ∀ c : List (V → Bool), IsStrictDesc c ↔ c.Pairwise (fun a b => sStrict b a)
  | [] => by simp [IsStrictDesc]
  | [a] => by simp [IsStrictDesc]
  | a :: b :: t => by
    change (sStrict b a ∧ IsStrictDesc (b :: t)) ↔ _
    rw [List.pairwise_cons, desc_pair (b :: t)]
    constructor
    · rintro ⟨h, ht⟩
      refine ⟨?_, ht⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact strict_sub ((List.pairwise_cons.mp ht).1 x hx) h.1
    · exact fun ⟨h, ht⟩ => ⟨h _ (by simp), ht⟩

private lemma last_append {V : Type} :
    ∀ (c : List (V → Bool)) (a : V → Bool), chainLast (c ++ [a]) = some a
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: t, a => last_append (b :: t) a

private lemma last_split {V : Type} {c : List (V → Bool)} (hc : c ≠ []) :
    ∃ t a, c = t ++ [a] := by
  induction c using List.reverseRecOn with
  | nil => exact (hc rfl).elim
  | append_singleton t a ih => exact ⟨t, a, rfl⟩

private lemma open_min {V : Type} {K : SimpComplex V} {a : V → Bool}
    {c : List (V → Bool)} (h : InOpenDual K a c) :
    a ∈ c ∧ InClosedDual K a c := by
  obtain ⟨t, b, rfl⟩ := last_split h.1.1
  have he := h.2
  rw [last_append] at he
  cases Option.some.inj he
  refine ⟨by simp, h.1, ?_⟩
  have hp := (List.pairwise_append.mp ((desc_pair _).mp h.1.2.2)).2.2
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact (hp x hx _ (by simp)).1
  · have hx' := List.mem_singleton.mp hx
    subst x
    exact fun _ hv => hv

private lemma part1 (V : Type) (K : SimpComplex V) :
    (∀ σ c, InOpenDual K σ c → InClosedDual K σ c) ∧
    (∀ σ c, InDualBdry K σ c → InClosedDual K σ c) ∧
    (∀ σ c, ¬ (InOpenDual K σ c ∧ InDualBdry K σ c)) ∧
    (∀ σ c, InClosedDual K σ c → ¬ InDualBdry K σ c → InOpenDual K σ c) ∧
    (∀ c, IsSdSimplex K c →
      ∃ σ, K.mem σ ∧ InOpenDual K σ c ∧ ∀ σ', InOpenDual K σ' c → σ' = σ) ∧
    (∀ σ c, InDualBdry K σ c ↔ ∃ τ, K.mem τ ∧ sStrict σ τ ∧ InClosedDual K τ c) ∧
    (∀ (eqb : V → V → Bool), (∀ x y, eqb x y = true ↔ x = y) →
      ∀ σ c, IsSdSimplex K c →
        (InClosedDual K σ c ↔ ∀ v, σ v = true → InClosedDual K (eqb v) c)) ∧
    (∀ σ, K.mem σ →
      (∀ c, InDualBdry K σ c → InOpenDual K σ (c ++ [σ])) ∧
      (∀ c, InOpenDual K σ c → c = [σ] ∨ ∃ c', InDualBdry K σ c' ∧ c = c' ++ [σ])) := by
  refine ⟨fun _ _ h => (open_min h).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ c h
    exact ⟨h.1, fun τ ht => (h.2 τ ht).1⟩
  · rintro σ c ⟨ho, hb⟩
    exact strict_ne (hb.2 σ (open_min ho).1) rfl
  · intro σ c hc hb
    obtain ⟨t, a, rfl⟩ := last_split hc.1.1
    have ho : InOpenDual K a (t ++ [a]) := ⟨hc.1, last_append t a⟩
    have he : σ = a := by
      by_contra hn
      have hs := strict_of_sub_ne (hc.2 a (open_min ho).1) hn
      exact hb ⟨hc.1, fun τ hτ => strict_sub hs ((open_min ho).2.2 τ hτ)⟩
    subst σ
    exact ho
  · intro c hc
    obtain ⟨t, a, rfl⟩ := last_split hc.1
    have ho : InOpenDual K a (t ++ [a]) := ⟨hc, last_append t a⟩
    exact ⟨a, hc.2.1 a (open_min ho).1, ho,
      fun b h => Option.some.inj (h.2.symm.trans ho.2)⟩
  · intro σ c
    constructor
    · intro h
      obtain ⟨t, a, rfl⟩ := last_split h.1.1
      have ho : InOpenDual K a (t ++ [a]) := ⟨h.1, last_append t a⟩
      have hm := (open_min ho).1
      exact ⟨a, h.1.2.1 a hm, h.2 a hm, (open_min ho).2⟩
    · rintro ⟨a, _, hs, hc⟩
      exact ⟨hc.1, fun τ ht => strict_sub hs (hc.2 τ ht)⟩
  · intro eqb he σ c hsd
    constructor
    · intro h v hv
      refine ⟨hsd, fun τ ht x hx => ?_⟩
      rw [← (he v x).mp hx]
      exact h.2 τ ht v hv
    · intro h
      exact ⟨hsd, fun τ ht v hv => (h v hv).2 τ ht v ((he v v).mpr rfl)⟩
  · intro σ hσ
    constructor
    · intro c h
      refine ⟨⟨by simp, ?_, (desc_pair _).mpr ?_⟩, last_append c σ⟩
      · intro τ ht
        rcases List.mem_append.mp ht with ht | ht
        · exact h.1.2.1 τ ht
        · simpa using (List.mem_singleton.mp ht ▸ hσ : K.mem τ)
      · refine List.pairwise_append.mpr ⟨(desc_pair _).mp h.1.2.2, by simp, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton.mp hb]
        exact h.2 a ha
    · intro c h
      obtain ⟨t, a, rfl⟩ := last_split h.1.1
      have he := h.2
      rw [last_append] at he
      cases Option.some.inj he
      by_cases ht : t = []
      · subst t
        exact Or.inl rfl
      · have hp := List.pairwise_append.mp ((desc_pair _).mp h.1.2.2)
        exact Or.inr ⟨t, ⟨⟨ht, fun x hx => h.1.2.1 x (List.mem_append_left _ hx),
          (desc_pair _).mpr hp.1⟩, fun x hx => hp.2.2 x hx _ (by simp)⟩, rfl⟩

private lemma union_diff {V : Type} {σ τ : V → Bool} (h : sSubset σ τ) :
    sUnion σ (sDiff τ σ) = τ := by
  funext v
  cases hσ : σ v with
  | true => simpa [sUnion, hσ] using (h v hσ).symm
  | false => simp [sUnion, sDiff, hσ]

private lemma diff_union {V : Type} {σ η : V → Bool} (h : sDisjoint σ η) :
    sDiff (sUnion σ η) σ = η := by
  funext v
  cases hσ : σ v with
  | true => simpa [sDiff, hσ] using (h v hσ).symm
  | false => simp [sUnion, sDiff, hσ]

private lemma strict_diff {V : Type} {σ a b : V → Bool}
    (hσb : sSubset σ b) (h : sStrict b a) :
    sStrict (sDiff b σ) (sDiff a σ) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    cases hσ : σ v with
    | false => simpa [sDiff, hσ] using h.1 v (by simpa [sDiff, hσ] using hv)
    | true => simp [sDiff, hσ] at hv
  · obtain ⟨v, ha, hb⟩ := h.2
    have hσ : σ v = false := by
      cases hσ : σ v with
      | false => rfl
      | true => have := hσb v hσ; simp_all
    exact ⟨v, by simp [sDiff, ha, hσ], by simp [sDiff, hb]⟩

private lemma strict_union {V : Type} {σ a b : V → Bool}
    (hσa : sDisjoint σ a) (h : sStrict b a) :
    sStrict (sUnion σ b) (sUnion σ a) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    cases hσ : σ v with
    | false => simpa [sUnion, hσ] using h.1 v (by simpa [sUnion, hσ] using hv)
    | true => simp [sUnion, hσ]
  · obtain ⟨v, ha, hb⟩ := h.2
    have hσ : σ v = false := by
      cases hσ : σ v with
      | false => rfl
      | true => have := hσa v hσ; simp_all
    exact ⟨v, by simp [sUnion, ha], by simp [sUnion, hσ, hb]⟩

private lemma union_coface {V : Type} {σ η : V → Bool}
    (hd : sDisjoint σ η) (hn : sNonempty η) : sStrict σ (sUnion σ η) := by
  obtain ⟨v, hv⟩ := hn
  have hσ : σ v = false := by
    cases hσ : σ v with
    | false => rfl
    | true => have := hd v hσ; simp_all
  exact ⟨fun x hx => by simp [sUnion, hx], v, by simp [sUnion, hv], hσ⟩

private lemma diff_mem_link {V : Type} {K : SimpComplex V} {σ τ : V → Bool}
    (hm : K.mem τ) (hs : sStrict σ τ) : (linkComplex K σ).mem (sDiff τ σ) := by
  refine ⟨K.down_closed hm ?_ ?_, ?_, ?_⟩
  · obtain ⟨v, ht, hf⟩ := hs.2
    exact ⟨v, by simp [sDiff, ht, hf]⟩
  · intro v hv
    simp only [sDiff, Bool.and_eq_true, Bool.not_eq_true'] at hv
    exact hv.1
  · intro v hv
    simp [sDiff, hv]
  · simpa only [union_diff hs.1] using hm

private lemma desc_map {V W : Type} (f : (V → Bool) → (W → Bool)) :
    ∀ {c : List (V → Bool)}, IsStrictDesc c →
      (∀ a b, a ∈ c → b ∈ c → sStrict b a → sStrict (f b) (f a)) →
      IsStrictDesc (c.map f)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: t, h, hf =>
    ⟨hf a b (by simp) (by simp) h.1,
     desc_map f h.2 (fun x y hx hy => hf x y (List.mem_cons_of_mem _ hx)
       (List.mem_cons_of_mem _ hy))⟩

private lemma sd_map {V W : Type} {K : SimpComplex V} {L : SimpComplex W}
    {c : List (V → Bool)} {f : (V → Bool) → (W → Bool)} (h : IsSdSimplex K c)
    (hm : ∀ a, K.mem a → L.mem (f a))
    (hf : ∀ a b, K.mem a → K.mem b → sStrict b a → sStrict (f b) (f a)) :
    IsSdSimplex L (c.map f) := by
  refine ⟨by simp [h.1], ?_, desc_map f h.2.2 ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hm b (h.2.1 b hb)
  · intro a b ha hb hs
    exact hf a b (h.2.1 a ha) (h.2.1 b hb) hs

private lemma map_fix {α : Type} {l : List α} {f : α → α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l :=
  calc
    l.map f = l.map id := List.map_congr_left h
    _ = l := List.map_id l

private lemma dual_sd {V : Type} {K : SimpComplex V} {σ : V → Bool}
    {c : List (V → Bool)} (h : InDualBdry K σ c) :
    IsSdSimplex (linkComplex K σ) (dualToLink σ c) := by
  refine ⟨by simpa [dualToLink] using h.1.1, ?_, desc_map _ h.1.2.2 ?_⟩
  · intro a ha
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ha
    exact diff_mem_link (h.1.2.1 τ hτ) (h.2 τ hτ)
  · intro a b _ hb hs
    exact strict_diff (h.2 b hb).1 hs

private lemma sd_dual {V : Type} {K : SimpComplex V} {σ : V → Bool}
    {c : List (V → Bool)} (h : IsSdSimplex (linkComplex K σ) c) :
    InDualBdry K σ (linkToDual σ c) := by
  refine ⟨sd_map h (fun a ha => ha.2.2) (fun a b ha _ hs => strict_union ha.2.1 hs), ?_⟩
  intro a ha
  obtain ⟨η, hη, rfl⟩ := List.mem_map.mp ha
  have hm := h.2.1 η hη
  exact union_coface hm.2.1 (K.nonempty _ hm.1)

private lemma dual_roundtrip {V : Type} {K : SimpComplex V} {σ : V → Bool}
    {c : List (V → Bool)} (h : InDualBdry K σ c) :
    linkToDual σ (dualToLink σ c) = c := by
  rw [linkToDual, dualToLink, List.map_map]
  exact map_fix (fun τ hτ => union_diff (h.2 τ hτ).1)

private lemma link_roundtrip {V : Type} {K : SimpComplex V} {σ : V → Bool}
    {c : List (V → Bool)} (h : IsSdSimplex (linkComplex K σ) c) :
    dualToLink σ (linkToDual σ c) = c := by
  rw [dualToLink, linkToDual, List.map_map]
  exact map_fix (fun η hη => diff_union (h.2.1 η hη).2.1)

private lemma part2 (V : Type) (K : SimpComplex V) (σ : V → Bool) (hσ : K.mem σ) :
    (∀ c, InDualBdry K σ c → IsSdSimplex (linkComplex K σ) (dualToLink σ c)) ∧
    (∀ c, IsSdSimplex (linkComplex K σ) c → InDualBdry K σ (linkToDual σ c)) ∧
    (∀ c, InDualBdry K σ c → linkToDual σ (dualToLink σ c) = c) ∧
    (∀ c, IsSdSimplex (linkComplex K σ) c → dualToLink σ (linkToDual σ c) = c) ∧
    (∀ c,
      (IsSdSimplex K c ∧ (∀ τ, τ ∈ c → τ ≠ σ) ∧
        ∃ c_hi c_lo, c = c_hi ++ c_lo ∧ IsSdSimplex K (c_hi ++ σ :: c_lo)) ↔
      (∃ c_hi c_lo, c = c_hi ++ c_lo ∧ (c_hi ≠ [] ∨ c_lo ≠ []) ∧
        (c_hi = [] ∨ InDualBdry K σ c_hi) ∧
        (c_lo = [] ∨ InSdBdry K σ c_lo))) := by
  refine ⟨fun _ => dual_sd, fun _ => sd_dual, fun _ => dual_roundtrip, fun _ => link_roundtrip, ?_⟩
  intro c
  constructor
  · rintro ⟨hc, _, l, r, rfl, hj⟩
    have hp := List.pairwise_append.mp ((desc_pair _).mp hj.2.2)
    have hq := List.pairwise_cons.mp hp.2.1
    have hn : l ≠ [] ∨ r ≠ [] := by
      by_cases hl : l = []
      · exact Or.inr (fun hr => hc.1 (List.append_eq_nil_iff.mpr ⟨hl, hr⟩))
      · exact Or.inl hl
    refine ⟨l, r, rfl, hn, ?_, ?_⟩
    · by_cases he : l = []
      · exact Or.inl he
      · exact Or.inr ⟨⟨he, fun a ha => hj.2.1 a (List.mem_append_left _ ha),
          (desc_pair _).mpr hp.1⟩, fun a ha => hp.2.2 a ha σ (by simp)⟩
    · by_cases he : r = []
      · exact Or.inl he
      · exact Or.inr ⟨⟨he, fun a ha => hj.2.1 a
          (List.mem_append_right _ (List.mem_cons_of_mem _ ha)), (desc_pair _).mpr hq.2⟩,
          hq.1⟩
  · rintro ⟨l, r, rfl, hn, hl, hr⟩
    have left : l.Pairwise (fun a b => sStrict b a) ∧
        ∀ a ∈ l, K.mem a ∧ sStrict σ a := by
      rcases hl with rfl | h
      · simp
      · exact ⟨(desc_pair _).mp h.1.2.2, fun a ha => ⟨h.1.2.1 a ha, h.2 a ha⟩⟩
    have right : r.Pairwise (fun a b => sStrict b a) ∧
        ∀ a ∈ r, K.mem a ∧ sStrict a σ := by
      rcases hr with rfl | h
      · simp
      · exact ⟨(desc_pair _).mp h.1.2.2, fun a ha => ⟨h.1.2.1 a ha, h.2 a ha⟩⟩
    have cross : ∀ a ∈ l, ∀ b ∈ r, sStrict b a :=
      fun a ha b hb => strict_sub (right.2 b hb).2 (left.2 a ha).2.1
    have hne : l ++ r ≠ [] := by
      intro he
      obtain ⟨hl, hr⟩ := List.append_eq_nil_iff.mp he
      exact hn.elim (fun h => h hl) (fun h => h hr)
    refine ⟨⟨hne, ?_, (desc_pair _).mpr
      (List.pairwise_append.mpr ⟨left.1, right.1, cross⟩)⟩, ?_, l, r, rfl,
      ⟨by simp, ?_, (desc_pair _).mpr ?_⟩⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (left.2 a ha).1
      · exact (right.2 a ha).1
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (strict_ne (left.2 a ha).2).symm
      · exact strict_ne (right.2 a ha).2
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (left.2 a ha).1
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact hσ
        · exact (right.2 a ha).1
    · refine List.pairwise_append.mpr ⟨left.1, List.pairwise_cons.mpr
        ⟨fun a ha => (right.2 a ha).2, right.1⟩, ?_⟩
      intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (left.2 a ha).2
      · exact cross a ha b hb

private lemma edge_mem {V : Type} (L : SimpComplex V) :
    (doubleSuspComplex L).mem doubleSuspEdge := by
  refine ⟨⟨Sum.inl false, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, h⟩
    cases h
  · intro _
    refine ⟨⟨Sum.inl false, rfl⟩, ?_, ?_⟩
    · rintro ⟨_, h⟩
      cases h
    · rintro ⟨v, hv⟩
      cases hv

private lemma embed_mem {V : Type} (L : SimpComplex V) {η : V → Bool} (hη : L.mem η) :
    (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem (embedInDoubleSusp η) := by
  obtain ⟨v, hv⟩ := L.nonempty η hη
  refine ⟨⟨⟨Sum.inr (Sum.inr v), hv⟩, ?_, ?_⟩, ?_,
    ⟨⟨Sum.inl false, rfl⟩, ?_, ?_⟩⟩
  · rintro ⟨h, _⟩
    cases h
  · intro _
    refine ⟨⟨Sum.inr v, hv⟩, ?_, fun _ => hη⟩
    rintro ⟨h, _⟩
    cases h
  · rintro (b | b | x) hx
    · rfl
    · rfl
    · cases hx
  · rintro ⟨_, h⟩
    cases h
  · intro _
    refine ⟨⟨Sum.inl false, rfl⟩, ?_, fun _ => hη⟩
    rintro ⟨_, h⟩
    cases h

private lemma embed_proj {V : Type} (L : SimpComplex V)
    {τ : Sum Bool (Sum Bool V) → Bool}
    (h : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ) :
    embedInDoubleSusp (projFromDoubleSusp τ) = τ := by
  have hout : τ (Sum.inl true) = false := by
    cases ht : τ (Sum.inl true) with
    | false => rfl
    | true => exact (h.2.2.2.1 ⟨rfl, by simpa [sUnion, doubleSuspEdge] using ht⟩).elim
  have hin : τ (Sum.inr (Sum.inl true)) = false := by
    cases ht : τ (Sum.inr (Sum.inl true)) with
    | false => rfl
    | true =>
      have hm := h.2.2.2.2 ⟨Sum.inl false, rfl⟩
      exact (hm.2.1 ⟨rfl, by simpa [sUnion, doubleSuspEdge] using ht⟩).elim
  funext x
  rcases x with (b | b | v)
  · cases b
    · exact (h.2.1 (Sum.inl false) rfl).symm
    · exact hout.symm
  · cases b
    · exact (h.2.1 (Sum.inr (Sum.inl false)) rfl).symm
    · exact hin.symm
  · rfl

private lemma proj_mem {V : Type} (L : SimpComplex V)
    {τ : Sum Bool (Sum Bool V) → Bool}
    (h : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ) :
    L.mem (projFromDoubleSusp τ) := by
  obtain ⟨x, hx⟩ := h.1.1
  rw [← embed_proj L h] at hx
  rcases x with (b | b | v)
  · cases hx
  · cases hx
  · exact (h.1.2.2 ⟨Sum.inr v, hx⟩).2.2 ⟨v, hx⟩

private lemma strict_embed {V : Type} {a b : V → Bool} (h : sStrict a b) :
    sStrict (embedInDoubleSusp a) (embedInDoubleSusp b) := by
  obtain ⟨v, hb, ha⟩ := h.2
  refine ⟨?_, Sum.inr (Sum.inr v), hb, ha⟩
  rintro (x | x | x) hx
  · cases hx
  · cases hx
  · exact h.1 x hx

private lemma strict_proj {V : Type} (L : SimpComplex V) {a b : Sum Bool (Sum Bool V) → Bool}
    (ha : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem a)
    (hb : (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem b) (h : sStrict a b) :
    sStrict (projFromDoubleSusp a) (projFromDoubleSusp b) := by
  refine strict_of_sub_ne (fun v hv => h.1 (Sum.inr (Sum.inr v)) hv) ?_
  intro he
  exact strict_ne h ((embed_proj L ha).symm.trans ((congrArg embedInDoubleSusp he).trans
    (embed_proj L hb)))

private lemma part3 (V : Type) (L : SimpComplex V) :
    (doubleSuspComplex L).mem doubleSuspEdge ∧
    (∀ η, L.mem η → (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem (embedInDoubleSusp η)) ∧
    (∀ τ, (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ → L.mem (projFromDoubleSusp τ)) ∧
    (∀ η : V → Bool, projFromDoubleSusp (embedInDoubleSusp η) = η) ∧
    (∀ τ, (linkComplex (doubleSuspComplex L) doubleSuspEdge).mem τ →
      embedInDoubleSusp (projFromDoubleSusp τ) = τ) ∧
    (∀ c, InDualBdry (doubleSuspComplex L) doubleSuspEdge c →
      IsSdSimplex L ((dualToLink doubleSuspEdge c).map projFromDoubleSusp)) ∧
    (∀ c, IsSdSimplex L c →
      InDualBdry (doubleSuspComplex L) doubleSuspEdge
        (linkToDual doubleSuspEdge (c.map embedInDoubleSusp))) ∧
    (∀ c, IsSdSimplex L c →
      ((dualToLink doubleSuspEdge
        (linkToDual doubleSuspEdge (c.map embedInDoubleSusp))).map projFromDoubleSusp) = c) ∧
    (∀ c, InDualBdry (doubleSuspComplex L) doubleSuspEdge c →
      linkToDual doubleSuspEdge
        (((dualToLink doubleSuspEdge c).map projFromDoubleSusp).map embedInDoubleSusp) = c) := by
  have emb : ∀ {c}, IsSdSimplex L c →
      IsSdSimplex (linkComplex (doubleSuspComplex L) doubleSuspEdge) (c.map embedInDoubleSusp) :=
    fun h => sd_map h (fun _ => embed_mem L) (fun _ _ _ _ => strict_embed)
  refine ⟨edge_mem L, fun _ => embed_mem L, fun _ => proj_mem L, fun _ => rfl,
    fun _ => embed_proj L, ?_, fun _ h => sd_dual (emb h), ?_, ?_⟩
  · intro c h
    exact sd_map (dual_sd h) (fun _ => proj_mem L) (fun _ _ ha hb hs => strict_proj L hb ha hs)
  · intro c h
    rw [link_roundtrip (emb h), List.map_map]
    exact map_fix (fun _ _ => rfl)
  · intro c h
    rw [List.map_map]
    have hm : (dualToLink doubleSuspEdge c).map (embedInDoubleSusp ∘ projFromDoubleSusp) =
        dualToLink doubleSuspEdge c := map_fix (fun a ha => embed_proj L ((dual_sd h).2.1 a ha))
    rw [hm]
    exact dual_roundtrip h

private lemma fin_cover : ∀ a b c x : Fin 3,
    a ≠ b → a ≠ c → b ≠ c → x = a ∨ x = b ∨ x = c := by decide

private lemma part4 :
    (∀ v : Fin 3,
        bdDelta2.mem (fin3Single v) ∧
        ∀ η, (linkComplex bdDelta2 (fin3Single v)).mem η ↔
          ∃ w : Fin 3, w ≠ v ∧ η = fin3Single w) ∧
    (∀ e : Fin 3 → Bool, bdDelta2.mem e → (∃ u v : Fin 3, u ≠ v ∧ e u = true ∧ e v = true) →
      ∀ η, ¬ (linkComplex bdDelta2 e).mem η) := by
  have single_mem : ∀ v : Fin 3, bdDelta2.mem (fin3Single v) := by
    intro v
    obtain ⟨z, hz, _⟩ := Fin.exists_ne_and_ne_of_two_lt v v (by decide)
    exact ⟨⟨v, by simp [fin3Single]⟩, z, by simp [fin3Single, hz]⟩
  constructor
  · intro v
    refine ⟨single_mem v, fun η => ?_⟩
    constructor
    · rintro ⟨hm, hd, hu⟩
      obtain ⟨w, hw⟩ := hm.1
      obtain ⟨z, hz⟩ := hu.2
      have hv : η v = false := hd v (by simp [fin3Single])
      have hwv : w ≠ v := by
        rintro rfl
        simp [hw] at hv
      have hzv : z ≠ v := by
        rintro rfl
        simp [sUnion, fin3Single] at hz
      have hzw : z ≠ w := by
        rintro rfl
        simp [sUnion, hw] at hz
      have hzη : η z = false := by
        simpa [sUnion, fin3Single, hzv] using hz
      refine ⟨w, hwv, ?_⟩
      funext x
      rcases fin_cover w v z x hwv hzw.symm hzv.symm with hx | hx | hx
      · simp [hx, fin3Single, hw]
      · simp [hx, fin3Single, hv, hwv.symm]
      · simp [hx, fin3Single, hzη, hzw]
    · rintro ⟨w, hwv, rfl⟩
      obtain ⟨z, hzv, hzw⟩ := Fin.exists_ne_and_ne_of_two_lt v w (by decide)
      refine ⟨single_mem w, ?_, ⟨⟨v, by simp [sUnion, fin3Single]⟩, z, ?_⟩⟩
      · intro a ha
        have he : a = v := by simpa [fin3Single] using ha
        simp [he, fin3Single, hwv.symm]
      · simp [sUnion, fin3Single, hzv, hzw]
  · rintro e _ ⟨u, v, huv, heu, hev⟩ η ⟨hm, hd, hu⟩
    obtain ⟨w, hw⟩ := hm.1
    obtain ⟨z, hz⟩ := hu.2
    have hwu : w ≠ u := fun h => by simpa [hw] using hd w (h.symm ▸ heu)
    have hwv : w ≠ v := fun h => by simpa [hw] using hd w (h.symm ▸ hev)
    rcases fin_cover u v w z huv hwu.symm hwv.symm with h | h | h
    · simp [h, sUnion, heu] at hz
    · simp [h, sUnion, hev] at hz
    · simp [h, sUnion, hw] at hz

end OMA.Mo393256

theorem OMA.solution : type_of% @OMA.S_mo_393256.main :=
  ⟨OMA.Mo393256.part1, OMA.Mo393256.part2, OMA.Mo393256.part3, OMA.Mo393256.part4⟩
