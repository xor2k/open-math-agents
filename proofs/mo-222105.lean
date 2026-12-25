import OMAStatements.S_mo_222105
import Mathlib

namespace OMA_Helpers
open Cardinal Ordinal OMA.S_mo_222105

lemma isCof_map {a b : Set Cardinal.{0}} (h : b ⊆ a) (ha : ∀ c ∈ a, c.IsRegular)
    (D : Ultrafilter b) (l : Cardinal.{0}) :
    IsCof a (D.map (Set.inclusion h)) l ↔ IsCof b D l := by
  classical
  have hlt : ∀ f g, LtMod a (D.map (Set.inclusion h)) f g ↔
      LtMod b D (f ∘ Set.inclusion h) (g ∘ Set.inclusion h) := fun f g => Iff.rfl
  let E : (b → Ordinal.{0}) → a → Ordinal.{0} :=
    fun f c => if hc : c.1 ∈ b then f ⟨c.1, hc⟩ else 0
  have hE : ∀ f, E f ∘ Set.inclusion h = f := by
    intro f
    funext c
    simp [E]
  have hEp : ∀ f, InProd b f → InProd a (E f) := by
    intro f hf c
    by_cases hc : c.1 ∈ b
    · simpa [E, hc] using hf ⟨c.1, hc⟩
    · have := (ha c.1 c.2).pos
      simp only [E, hc, dif_neg, not_false_eq_true]
      rw [Cardinal.lt_ord]
      simpa using this
  have hR : ∀ f, InProd a f → InProd b (f ∘ Set.inclusion h) :=
    fun f hf c => hf (Set.inclusion h c)
  constructor
  · rintro ⟨hl, F, h1, h2, h3⟩
    refine ⟨hl, fun i => F i ∘ Set.inclusion h, fun i hi => hR _ (h1 i hi),
      fun i j hij hj => (hlt _ _).1 (h2 i j hij hj), fun g hg => ?_⟩
    obtain ⟨i, hi, hh⟩ := h3 (E g) (hEp g hg)
    refine ⟨i, hi, ?_⟩
    rw [hlt, hE] at hh
    exact hh
  · rintro ⟨hl, F, h1, h2, h3⟩
    refine ⟨hl, fun i => E (F i), fun i hi => hEp _ (h1 i hi), fun i j hij hj => ?_,
      fun g hg => ?_⟩
    · rw [hlt, hE, hE]
      exact h2 i j hij hj
    · obtain ⟨i, hi, hh⟩ := h3 _ (hR g hg)
      refine ⟨i, hi, ?_⟩
      rw [hlt, hE]
      exact hh

lemma pcf_mono {a b : Set Cardinal.{0}} (h : b ⊆ a) (ha : ∀ c ∈ a, c.IsRegular) :
    pcf b ⊆ pcf a := by
  rintro l ⟨D, hD⟩
  exact ⟨_, (isCof_map h ha D l).2 hD⟩

lemma mem_pcf_of_large {a b : Set Cardinal.{0}} (h : b ⊆ a) (ha : ∀ c ∈ a, c.IsRegular)
    (D : Ultrafilter a) (l : Cardinal.{0}) (hD : IsCof a D l)
    (hb : {x : a | x.1 ∈ b} ∈ D) : l ∈ pcf b := by
  have hr : Set.range (Set.inclusion h) ∈ D := by
    rw [Set.range_inclusion]
    exact hb
  refine ⟨D.comap (Set.inclusion_injective h) hr, (isCof_map h ha _ l).1 ?_⟩
  have : (D.comap (Set.inclusion_injective h) hr).map (Set.inclusion h) = D := by
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map, Ultrafilter.coe_comap]
    exact Filter.map_comap_of_mem hr
  rw [this]
  exact hD

lemma pcf_cover {a b c : Set Cardinal.{0}} (ha : ∀ c ∈ a, c.IsRegular) (hb : b ⊆ a) (hc : c ⊆ a)
    (h : a ⊆ b ∪ c) : pcf a ⊆ pcf b ∪ pcf c := by
  rintro l ⟨D, hD⟩
  have : {x : a | x.1 ∈ b} ∪ {x : a | x.1 ∈ c} ∈ D := by
    have e : {x : a | x.1 ∈ b} ∪ {x : a | x.1 ∈ c} = Set.univ :=
      Set.eq_univ_of_forall fun x => h x.2
    rw [e]
    exact Filter.univ_mem
  rcases Ultrafilter.union_mem_iff.1 this with h1 | h1
  · exact Or.inl (mem_pcf_of_large hb ha D l hD h1)
  · exact Or.inr (mem_pcf_of_large hc ha D l hD h1)

lemma pcf_singleton {x : Cardinal.{0}} (hx : x.IsRegular) : pcf {x} ⊆ {x} := by
  rintro l ⟨D, hl, F, h1, h2, h3⟩
  let p : ({x} : Set Cardinal.{0}) := ⟨x, rfl⟩
  have hlt : ∀ f g, LtMod {x} D f g → f p < g p := by
    intro f g hfg
    obtain ⟨c, hc⟩ := Filter.Eventually.exists hfg
    have : c = p := Subsingleton.elim _ _
    rwa [this] at hc
  apply le_antisymm
  · rw [← Cardinal.ord_le_ord]
    by_contra hcon
    push Not at hcon
    have key : ∀ i, i < l.ord → i ≤ F i p := by
      intro i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        intro hi
        by_contra hc
        push Not at hc
        exact absurd (ih _ hc (hc.trans hi)) (not_le.2 (hlt _ _ (h2 _ _ hc hi)))
    exact absurd (key _ hcon) (not_le.2 (h1 _ hcon p))
  · by_contra hcon
    push Not at hcon
    let G : l.ord.ToType → Ordinal.{0} := fun i => F (Ordinal.ToType.mk.symm i).1 p
    have hs : (⨆ i, G i) < x.ord := by
      apply Ordinal.iSup_lt_of_lt_cof
      · rw [hx.cof_ord]
        simpa using hcon
      · intro i
        exact h1 _ (Ordinal.ToType.mk.symm i).2 p
    obtain ⟨i, hi, hh⟩ := h3 (fun _ => ⨆ i, G i) (by
      rintro ⟨c, hc⟩
      obtain rfl : c = x := hc
      exact hs)
    have h4 := hlt _ _ hh
    have h6 := Ordinal.le_iSup G (Ordinal.ToType.mk ⟨i, hi⟩)
    have h7 : G (Ordinal.ToType.mk ⟨i, hi⟩) = F i p := by
      simp only [G, OrderIso.symm_apply_apply]
    rw [h7] at h6
    exact absurd h4 (not_lt.2 h6)

lemma nonempty_of_failure {a : Set Cardinal.{0}} (h : Failure a) : a.Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty] at hn
  subst hn
  apply h.2.2
  convert Set.countable_empty
  ext l
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨D, -⟩
  obtain ⟨x, -⟩ := D.nonempty_of_mem Filter.univ_mem
  exact x.2

lemma bdd {a : Set Cardinal.{0}} (h : a.Countable) : BddAbove a := by
  have := h.to_subtype
  exact Cardinal.bddAbove_of_small

lemma extension {a : Set Cardinal.{0}} (h : Failure a) :
    ∃ a', a ⊆ a' ∧ (∀ c ∈ a', c ∉ a → ∀ d ∈ a, d < c) ∧ (∀ c ∈ a', ∃ d ∈ a', c < d) ∧
        Failure a' ∧ pcf a ⊆ pcf a' ∧ ¬ AlephFixed (sSup a') := by
  have hb := bdd h.1
  obtain ⟨c0, hc0⟩ := nonempty_of_failure h
  have hinf : ℵ₀ ≤ sSup a := (h.2.1 c0 hc0).aleph0_le.trans (le_csSup hb hc0)
  obtain ⟨α, hα⟩ : ∃ α, ℵ_ α = sSup a := by
    have : sSup a ∈ Set.range Cardinal.aleph := by
      rw [Cardinal.range_aleph]; exact hinf
    exact this
  let t : ℕ → Cardinal.{0} := fun n => ℵ_ (Order.succ (α + n))
  have ht : ∀ n, ∀ d ∈ a, d < t n := by
    intro n d hd
    refine (le_csSup hb hd).trans_lt ?_
    rw [← hα]
    apply Cardinal.aleph_lt_aleph.2
    exact Order.lt_succ_of_le le_self_add
  have hreg : ∀ c ∈ a ∪ Set.range t, c.IsRegular := by
    rintro c (hc | ⟨n, rfl⟩)
    · exact h.2.1 c hc
    · exact Cardinal.isRegular_aleph_succ _
  have hsub : pcf a ⊆ pcf (a ∪ Set.range t) := pcf_mono Set.subset_union_left hreg
  have hcount : (a ∪ Set.range t).Countable := h.1.union (Set.countable_range t)
  refine ⟨a ∪ Set.range t, Set.subset_union_left, ?_, ?_,
    ⟨hcount, hreg, fun hc => h.2.2 (hc.mono hsub)⟩, hsub, ?_⟩
  · rintro c (hc | ⟨n, rfl⟩) hn d hd
    · exact absurd hc hn
    · exact ht n d hd
  · rintro c (hc | ⟨n, rfl⟩)
    · exact ⟨t 0, Or.inr ⟨0, rfl⟩, ht 0 c hc⟩
    · refine ⟨t (n+1), Or.inr ⟨n+1, rfl⟩, ?_⟩
      apply Cardinal.aleph_lt_aleph.2
      apply Order.succ_lt_succ
      gcongr
      simp
  · intro hfix
    have hle : sSup (a ∪ Set.range t) ≤ ℵ_ (α + ω) := by
      apply csSup_le ⟨c0, Or.inl hc0⟩
      rintro c (hc | ⟨n, rfl⟩)
      · refine (le_csSup hb hc).trans ?_
        rw [← hα]
        exact Cardinal.aleph_le_aleph.2 le_self_add
      · apply Cardinal.aleph_le_aleph.2
        apply Order.succ_le_of_lt
        gcongr
        exact Ordinal.natCast_lt_omega0 n
    unfold AlephFixed at hfix
    rw [← hfix, Cardinal.aleph_le_aleph] at hle
    have h1 : t 0 ≤ sSup (a ∪ Set.range t) := le_csSup (bdd hcount) (Or.inr ⟨0, rfl⟩)
    have h2 : α + ω < (t 0).ord := by
      rw [Cardinal.lt_ord]
      have : t 0 = Order.succ (ℵ_ α) := by simp [t, Cardinal.aleph_succ]
      rw [this, Order.lt_succ_iff, Ordinal.card_add, Ordinal.card_omega0]
      refine Cardinal.add_le_of_le (Cardinal.aleph0_le_aleph α) ?_ (Cardinal.aleph0_le_aleph α)
      have h3 : α ≤ ω_ α := Ordinal.isNormal_omega.strictMono.le_apply
      simpa using Ordinal.card_le_card h3
    exact absurd (hle.trans_lt h2) (not_lt.2 (Cardinal.ord_le_ord.2 h1))

lemma localization {a : Set Cardinal.{0}} (h : Failure a) :
    ∃ m, Failure {c ∈ a | c < m} ∧ ∀ x < m, x ∈ a →
        (pcf {c ∈ a | c ≤ x}).Countable ∧ ¬ (pcf {c ∈ a | x < c ∧ c < m}).Countable := by
  let S : Set Cardinal.{0} := {m | ¬ (pcf {c ∈ a | c < m}).Countable}
  have hS : S.Nonempty := by
    refine ⟨Order.succ (sSup a), ?_⟩
    have : {c ∈ a | c < Order.succ (sSup a)} = a := by
      ext c
      simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
      exact fun hc => Order.lt_succ_of_le (le_csSup (bdd h.1) hc)
    change ¬ (pcf _).Countable
    rw [this]
    exact h.2.2
  obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Cardinal.{0})) S hS
  refine ⟨m, ⟨h.1.mono (fun c hc => hc.1), fun c hc => h.2.1 c hc.1, hm⟩, ?_⟩
  intro x hx hxa
  have h1 : (pcf {c ∈ a | c < x}).Countable := by
    by_contra hc
    exact hmin x hc hx
  have h2 : (pcf {c ∈ a | c ≤ x}).Countable := by
    refine Set.Countable.mono (pcf_cover (b := {c ∈ a | c < x}) (c := {x})
      (fun c hc => h.2.1 c hc.1) ?_ ?_ ?_)
      (h1.union ((Set.countable_singleton x).mono (pcf_singleton (h.2.1 x hxa))))
    · exact fun c hc => ⟨hc.1, hc.2.le⟩
    · rintro c rfl
      exact ⟨hxa, le_rfl⟩
    · rintro c ⟨hc, hcx⟩
      rcases hcx.lt_or_eq with h | h
      · exact Or.inl ⟨hc, h⟩
      · exact Or.inr h
  refine ⟨h2, fun h3 => hm ?_⟩
  refine Set.Countable.mono (pcf_cover (fun c hc => h.2.1 c hc.1) ?_ ?_ ?_) (h2.union h3)
  · exact fun c hc => ⟨hc.1, hc.2.trans_lt hx⟩
  · exact fun c hc => ⟨hc.1, hc.2.2⟩
  · rintro c ⟨hc, hcm⟩
    rcases le_or_gt c x with h | h
    · exact Or.inl ⟨hc, h⟩
    · exact Or.inr ⟨hc, h, hcm⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_222105.main := by
  refine ⟨⟨?_, fun ⟨a, h, _⟩ => ⟨a, h⟩⟩,
    fun a h => ⟨OMA_Helpers.extension h, OMA_Helpers.localization h⟩⟩
  rintro ⟨a, h⟩
  obtain ⟨a', -, -, -, h1, -, h2⟩ := OMA_Helpers.extension h
  exact ⟨a', h1, h2⟩
