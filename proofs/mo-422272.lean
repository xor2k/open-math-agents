import OMAStatements.S_mo_422272

/-!
Source: https://mathoverflow.net/questions/422272
Credit: @Kay0k1

Preservation of stationary sets in the approachability ideal under mu+-closed forcing,
with no cardinal arithmetic assumption. The canonical recursion along an initial segment of B
depends only on that segment, so each term is captured although the model is not closed under sequences.
The forcing is represented by the relation C q g, read as: q forces g into the named club.
-/

open Cardinal

namespace OMA.P422272

variable {K P : Type} [LinearOrder K] [WellFoundedLT K] [Preorder P]

def Good (p0 : P) (C : P → K → Prop) (s : Set K) (x : K)
    (prev : ∀ y, y < x → P × K) (z : P × K) : Prop :=
  z.1 ≤ p0 ∧ (∀ y (h : y < x), y ∈ s → z.1 ≤ (prev y h).1) ∧ x < z.2 ∧ C z.1 z.2

open Classical in
noncomputable def pick (d : P × K) (G : P × K → Prop) : P × K :=
  if h : ∃ z, G z then Classical.choose h else d

noncomputable def V (p0 : P) (C : P → K → Prop) (s : Set K) : K → P × K :=
  (wellFounded_lt (α := K)).fix fun x prev => pick (p0, x) (Good p0 C s x prev)

lemma V_eq (p0 : P) (C : P → K → Prop) (s : Set K) (x : K) :
    V p0 C s x = pick (p0, x) (Good p0 C s x (fun y _ => V p0 C s y)) := by
  unfold V
  rw [WellFounded.fix_eq]

lemma V_congr (p0 : P) (C : P → K → Prop) (s t : Set K) (x : K)
    (hst : ∀ y < x, (y ∈ s ↔ y ∈ t)) : V p0 C s x = V p0 C t x := by
  induction x using (wellFounded_lt (α := K)).induction with
  | _ x ih =>
    have hG : Good p0 C s x (fun y _ => V p0 C s y) =
        Good p0 C t x (fun y _ => V p0 C t y) := by
      funext z
      apply propext
      unfold Good
      have e : ∀ y < x, V p0 C s y = V p0 C t y := fun y hy =>
        ih y hy (fun w hw => hst w (hw.trans hy))
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, fun y hy hyt => ?_, h3⟩
        have this : z.1 ≤ (V p0 C s y).1 := h2 y hy ((hst y hy).2 hyt)
        show z.1 ≤ (V p0 C t y).1
        rw [← e y hy]
        exact this
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, fun y hy hys => ?_, h3⟩
        have this : z.1 ≤ (V p0 C t y).1 := h2 y hy ((hst y hy).1 hys)
        show z.1 ≤ (V p0 C s y).1
        rw [e y hy]
        exact this
    rw [V_eq, V_eq, hG]

lemma V_good (p0 : P) (C : P → K → Prop) (μ : Cardinal) (B : Set K)
    (hμK : ∀ s : Set K, Cardinal.mk s ≤ μ → ∀ p : s → P, Antitone p →
      (∀ i, p i ≤ p0) → ∃ q, q ≤ p0 ∧ ∀ i, q ≤ p i)
    (hd : ∀ p, p ≤ p0 → ∀ x, ∃ q g, q ≤ p ∧ x < g ∧ C q g)
    (hB : Cardinal.mk B ≤ μ) :
    ∀ x ∈ B, Good p0 C B x (fun y _ => V p0 C B y) (V p0 C B x) := by
  intro x
  induction x using (wellFounded_lt (α := K)).induction with
  | _ x ih =>
    intro hx
    have hex : ∃ z, Good p0 C B x (fun y _ => V p0 C B y) z := by
      let s : Set K := B ∩ Set.Iio x
      have hs : Cardinal.mk s ≤ μ := (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans hB
      have anti : Antitone (fun i : s => (V p0 C B i.1).1) := by
        intro i j hij
        rcases eq_or_lt_of_le hij with h | h
        · rw [h]
        · have gj := ih j.1 j.2.2 j.2.1
          exact gj.2.1 i.1 h i.2.1
      obtain ⟨q0, hq0, hq⟩ := hμK s hs _ anti (fun i => (ih i.1 i.2.2 i.2.1).1)
      obtain ⟨q, g, h1, h2, h3⟩ := hd q0 hq0 x
      exact ⟨(q, g), h1.trans hq0, fun y hy hyB => h1.trans (hq ⟨y, hyB, hy⟩), h2, h3⟩
    have := Classical.choose_spec hex
    rw [V_eq p0 C B x, pick, dif_pos hex]
    exact this

end OMA.P422272

theorem OMA.solution : type_of% @OMA.S_mo_422272.main := by
  intro κ μ hreg hunc P _ p0 C hclosed hdense hclub A a hbdd hstat happ
  classical
  open OMA.P422272 in
  have hK : Cardinal.mk κ.ord.ToType = κ := by simp
  have hsmall : ∀ b : κ.ord.ToType, Cardinal.mk (Set.Iio b) < κ := fun b =>
    Cardinal.mk_Iio_toType_ord_lt b
  have hbound : ∀ α, ∃ u : κ.ord.ToType, ∀ x ∈ a α, (OMA.P422272.V p0 C (a α) x).2 < u := by
    intro α
    obtain ⟨b, hb⟩ := hbdd α
    have hc : Cardinal.mk (a α) < κ :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (show a α ⊆ Set.Iio b from hb)) (hsmall b)
    by_contra hcon
    push Not at hcon
    let f : a α → κ.ord.ToType := fun x => (OMA.P422272.V p0 C (a α) x.1).2
    have hcov : (Set.univ : Set κ.ord.ToType) ⊆ ⋃ x : a α, Set.Iic (f x) := by
      intro u _
      obtain ⟨x, hx, hux⟩ := hcon u
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hux⟩
    have hIic : ∀ x : a α, Cardinal.mk (Set.Iic (f x)) < κ := by
      intro x
      have : Set.Iic (f x) = Set.Iio (f x) ∪ {f x} := by
        ext y
        simp [le_iff_lt_or_eq]
      rw [this]
      refine lt_of_le_of_lt (Cardinal.mk_union_le _ _) ?_
      refine Cardinal.add_lt_of_lt hunc.le (hsmall _) ?_
      rw [Cardinal.mk_singleton]
      exact lt_trans Cardinal.one_lt_aleph0 hunc
    have h1 := Cardinal.mk_le_mk_of_subset hcov
    rw [Cardinal.mk_univ, hK] at h1
    have h2 : Cardinal.mk (⋃ x : a α, Set.Iic (f x)) < κ :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg hc).mpr hIic
    exact absurd h1 (not_le.2 h2)
  choose u hu using hbound
  obtain ⟨g, hgA, hg⟩ := hstat u
  obtain ⟨B, hne, hBμ, hBg, hBcof, hBa⟩ := happ g hgA
  have good := OMA.P422272.V_good p0 C μ B hclosed hdense hBμ
  have hval : ∀ x ∈ B, (OMA.P422272.V p0 C B x).2 < g := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hBcof x (hBg x hx)
    obtain ⟨α, hα, haα⟩ := hBa y (hBg y hy)
    have hxa : x ∈ a α := by
      rw [haα]
      exact ⟨hx, hxy⟩
    have e : OMA.P422272.V p0 C (a α) x = OMA.P422272.V p0 C B x := by
      apply OMA.P422272.V_congr
      intro w hw
      rw [haα]
      exact ⟨fun h => h.1, fun h => ⟨h, hw.trans hxy⟩⟩
    have := hu α x hxa
    rw [e] at this
    exact this.trans (hg α hα)
  have anti : Antitone (fun i : B => (OMA.P422272.V p0 C B i.1).1) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (good j.1 j.2).2.1 i.1 h i.2
  obtain ⟨q, hq0, hq⟩ := hclosed B hBμ _ anti (fun i => (good i.1 i.2).1)
  refine ⟨q, g, hq0, hgA, hclub q g hq0 ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hBcof x hx
  have gy := good y hy
  exact ⟨_, _, hxy.trans gy.2.2.1, hval y hy, gy.2.2.2, hq ⟨y, hy⟩⟩
