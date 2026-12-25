import OMAStatements.S_mo_296913

open OMA.S_mo_296913 Cardinal

universe u

namespace SqProof

theorem LimPt.mono {C D : Set Ordinal.{u}} {γ} (h : LimPt C γ) (hCD : C ⊆ D) : LimPt D γ :=
  ⟨h.1, fun b hb => by
    obtain ⟨x, hx, h1⟩ := h.2 b hb
    exact ⟨x, hCD hx, h1⟩⟩

theorem OtpLE.mono {C D : Set Ordinal.{u}} {κ} (h : OtpLE D κ) (hCD : C ⊆ D) : OtpLE C κ := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, h1.mono hCD, fun x hx => h2 x (hCD hx)⟩

/-- One club at each limit ordinal below `β`, coherently. -/
def Coh (κ : Cardinal.{u}) (β : Ordinal.{u}) (C : Ordinal.{u} → Set Ordinal.{u}) : Prop :=
  ∀ α < β, Order.IsSuccLimit α → ClubIn (C α) α ∧ OtpLE (C α) κ ∧
    ∀ γ < α, LimPt (C α) γ → C γ = C α ∩ Set.Iio γ

/-- A limit ordinal of size at most `κ` has a club of order type at most `κ`. -/
theorem exists_club {κ : Cardinal.{u}} {α : Ordinal.{u}} (hinf : ℵ₀ ≤ κ)
    (hα : Order.IsSuccLimit α) (hκ : α.card ≤ κ) : ∃ D, ClubIn D α ∧ OtpLE D κ := by
  classical
  have hsucc : ∀ x < κ.ord, x + 1 < κ.ord := fun x hx => (isSuccLimit_ord hinf).add_one_lt hx
  have h0 : 0 < α := pos_iff_ne_zero.2 hα.ne_bot
  obtain ⟨e, he1, he2⟩ : ∃ e : Ordinal.{u} → Ordinal.{u}, (∀ x, e x < α) ∧
      ∀ b < α, ∃ x < κ.ord, e x = b := by
    have h1 : #(Set.Iio α) ≤ #(Set.Iio κ.ord) := by
      rw [mk_Iio_ordinal, mk_Iio_ordinal, card_ord]
      exact lift_le.2 hκ
    obtain ⟨g⟩ := h1
    refine ⟨fun x => if h : ∃ b : Set.Iio α, (g b).1 = x then h.choose.1 else 0, fun x => ?_,
      fun b hb => ⟨(g ⟨b, hb⟩).1, (g ⟨b, hb⟩).2, ?_⟩⟩
    · dsimp only
      split_ifs with h
      · exact h.choose.2
      · exact h0
    · have h : ∃ b' : Set.Iio α, (g b').1 = (g ⟨b, hb⟩).1 := ⟨_, rfl⟩
      dsimp only
      rw [dif_pos h]
      have := g.injective (Subtype.ext h.choose_spec)
      rw [this]
  let h : Ordinal.{u} → Ordinal.{u} := fun ξ => sSup ((fun η => e η + 1) '' Set.Iio ξ)
  have hbdd : ∀ ξ, BddAbove ((fun η => e η + 1) '' Set.Iio ξ) := fun ξ => ⟨α, by
    rintro _ ⟨η, -, rfl⟩
    exact Order.add_one_le_iff.2 (he1 η)⟩
  have hle : ∀ ξ η, η < ξ → e η < h ξ := fun ξ η hη =>
    Order.add_one_le_iff.1 (le_csSup (hbdd ξ) ⟨η, hη, rfl⟩)
  have hub : ∀ ξ x, (∀ η < ξ, e η < x) → h ξ ≤ x := fun ξ x hx => csSup_le' (by
    rintro _ ⟨η, hη, rfl⟩
    exact Order.add_one_le_iff.2 (hx η hη))
  have hmono : ∀ ξ ζ, ξ ≤ ζ → h ξ ≤ h ζ := fun ξ ζ hξ =>
    hub _ _ fun η hη => hle _ _ (hη.trans_le hξ)
  have hα' : ∀ ξ, h ξ ≤ α := fun ξ => hub _ _ fun η _ => he1 η
  have hκα : h κ.ord = α := by
    refine le_antisymm (hα' _) (le_of_forall_lt fun b hb => ?_)
    obtain ⟨x, hx, rfl⟩ := he2 b hb
    exact hle _ _ hx
  let D : Set Ordinal.{u} := {d | d < α ∧ ∃ ξ < κ.ord, h ξ = d}
  refine ⟨D, ⟨fun d hd => hd.1, ?_, ?_⟩, fun d => sInf {ξ | h ξ = d}, ?_, ?_⟩
  · intro b hb
    obtain ⟨x0, hx0, hxb⟩ := he2 b hb
    let W : Set Ordinal.{u} := {ξ | b < h ξ}
    have hx0W : x0 + 1 ∈ W := by
      show b < h (x0 + 1)
      rw [← hxb]
      exact hle _ _ (Order.lt_add_one_iff.2 le_rfl)
    have hW : sInf W ∈ W := csInf_mem ⟨_, hx0W⟩
    have hlt : ∀ ζ < sInf W, h ζ ≤ b := fun ζ hζ => not_lt.1 fun h' => notMem_of_lt_csInf' hζ h'
    have hκ1 : sInf W < κ.ord := by
      refine (csInf_le' hx0W).trans_lt ?_
      exact hsucc _ hx0
    refine ⟨h (sInf W), ⟨?_, sInf W, hκ1, rfl⟩, hW⟩
    by_cases h1 : ∀ η < sInf W, η + 1 < sInf W
    · exact (hub _ _ fun η hη =>
        (hle (η + 1) η (Order.lt_add_one_iff.2 le_rfl)).trans_le (hlt _ (h1 η hη))).trans_lt hb
    · push Not at h1
      obtain ⟨η, hη, h2⟩ := h1
      refine lt_of_le_of_lt (b := max b (e η) + 1) (hub _ _ fun ζ hζ => ?_)
        (hα.add_one_lt (max_lt hb (he1 η)))
      have h3 : ζ ≤ η := Order.lt_add_one_iff.1 (hζ.trans_le h2)
      rcases h3.eq_or_lt with rfl | h4
      · exact Order.lt_add_one_iff.2 (le_max_right _ _)
      · refine Order.lt_add_one_iff.2 (le_trans ?_ (le_max_left _ _))
        exact (hle (ζ + 1) ζ (Order.lt_add_one_iff.2 le_rfl)).le.trans
          (hlt _ ((Order.add_one_le_iff.2 h4).trans_lt hη))
  · rintro γ hγ ⟨-, hlim⟩
    let W : Set Ordinal.{u} := {ξ | γ ≤ h ξ}
    have hκW : κ.ord ∈ W := by
      show γ ≤ h κ.ord
      rw [hκα]; exact hγ.le
    have hW : sInf W ∈ W := csInf_mem ⟨_, hκW⟩
    have hlt : ∀ ζ < sInf W, h ζ < γ := fun ζ hζ => not_le.1 fun h' => notMem_of_lt_csInf' hζ h'
    have heq : h (sInf W) = γ := by
      refine le_antisymm (hub _ _ fun η hη => ?_) hW
      by_cases h1 : η + 1 < sInf W
      · exact (hle (η + 1) η (Order.lt_add_one_iff.2 le_rfl)).trans (hlt _ h1)
      · exfalso
        obtain ⟨x, ⟨-, ζ, -, rfl⟩, h2, h3⟩ := hlim _ (hlt η hη)
        have h4 : ζ < sInf W := by
          by_contra h5
          exact absurd (hW.trans (hmono _ _ (not_lt.1 h5))) h3.not_ge
        have h6 : ζ ≤ η := Order.lt_add_one_iff.1 (h4.trans_le (not_lt.1 h1))
        exact absurd (hmono _ _ h6) h2.not_ge
    refine ⟨hγ, sInf W, lt_of_le_of_ne (csInf_le' hκW) fun h1 => ?_, heq⟩
    rw [h1, hκα] at heq
    exact hγ.ne' heq
  · rintro d ⟨-, ξ, -, hξ⟩ d' ⟨-, ξ', -, hξ'⟩ hdd
    have h1 : h (sInf {ξ | h ξ = d}) = d := csInf_mem (s := {ξ | h ξ = d}) ⟨ξ, hξ⟩
    have h2 : h (sInf {ξ | h ξ = d'}) = d' := csInf_mem (s := {ξ | h ξ = d'}) ⟨ξ', hξ'⟩
    by_contra h3
    have h4 := hmono _ _ (not_lt.1 h3)
    simp only at h4
    rw [h1, h2] at h4
    exact absurd hdd h4.not_gt
  · rintro d ⟨-, ξ, hξ, hd⟩
    exact lt_of_le_of_lt (csInf_le' (show ξ ∈ {ξ | h ξ = d} from hd)) hξ

theorem coh_exists {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (α : Ordinal.{u})
    (hα : α < (Order.succ κ).ord) : ∃ C, Coh κ (α + 1) C := by
  classical
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  by_cases hlim : Order.IsSuccLimit α
  swap
  · by_cases h : ∃ b, b + 1 = α
    · obtain ⟨b, rfl⟩ := h
      have hb : b < b + 1 := Order.lt_add_one_iff.2 le_rfl
      obtain ⟨C, hC⟩ := ih b hb (hb.trans hα)
      refine ⟨C, fun a ha hal => ?_⟩
      rcases (Order.lt_add_one_iff.1 ha).eq_or_lt with rfl | h
      · exact absurd hal hlim
      · exact hC a h hal
    · refine ⟨fun _ => ∅, fun a ha hal => ?_⟩
      exfalso
      rcases (Order.lt_add_one_iff.1 ha).eq_or_lt with rfl | h'
      · exact hlim hal
      · refine hlim ⟨fun hm => (zero_le.trans_lt h').ne' (le_antisymm (hm zero_le) zero_le),
          fun b hb => h ⟨b, ?_⟩⟩
        refine le_antisymm (Order.add_one_le_iff.2 hb.lt) (not_lt.1 fun h2 => ?_)
        exact hb.2 (Order.lt_add_one_iff.2 le_rfl) h2
  have hcard : α.card ≤ κ := by
    rw [lt_ord] at hα
    exact Order.lt_succ_iff.1 hα
  obtain ⟨D, hD, hDκ⟩ := exists_club hκ hlim hcard
  choose! F hF using fun b (hb : b < α) => ih b hb (hb.trans hα)
  let l : Ordinal.{u} → Ordinal.{u} := fun γ => sSup (D ∩ Set.Iio γ)
  let r : Ordinal.{u} → Ordinal.{u} := fun γ => sInf {d | d ∈ D ∧ γ ≤ d}
  have hlb : ∀ γ, BddAbove (D ∩ Set.Iio γ) := fun γ => ⟨γ, fun x hx => le_of_lt hx.2⟩
  have hl1 : ∀ γ, ∀ d ∈ D, d < γ → d ≤ l γ := fun γ d hd h => le_csSup (hlb γ) ⟨hd, h⟩
  have hl2 : ∀ γ, Order.IsSuccLimit γ → ¬ LimPt D γ → l γ < γ := by
    intro γ hγ hn
    have h0 : γ ≠ 0 := hγ.ne_bot
    have : ∃ b < γ, ∀ x ∈ D, b < x → γ ≤ x := by
      by_contra h
      push Not at h
      exact hn ⟨h0, h⟩
    obtain ⟨b, hb, h⟩ := this
    refine lt_of_le_of_lt (csSup_le' ?_) hb
    rintro x ⟨hx, hxγ⟩
    by_contra h1
    exact absurd (h x hx (not_le.1 h1)) (not_le.2 hxγ)
  have hr : ∀ γ < α, r γ ∈ D ∧ γ ≤ r γ := fun γ hγ => by
    obtain ⟨d, hd, h⟩ := hD.2.1 γ hγ
    exact csInf_mem (s := {d | d ∈ D ∧ γ ≤ d}) ⟨d, hd, h.le⟩
  let E : Ordinal.{u} → Set Ordinal.{u} := fun γ =>
    if LimPt D γ then D ∩ Set.Iio γ else F (r γ) γ ∩ Set.Ioi (l γ)
  have hαD : LimPt D α := ⟨hlim.ne_bot, fun b hb => by
    obtain ⟨x, hx, h⟩ := hD.2.1 b hb
    exact ⟨x, hx, h, hD.1 hx⟩⟩
  refine ⟨E, fun γ hγ hγl => ?_⟩
  have hγα : γ ≤ α := Order.lt_add_one_iff.1 hγ
  by_cases h1 : LimPt D γ
  · have hE : E γ = D ∩ Set.Iio γ := if_pos h1
    rw [hE]
    refine ⟨⟨Set.inter_subset_right, fun b hb => ?_, fun g hg h => ?_⟩,
      OtpLE.mono hDκ Set.inter_subset_left, fun g hg h => ?_⟩
    · obtain ⟨x, hx, h2, h3⟩ := h1.2 b hb
      exact ⟨x, ⟨hx, h3⟩, h2⟩
    · exact ⟨hD.2.2 g (hg.trans_le hγα) (LimPt.mono h Set.inter_subset_left), hg⟩
    · have : E g = D ∩ Set.Iio g := if_pos (LimPt.mono h Set.inter_subset_left)
      rw [this, Set.inter_assoc, Set.Iio_inter_Iio, min_eq_right hg.le]
  · have hE : E γ = F (r γ) γ ∩ Set.Ioi (l γ) := if_neg h1
    have hγα' : γ < α := lt_of_le_of_ne hγα fun h => h1 (h ▸ hαD)
    obtain ⟨hrD, hrγ⟩ := hr γ hγα'
    obtain ⟨⟨c1, c2, c3⟩, c4, c5⟩ := hF (r γ) (hD.1 hrD) γ (Order.lt_add_one_iff.2 hrγ) hγl
    have hlγ := hl2 γ hγl h1
    rw [hE]
    refine ⟨⟨fun x hx => c1 hx.1, fun b hb => ?_, fun g hg h => ⟨?_, ?_⟩⟩,
      OtpLE.mono c4 Set.inter_subset_left, fun g hg h => ?_⟩
    · obtain ⟨x, hx, h2⟩ := c2 (max b (l γ)) (max_lt hb hlγ)
      exact ⟨x, ⟨hx, (le_max_right _ _).trans_lt h2⟩, (le_max_left _ _).trans_lt h2⟩
    · exact c3 g hg (LimPt.mono h Set.inter_subset_left)
    · obtain ⟨x, hx, -, h3⟩ := h.2 0 (pos_iff_ne_zero.2 h.1)
      exact lt_trans hx.2 h3
    · have hlg : l γ < g := by
        obtain ⟨x, hx, -, h3⟩ := h.2 0 (pos_iff_ne_zero.2 h.1)
        exact lt_trans hx.2 h3
      have hDg : ∀ d ∈ D, d < γ → d ≤ l γ := hl1 γ
      have hng : ¬ LimPt D g := fun h' => by
        obtain ⟨x, hx, h2, h3⟩ := h'.2 _ hlg
        exact absurd (hDg x hx (h3.trans hg)) h2.not_ge
      have hset : D ∩ Set.Iio g = D ∩ Set.Iio γ := by
        ext d
        exact ⟨fun hd => ⟨hd.1, lt_trans hd.2 hg⟩, fun hd => ⟨hd.1, (hDg d hd.1 hd.2).trans_lt hlg⟩⟩
      have hll : l g = l γ := by show sSup _ = sSup _; rw [hset]
      have hrr : r g = r γ := by
        show sInf _ = sInf _
        congr 1
        ext d
        refine ⟨fun hd => ⟨hd.1, ?_⟩, fun hd => ⟨hd.1, hg.le.trans hd.2⟩⟩
        by_contra h2
        exact absurd (hd.2.trans (hDg d hd.1 (not_le.1 h2))) hlg.not_ge
      have hEg : E g = F (r γ) g ∩ Set.Ioi (l γ) := by
        rw [← hll, ← hrr]; exact if_neg hng
      rw [hEg, c5 g hg (LimPt.mono h Set.inter_subset_left)]
      ext x
      simp only [Set.mem_inter_iff]
      tauto

theorem all (κ lam : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hlam : 1 ≤ lam) :
    (∀ S, SquareSeq κ lam S ↔ ∀ β < (Order.succ κ).ord, SquareBelow κ lam β S) ∧
    ∀ β < (Order.succ κ).ord, ∃ S, SquareBelow κ lam β S := by
  have hsuccκ : ∀ a < (Order.succ κ).ord, a + 1 < (Order.succ κ).ord := fun a ha =>
    (isSuccLimit_ord (hκ.trans (Order.le_succ κ))).add_one_lt ha
  refine ⟨fun S => ⟨fun h β hβ α hα => h α (hα.trans hβ), fun h α hα => ?_⟩, fun β hβ => ?_⟩
  · exact h (α + 1) (hsuccκ α hα) α (Order.lt_add_one_iff.2 le_rfl)
  · obtain ⟨C, hC⟩ := coh_exists hκ β hβ
    refine ⟨fun α => {C α}, fun α hα hl => ⟨Set.singleton_nonempty _, ?_, ?_⟩⟩
    · rw [mk_singleton]
      simpa using lift_le.{u + 1}.2 hlam
    · rintro _ rfl
      obtain ⟨h1, h2, h3⟩ := hC α (hα.trans (Order.lt_add_one_iff.2 le_rfl)) hl
      exact ⟨h1, h2, fun γ hγ h => (h3 γ hγ h).symm⟩

end SqProof

theorem OMA.solution : type_of% @OMA.S_mo_296913.main :=
  fun κ lam hκ hlam => SqProof.all κ lam hκ hlam
