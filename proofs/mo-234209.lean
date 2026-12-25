import OMAStatements.S_mo_234209
import Mathlib

namespace OMA_Helpers
open Cardinal Ordinal OMA.S_mo_234209

theorem mono {Z : Type} {F : Filter Z} {a : Ordinal.{0}} {S T : Set Z} {f : Z → Ordinal.{0}}
    (h : Forces F a S f) (hT : T ⊆ S) : Forces F a T f := by
  rw [Forces] at h ⊢
  exact ⟨fun b hb U hU => h.1 b hb U (hU.trans hT), fun g U hU => h.2 g U (hU.trans hT)⟩

theorem congr {Z : Type} {F : Filter Z} {a : Ordinal.{0}} {S : Set Z} {f f' : Z → Ordinal.{0}}
    (h : Forces F a S f) (hf : ∀ᶠ z in F, z ∈ S → f z = f' z) : Forces F a S f' := by
  rw [Forces] at h ⊢
  refine ⟨fun b hb T hT hp => ?_, fun g T hT hp hg => ?_⟩
  · obtain ⟨U, hU, hUp, g, hg, hF⟩ := h.1 b hb T hT hp
    refine ⟨U, hU, hUp, g, ?_, hF⟩
    filter_upwards [hg, hf] with z h1 h2 hz
    rw [← h2 (hT (hU hz))]
    exact h1 hz
  · refine h.2 g T hT hp ?_
    filter_upwards [hg, hf] with z h1 h2 hz
    rw [h2 (hT hz)]
    exact h1 hz

theorem uniq {Z : Type} (F : Filter Z) (a : Ordinal.{0}) : ∀ (b : Ordinal.{0}) (S : Set Z)
    (f : Z → Ordinal.{0}), Pos F S → Forces F a S f → Forces F b S f → a = b := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
  intro b S f hp ha hb
  rcases lt_trichotomy a b with h | h | h
  · rw [Forces] at hb
    obtain ⟨U, hU, hUp, g, hg, hF⟩ := hb.1 a h S subset_rfl hp
    rw [Forces] at ha
    obtain ⟨V, hV, hVp, c, hc, hG⟩ := ha.2 g U hU hUp hg
    exact absurd (ih c hc a V g hVp hG (mono hF hV)) hc.ne
  · exact h
  · exact (ih b h a S f hp hb ha).symm

theorem bound (Z : Type) [Infinite Z] (F : Filter Z) (S : Set Z) (a : Ordinal.{0})
    (hp : Pos F S) (h : ForcesJ F S a) : a.card ≤ 2 ^ #Z := by
  have key : ∀ x : a.ToType, ∃ p : Set Z × (Z → (ℵ₁ : Cardinal.{0}).ord.ToType),
      Pos F p.1 ∧ Forces F (ToType.mk.symm x).1 p.1 (fun z => (ToType.mk.symm (p.2 z)).1) := by
    intro x
    have hx : (ToType.mk.symm x).1 < a := (ToType.mk.symm x).2
    unfold ForcesJ at h
    rw [Forces] at h
    obtain ⟨U, hU, hUp, g, hg, hF⟩ := h.1 _ hx S subset_rfl hp
    have : ∀ z, ∃ y : (ℵ₁ : Cardinal.{0}).ord.ToType,
        g z < (ℵ₁ : Cardinal.{0}).ord → g z = (ToType.mk.symm y).1 := by
      intro z
      by_cases hz : g z < (ℵ₁ : Cardinal.{0}).ord
      · exact ⟨ToType.mk ⟨g z, hz⟩, fun _ => by simp⟩
      · have : Nonempty (ℵ₁ : Cardinal.{0}).ord.ToType := by
          rw [← mk_ne_zero_iff, mk_toType, card_ord]
          exact (aleph_pos 1).ne'
        exact ⟨Classical.arbitrary _, fun h => absurd h hz⟩
    choose y hy using this
    refine ⟨(U, y), hUp, congr hF ?_⟩
    filter_upwards [hg] with z h1 hz using hy z (h1 hz)
  choose p hp1 hp2 using key
  have inj : Function.Injective p := by
    intro x y hxy
    have h2 := hp2 y
    rw [← hxy] at h2
    exact ToType.mk.symm.injective (Subtype.ext (uniq F _ _ _ _ (hp1 x) (hp2 x) h2))
  have hle := mk_le_of_injective inj
  have hZ : ℵ₀ ≤ #Z := aleph0_le_mk Z
  have h1 : (ℵ₁ : Cardinal.{0}) ^ #Z ≤ 2 ^ #Z := by
    calc (ℵ₁ : Cardinal.{0}) ^ #Z ≤ (2 ^ ℵ₀) ^ #Z :=
          power_le_power_right (by simpa using aleph_one_le_continuum)
      _ = 2 ^ #Z := by rw [← power_mul, aleph0_mul_eq hZ]
  have h2 : ℵ₀ ≤ (2 : Cardinal.{0}) ^ #Z := hZ.trans (cantor _).le
  calc a.card = #a.ToType := by simp
    _ ≤ _ := hle
    _ = 2 ^ #Z * ℵ₁ ^ #Z := by simp
    _ ≤ 2 ^ #Z * 2 ^ #Z := by gcongr
    _ = 2 ^ #Z := mul_eq_self h2

theorem bound1 (F : Filter (ℵ₁ : Cardinal.{0}).ord.ToType) (S) (n : ℕ)
    (hp : Pos F S) (h : ForcesJ F S (ℵ_ n).ord) :
    ℵ_ n ≤ (2 : Cardinal.{0}) ^ (ℵ₁ : Cardinal.{0}) := by
  have hc : #(ℵ₁ : Cardinal.{0}).ord.ToType = ℵ₁ := by simp
  have : Infinite (ℵ₁ : Cardinal.{0}).ord.ToType := by
    rw [infinite_iff, hc]; exact aleph0_le_aleph 1
  have := bound _ F S _ hp h
  rwa [hc, card_ord] at this

end OMA_Helpers

open Cardinal Ordinal OMA.S_mo_234209 in
theorem OMA.solution : type_of% @OMA.S_mo_234209.main := by
  refine ⟨fun Z F S f a b hp ha hb => OMA_Helpers.uniq F a b S f hp ha hb,
    fun Z _ F S a hp h => OMA_Helpers.bound Z F S a hp h,
    fun F S n hp h => OMA_Helpers.bound1 F S n hp h, ?_⟩
  rintro h2 ⟨F, S, n, -, hp, hn, h⟩
  have h3 := OMA_Helpers.bound1 F S n hp h
  rw [h2, aleph_le_aleph] at h3
  have : n ≤ 2 := by exact_mod_cast h3
  omega
