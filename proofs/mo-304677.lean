import OMAStatements.S_mo_304677
import Mathlib

namespace OMA_Helpers
open Ordinal Cardinal Set OMA.S_mo_304677

theorem cof3 : Order.cof (Iio (ω_ 3 : Ordinal.{0})) = Cardinal.lift.{1,0} (ℵ_ 3) := by
  have h : (ω_ 3 : Ordinal.{0}).cof = ℵ_ 3 := by
    have := (Cardinal.isRegular_aleph_add_one (2 : Ordinal.{0})).cof_eq
    rw [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] at this
    rwa [Cardinal.ord_aleph] at this
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, h]

theorem pigeon (S : Set Ordinal.{0}) (hS : Stat S) (f : Ordinal.{0} → Ordinal.{0})
    (hf : ∀ β, f β < ω_ 2) : ∃ ν, Stat (S ∩ {β | f β = ν}) := by
  have key := isStationary_iUnion_iff (α := Iio (ω_ 3 : Ordinal.{0})) (ι := Iio (ω_ 2 : Ordinal.{0}))
    (f := fun ν => Subtype.val ⁻¹' {β | β ∈ S ∩ {β | f β = ν.1} ∧ β.cof = ℵ₀})
    (by
      rw [cof3]
      intro h
      have h' : Cardinal.lift.{1,0} (ℵ_ 3) = Cardinal.lift.{1,0} ℵ₀ := by simpa using h
      have h2 := Cardinal.lift_injective h'
      rw [← Cardinal.aleph_zero] at h2
      have := Cardinal.aleph_lt_aleph.2 (show (0 : Ordinal.{0}) < 3 by norm_num)
      exact this.ne' h2)
    (by
      rw [cof3, Cardinal.mk_Iio_ordinal, Ordinal.card_omega]
      simp only [Cardinal.lift_lt]
      exact Cardinal.aleph_lt_aleph.2 (by norm_num))
  obtain ⟨ν, hν⟩ := key.1 (by
    refine IsStationary.mono hS ?_
    intro x hx
    exact mem_iUnion.2 ⟨⟨f x.1, hf _⟩, ⟨hx.1, rfl⟩, hx.2⟩)
  exact ⟨ν.1, hν⟩

theorem next {α : Ordinal.{0}} (hα : Order.IsSuccLimit α) {C : Set Ordinal.{0}} (hC : ClubIn α C)
    (x : Ordinal.{0}) (hx : x < α) : ∃ y ∈ C, x < y ∧ y < α := by
  obtain ⟨y, hy, hxy⟩ := hC.isCofinal ⟨Order.succ x, hα.succ_lt hx⟩
  exact ⟨y.1, hy, Order.succ_le_iff.1 hxy, y.2⟩

theorem pt {α : Ordinal.{0}} (hc : ℵ₀ < α.cof) (hα : Order.IsSuccLimit α)
    {C D : Set Ordinal.{0}} (hC : ClubIn α C) (hD : ClubIn α D) (ξ : Ordinal.{0}) (hξ : ξ < α) :
    ∃ β < α, ξ < β ∧ β.cof = ℵ₀ ∧ β ∈ C ∧ LimitOf D β := by
  have H : ∀ x : Iio α, ∃ y : Iio α, ∃ c ∈ C, ∃ d ∈ D, x.1 < c ∧ c < d ∧ d < y.1 := by
    intro x
    obtain ⟨c, hc, h1, h2⟩ := next hα hC x.1 x.2
    obtain ⟨d, hd, h3, h4⟩ := next hα hD c h2
    exact ⟨⟨Order.succ d, hα.succ_lt h4⟩, c, hc, d, hd, h1, h3, Order.lt_succ d⟩
  choose g c hcC d hdD h1 h2 h3 using H
  let s : ℕ → Iio α := fun n => g^[n] ⟨ξ, hξ⟩
  have hs : ∀ n, s (n+1) = g (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have hm : StrictMono (fun n => (s n).1) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change (s n).1 < (s (n+1)).1
    rw [hs]
    exact (h1 _).trans ((h2 _).trans (h3 _))
  have hlt : (⨆ n, (s n).1) < α := by
    apply Ordinal.iSup_lt_of_lt_cof (by simpa using hc) fun n => (s n).2
  have hle : ∀ n, (s n).1 < ⨆ n, (s n).1 := fun n =>
    (hm (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup (fun n => (s n).1) (n+1))
  have hcof : (⨆ n, (s n).1).cof = ℵ₀ := by
    rw [Ordinal.cof_iSup hm]; simp
  refine ⟨⨆ n, (s n).1, hlt, hle 0, hcof, ?_, ?_, ?_⟩
  · have hcl : ∀ n, c (s n) < α := fun n => (h2 _).trans ((h3 _).trans (g (s n)).2)
    refine IsClub.isLUB_mem (x := ⟨_, hlt⟩) (t := range fun n => (⟨c (s n), hcl n⟩ : Iio α)) hC
      ?_ (range_nonempty _) ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact hcC _
    · rintro _ ⟨n, rfl⟩
      change c (s n) ≤ _
      refine le_trans ?_ (hle (n+1)).le
      rw [hs]
      exact ((h2 _).trans (h3 _)).le
    · intro b hb
      change (⨆ n, (s n).1) ≤ b.1
      refine Ordinal.iSup_le fun n => (h1 (s n)).le.trans ?_
      exact hb ⟨n, rfl⟩
  · rw [← Ordinal.one_lt_cof_iff, hcof]
    exact Cardinal.one_lt_aleph0
  · intro x hx
    obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).1 hx
    refine ⟨d (s n), hdD _, hn.trans ((h1 _).trans (h2 _)), ?_⟩
    refine lt_trans ?_ (hle (n+1))
    rw [hs]
    exact h3 _

theorem type_lt {X Y : Set Ordinal.{0}} (h : X ⊆ Y) {d : Ordinal.{0}} (hd : d ∈ Y)
    (hX : ∀ x ∈ X, x < d) : typeLT X < typeLT Y := by
  refine lt_of_le_of_lt ?_ (Ordinal.typein_lt_type (α := Y) (· < ·) ⟨d, hd⟩)
  change typeLT X ≤ typeLT (Iio (⟨d, hd⟩ : Y))
  rw [Ordinal.type_le_iff']
  exact ⟨RelEmbedding.ofMonotone (fun x => ⟨⟨x.1, h x.2⟩, hX _ x.2⟩) fun a b hab => hab⟩

theorem strong_col (h : StrongReflection) : ColouredReflection := by
  intro S hS f hf
  obtain ⟨ν, hν⟩ := pigeon S hS f hf
  obtain ⟨α, h1, h2, C, h3, h4⟩ := h _ hν
  exact ⟨α, h1, h2, C, ν, h3, h4⟩

theorem om_pos : (0 : Ordinal.{0}) < ω_ 2 := Ordinal.omega_pos _

theorem stat_univ : Stat univ := by
  intro t ht
  have hc : ℵ₀ < (ω_ 3 : Ordinal.{0}).cof := by
    have h := cof3
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof] at h
    rw [Cardinal.lift_injective h, ← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.2 (by norm_num)
  have hl : Order.IsSuccLimit (ω_ 3 : Ordinal.{0}) :=
    Ordinal.one_lt_cof_iff.1 (Cardinal.one_lt_aleph0.trans hc)
  have ht' : ClubIn (ω_ 3) (Subtype.val '' t) := by
    unfold ClubIn
    rwa [preimage_image_eq _ Subtype.val_injective]
  obtain ⟨β, h1, -, h2, ⟨x, hx, rfl⟩, -⟩ := pt hc hl ht' ht' 0 (Ordinal.omega_pos _)
  exact ⟨x, ⟨trivial, h2⟩, hx⟩

theorem col_not_sq (h : ColouredReflection) : ¬ Square := by
  rintro ⟨D, hD⟩
  have hf : ∀ β, ∃ o : Ordinal.{0}, o < ω_ 2 ∧
      (typeLT (D β) < Ordinal.lift.{1,0} (ω_ 2) → Ordinal.lift.{1,0} o = typeLT (D β)) := by
    intro β
    by_cases hb : typeLT (D β) < Ordinal.lift.{1,0} (ω_ 2)
    · obtain ⟨o, ho, ho'⟩ := Ordinal.lt_lift_iff.1 hb
      exact ⟨o, ho, fun _ => ho'⟩
    · exact ⟨0, om_pos, fun h => absurd h hb⟩
  choose f hf1 hf2 using hf
  obtain ⟨α, hα, hcof, C, ν, hC, hν⟩ := h univ stat_univ f hf1
  have hc : ℵ₀ < α.cof := by
    rw [hcof, ← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.2 (by norm_num)
  have hl : Order.IsSuccLimit α := Ordinal.one_lt_cof_iff.1 (Cardinal.one_lt_aleph0.trans hc)
  obtain ⟨hs, hcl, hty, hco⟩ := hD α hα hl
  obtain ⟨β, b1, -, b3, b4, b5⟩ := pt hc hl hC hcl 0 hl.bot_lt
  obtain ⟨γ, c1, c2, c3, c4, c5⟩ := pt hc hl hC hcl β b1
  have small : ∀ β < α, LimitOf (D α) β → typeLT (D β) < Ordinal.lift.{1,0} (ω_ 2) := by
    intro β hβ hL
    obtain ⟨d, hd, h1, h2⟩ := next hl hcl β hβ
    refine lt_of_lt_of_le ?_ hty
    rw [hco β hβ hL]
    exact type_lt inter_subset_left hd fun x hx => lt_trans hx.2 h1
  have e : typeLT (D β) = typeLT (D γ) := by
    rw [← hf2 β (small β b1 b5), ← hf2 γ (small γ c1 c5), (hν β b4 b1 b3).2, (hν γ c4 c1 c3).2]
  refine e.not_lt ?_
  obtain ⟨d, hd, h1, h2⟩ := c5.2 β c2
  rw [hco β b1 b5, hco γ c1 c5]
  exact type_lt (d := d) (fun x hx => ⟨hx.1, lt_trans hx.2 c2⟩) ⟨hd, h2⟩ fun x hx => lt_trans hx.2 h1

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_304677.main := by
  refine ⟨⟨OMA_Helpers.strong_col, fun h S hS => ?_⟩,
    fun h => OMA_Helpers.col_not_sq (OMA_Helpers.strong_col h)⟩
  obtain ⟨α, h1, h2, C, ν, h3, h4⟩ := h S hS (fun _ => 0) (fun _ => OMA_Helpers.om_pos)
  exact ⟨α, h1, h2, C, h3, fun β a b c => (h4 β a b c).1⟩
