import OMAStatements.S_mo_371129
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_371129

lemma toNormal {f : Ordinal.{0} → Ordinal.{0}} (h : IsNormalFun f) : Order.IsNormal f := by
  rw [Order.isNormal_iff]
  refine ⟨h.1, fun o ho y hy => h.2 o ?_ ?_ y hy⟩
  · rintro rfl
    exact ho.not_isMin isMin_bot
  · intro a ha
    exact ho.succ_lt ha

lemma club_fix (α : Ordinal.{0}) (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (hF : ∀ δ < α, IsNormalFun (F δ)) :
    OMA.S_mo_371129.IsClub (fun γ => ∀ δ < α, F δ γ = γ) := by
  refine ⟨fun a => ?_, ?_⟩
  · refine ⟨Ordinal.nfpFamily (fun i : Set.Iio α => F i.1) a, Ordinal.le_nfpFamily _ _, ?_⟩
    intro δ hδ
    exact Ordinal.nfpFamily_fp (f := fun i : Set.Iio α => F i.1) (i := ⟨δ, hδ⟩)
      (toNormal (hF δ hδ)) a
  · intro s hs hsm hP δ hδ
    have hb : BddAbove s := Ordinal.bddAbove_of_small
    rw [(toNormal (hF δ hδ)).map_sSup hs hb]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hP y hy δ hδ]; exact hy
    · intro hx
      exact ⟨x, hx, hP x hx δ hδ⟩

lemma enum_eq (P : Ordinal.{0} → Prop) (α : Ordinal.{0}) :
    enumClub P α = sInf {γ | P γ ∧ ∀ β, β < α → enumClub P β < γ} := by
  unfold enumClub
  rw [WellFoundedLT.fix_eq]

lemma enum_mem {P : Ordinal.{0} → Prop} (h : OMA.S_mo_371129.IsClub P) (α : Ordinal.{0}) :
    P (enumClub P α) ∧ ∀ β, β < α → enumClub P β < enumClub P α := by
  have hne : {γ | P γ ∧ ∀ β, β < α → enumClub P β < γ}.Nonempty := by
    have hb : BddAbove (enumClub P '' Set.Iio α) := Ordinal.bddAbove_of_small
    obtain ⟨b, hb⟩ := hb
    obtain ⟨γ, h1, h2⟩ := h.1 (Order.succ b)
    exact ⟨γ, h2, fun β hβ => (Order.lt_succ_of_le (hb ⟨β, hβ, rfl⟩)).trans_le h1⟩
  have := csInf_mem hne
  rw [← enum_eq] at this
  exact this

lemma enum_le {P : Ordinal.{0} → Prop} {α γ : Ordinal.{0}} (h : P γ)
    (h2 : ∀ β, β < α → enumClub P β < γ) : enumClub P α ≤ γ := by
  rw [enum_eq]
  exact csInf_le' ⟨h, h2⟩

lemma enum_normal {P : Ordinal.{0} → Prop} (h : OMA.S_mo_371129.IsClub P) :
    IsNormalFun (enumClub P) := by
  have hm : StrictMono (enumClub P) := fun a b hab => (enum_mem h b).2 a hab
  refine ⟨hm, fun o ho hl y hy => ?_⟩
  have hb : BddAbove (enumClub P '' Set.Iio o) := Ordinal.bddAbove_of_small
  have hne : (enumClub P '' Set.Iio o).Nonempty :=
    ⟨_, 0, pos_iff_ne_zero.2 ho, rfl⟩
  have hs : P (sSup (enumClub P '' Set.Iio o)) := by
    refine h.2 _ hne inferInstance ?_
    rintro _ ⟨a, _, rfl⟩
    exact (enum_mem h a).1
  refine (enum_le hs fun β hβ => ?_).trans (csSup_le hne ?_)
  · exact (hm (lt_add_one β)).trans_le (le_csSup hb ⟨β + 1, hl β hβ, rfl⟩)
  · rintro _ ⟨a, ha, rfl⟩
    exact hy a ha

lemma enum_surj {P : Ordinal.{0} → Prop} (h : OMA.S_mo_371129.IsClub P) (γ : Ordinal.{0})
    (hγ : P γ) : ∃ α, enumClub P α = γ := by
  have hm : StrictMono (enumClub P) := (enum_normal h).1
  have hne : {α | γ ≤ enumClub P α}.Nonempty := ⟨γ, hm.le_apply⟩
  refine ⟨sInf {α | γ ≤ enumClub P α}, le_antisymm (enum_le hγ fun β hβ => ?_) (csInf_mem hne)⟩
  exact not_le.1 fun hc => notMem_of_lt_csInf' hβ hc

lemma veblen_zero (f : Ordinal.{0} → Ordinal.{0}) : veblen f 0 = f := by
  unfold veblen
  rw [WellFoundedLT.fix_eq]
  simp

lemma veblen_pos (f : Ordinal.{0} → Ordinal.{0}) {α : Ordinal.{0}} (h : α ≠ 0) :
    veblen f α = enumClub (fun γ => ∀ δ < α, veblen f δ γ = γ) := by
  unfold veblen
  rw [WellFoundedLT.fix_eq, if_neg h]

lemma veblen_normal {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) (α : Ordinal.{0}) :
    IsNormalFun (veblen f α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h : α = 0
    · rw [h, veblen_zero]; exact hf
    · rw [veblen_pos f h]
      exact enum_normal (club_fix α (veblen f) ih)

lemma veblen_fix {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) {δ α : Ordinal.{0}}
    (β : Ordinal.{0}) (h : δ < α) : veblen f δ (veblen f α β) = veblen f α β := by
  have h0 : α ≠ 0 := (pos_of_gt h).ne'
  rw [veblen_pos f h0]
  exact (enum_mem (club_fix α (veblen f) fun δ _ => veblen_normal hf δ) β).1 δ h

lemma diag_pos {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) (h0 : 0 < f 0)
    (α : Ordinal.{0}) : 0 < veblen f α 0 := by
  by_cases h : α = 0
  · rw [h, veblen_zero]; exact h0
  · have h1 := veblen_fix hf 0 (pos_iff_ne_zero.2 h)
    rw [veblen_zero] at h1
    rw [← h1]
    exact h0.trans_le (hf.1.monotone zero_le)

lemma diag_normal {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) (h0 : 0 < f 0) :
    IsNormalFun (veblenDiag f) := by
  have hm : StrictMono (veblenDiag f) := by
    intro a b hab
    have h1 := veblen_fix hf 0 hab
    have h2 := (veblen_normal hf a).1 (diag_pos hf h0 b)
    rw [h1] at h2
    exact h2
  refine ⟨hm, fun o ho hl y hy => ?_⟩
  have hb : ∀ δ, BddAbove (veblenDiag f '' Set.Ioo δ o) := fun δ =>
    ⟨veblenDiag f o, by rintro _ ⟨a, ha, rfl⟩; exact (hm ha.2).le⟩
  have hne : ∀ δ < o, (veblenDiag f '' Set.Ioo δ o).Nonempty := fun δ hδ =>
    ⟨_, δ + 1, ⟨lt_add_one δ, hl δ hδ⟩, rfl⟩
  have ho' : 0 < o := pos_iff_ne_zero.2 ho
  have key : ∀ δ < o, veblen f δ (sSup (veblenDiag f '' Set.Ioo 0 o)) =
      sSup (veblenDiag f '' Set.Ioo 0 o) := by
    intro δ hδ
    have he : sSup (veblenDiag f '' Set.Ioo 0 o) = sSup (veblenDiag f '' Set.Ioo δ o) := by
      apply le_antisymm
      · refine csSup_le (hne 0 ho') ?_
        rintro _ ⟨a, ha, rfl⟩
        have hmx : max a δ < o := max_lt ha.2 hδ
        refine le_trans (hm.monotone ((le_max_left a δ).trans (lt_add_one _).le))
          (le_csSup (hb δ) ⟨max a δ + 1, ⟨?_, hl _ hmx⟩, rfl⟩)
        exact (le_max_right a δ).trans_lt (lt_add_one _)
      · refine csSup_le (hne δ hδ) ?_
        rintro _ ⟨a, ha, rfl⟩
        exact le_csSup (hb 0) ⟨a, ⟨pos_of_gt ha.1, ha.2⟩, rfl⟩
    rw [he, (toNormal (veblen_normal hf δ)).map_sSup (hne δ hδ) (hb δ), Set.image_image]
    congr 1
    exact Set.image_congr fun a ha => veblen_fix hf 0 ha.1
  have h1 : veblenDiag f o ≤ sSup (veblenDiag f '' Set.Ioo 0 o) := by
    unfold veblenDiag at key ⊢
    rw [veblen_pos f ho]
    exact enum_le key fun β hβ => absurd hβ (not_lt.2 zero_le)
  refine h1.trans (csSup_le (hne 0 ho') ?_)
  rintro _ ⟨a, ha, rfl⟩
  exact hy a ha.2

lemma club_one {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) :
    OMA.S_mo_371129.IsClub (fun γ => f γ = γ) := by
  have h := club_fix 1 (fun _ => f) fun _ _ => hf
  have he : (fun γ => ∀ δ < (1 : Ordinal.{0}), f γ = γ) = fun γ => f γ = γ := by
    funext γ
    exact propext ⟨fun h => h 0 zero_lt_one, fun h _ _ => h⟩
  rwa [he] at h

lemma meta_normal {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalFun f) (h0 : 0 < f 0) (n : ℕ) :
    IsNormalFun (metaVeblen f n) ∧ 0 < metaVeblen f n 0 := by
  induction n with
  | zero => exact ⟨hf, h0⟩
  | succ n ih => exact ⟨diag_normal ih.1 ih.2, diag_pos ih.1 ih.2 0⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_371129.main := by
  refine ⟨fun P h => ⟨enum_normal h, fun α => (enum_mem h α).1, enum_surj h⟩, club_fix, ?_⟩
  intro f hf h0
  have hc := club_one (diag_normal hf h0)
  exact ⟨veblen_normal hf, fun δ α β h => veblen_fix hf β h,
    ⟨diag_normal hf h0, diag_pos hf h0 0⟩,
    ⟨enum_normal hc, fun β => (enum_mem hc β).1, enum_surj hc⟩,
    fun n => ⟨(meta_normal hf h0 n).1, (meta_normal hf h0 n).2,
      (club_one (meta_normal hf h0 n).1).1⟩⟩
