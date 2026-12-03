import OMAStatements.S_arxiv_2302_00352
import Mathlib

open OMA.S_arxiv_2302_00352

lemma isFlip_compl_iff {V : Type} (G H : SimpleGraph V) (k : ℕ) :
    IsFlip Gᶜ H k ↔ IsFlip G H k := by
  constructor
  · rintro ⟨part, toggle, hsymm, hadj⟩
    refine ⟨part, fun a b ↦ ¬ toggle a b, ⟨fun a b h hab ↦ h (hsymm.symm b a hab)⟩, ?_⟩
    intro v w hvw
    rw [hadj v w hvw]
    simp only [G.compl_adj, hvw, ne_eq, not_false_eq_true, true_and, not_not]
    tauto
  · rintro ⟨part, toggle, hsymm, hadj⟩
    refine ⟨part, fun a b ↦ ¬ toggle a b, ⟨fun a b h hab ↦ h (hsymm.symm b a hab)⟩, ?_⟩
    intro v w hvw
    rw [hadj v w hvw]
    simp only [G.compl_adj, hvw, ne_eq, not_false_eq_true, true_and, not_not]
    tauto

lemma isFlip_compl_self {V : Type} (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    IsFlip Gᶜ G k := by
  refine ⟨fun _ ↦ ⟨0, hk⟩, fun _ _ ↦ True, ⟨fun _ _ _ ↦ trivial⟩, ?_⟩
  intro v w hvw
  simp [G.compl_adj, hvw]

lemma wins_mono_legal {V : Type} {legal₁ legal₂ : SimpleGraph V → Prop}
    (h : ∀ H, legal₁ H → legal₂ H) {r : ℕ∞} {G : SimpleGraph V} {v : V}
    (hw : Wins legal₁ r G v) : Wins legal₂ r G v := by
  induction hw with
  | move G v H hH _ ih =>
    exact Wins.move G v H (h H hH) (fun w hw1 hw2 ↦ ih w hw1 hw2)

lemma wins_compl_of_wins {V : Type} (G : SimpleGraph V) (r : ℕ∞) (k : ℕ)
    (h : ∀ v, Wins (fun H ↦ IsFlip G H k) r G v) :
    ∀ v, Wins (fun H ↦ IsFlip Gᶜ H k) r Gᶜ v := by
  intro v
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · cases h v with
    | move _ _ _ hH _ =>
      rcases hH with ⟨part, _⟩
      exact False.elim (Fin.elim0 (part v))
  · refine Wins.move Gᶜ v G (isFlip_compl_self G hk) ?_
    intro w _ _
    exact wins_mono_legal (fun H hH ↦ (isFlip_compl_iff G H k).mpr hH) (h w)

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352.main := by
  intro V _ G r
  unfold flipWidth
  congr 1
  ext k
  constructor
  · intro h
    have h' := wins_compl_of_wins Gᶜ r k h
    simp only [compl_compl] at h'
    exact h'
  · exact wins_compl_of_wins G r k
