import OMAStatements.S_mo_491587
import Mathlib

namespace OMAHelper
open OMA.S_mo_491587

theorem add_zero' (C : CurvePic) (a : C.Pic) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

theorem cancel_left (C : CurvePic) (a b : C.Pic) : C.add a (C.add (C.neg a) b) = b := by
  rw [← C.add_assoc, C.add_neg, C.zero_add]

theorem left_comm (C : CurvePic) (a b c : C.Pic) :
    C.add a (C.add b c) = C.add b (C.add a c) := by
  rw [← C.add_assoc, C.add_comm a b, C.add_assoc]

theorem invTwist {C : CurvePic} (E : Rank2Bundle C) (N : C.Pic) :
    hartshorneInv (twist E N) = -(C.deg E.det) - 2 * C.deg N := by
  show -(C.deg (C.add E.det (C.add N N))) = _
  rw [C.deg_add, C.deg_add]; ring

theorem shift (C : CurvePic) (M N L : C.Pic) :
    C.add M (C.add (C.add N (C.neg M)) L) = C.add N L := by
  rw [C.add_assoc, left_comm C M N, cancel_left]

theorem part1 : Part1 := by
  intro C E
  refine ⟨?_, ?_, ?_⟩
  · intro N₁ N₂ h₁ h₂
    have hd : C.deg N₁ = C.deg N₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · apply h₂.2 (C.add N₁ (C.neg N₂)) (by rw [C.deg_add, C.deg_neg]; omega)
        show E.HasTwistSec (C.add N₂ (C.add N₁ (C.neg N₂)))
        rw [C.add_comm N₁, cancel_left]
        have := h₁.1
        change E.HasTwistSec (C.add N₁ C.zero) at this
        rwa [add_zero'] at this
      · apply h₁.2 (C.add N₂ (C.neg N₁)) (by rw [C.deg_add, C.deg_neg]; omega)
        show E.HasTwistSec (C.add N₁ (C.add N₂ (C.neg N₁)))
        rw [C.add_comm N₂, cancel_left]
        have := h₂.1
        change E.HasTwistSec (C.add N₂ C.zero) at this
        rwa [add_zero'] at this
    refine ⟨hd, ?_⟩
    rw [invTwist, invTwist, hd]
  · intro N M h
    refine ⟨C.add N (C.neg M), ⟨?_, ?_⟩, ?_⟩
    · show E.HasTwistSec (C.add M (C.add (C.add N (C.neg M)) C.zero))
      rw [shift]; exact h.1
    · intro L hL hs
      apply h.2 L hL
      change E.HasTwistSec (C.add M (C.add (C.add N (C.neg M)) L)) at hs
      rw [shift] at hs; exact hs
    · show -(C.deg (C.add (C.add E.det (C.add M M))
          (C.add (C.add N (C.neg M)) (C.add N (C.neg M))))) =
          -(C.deg (C.add E.det (C.add N N)))
      simp only [C.deg_add, C.deg_neg]; ring
  · intro N h
    refine ⟨by rw [invTwist, C.deg_neg]; unfold bundleDeg; ring, ?_⟩
    intro L hL
    rw [invTwist]; unfold bundleDeg
    by_contra hc; rw [not_le] at hc
    apply h.2 (C.add (C.neg L) (C.neg N)) (by rw [C.deg_add, C.deg_neg, C.deg_neg]; linarith)
    show E.HasTwistSec (C.add N (C.add (C.neg L) (C.neg N)))
    rw [left_comm C N, C.add_neg, add_zero']; exact hL

theorem part2 : Part2 := by
  intro C B f E₀ E_B h0 hp
  have hz : E_B.HasTwistSec B.zero := by rw [← f.pull_zero]; exact hp.2 _ h0.1
  refine ⟨hz, ?_⟩
  intro M hM
  have hdet : hartshorneInv E₀ = -(C.deg E₀.det) := rfl
  have hinv : hartshorneInv (twist E_B M) =
      (f.degMap : ℤ) * hartshorneInv E₀ + 2 * (-B.deg M) := by
    rw [invTwist, hp.1, f.deg_pull, hdet]; ring
  have hM0 : B.deg M ≤ 0 := by
    by_contra hc; rw [not_le] at hc
    apply hM.2 (B.neg M) (by rw [B.deg_neg]; omega)
    show E_B.HasTwistSec (B.add M (B.neg M))
    rw [B.add_neg]; exact hz
  refine ⟨hM0, hinv, by rw [hinv]; linarith, ⟨-B.deg M, by rw [hinv]; ring⟩, ?_⟩
  rw [hinv]
  constructor
  · intro heq
    refine ⟨hz, fun L hL hs => hM.2 (B.add L (B.neg M))
      (by rw [B.deg_add, B.deg_neg]; linarith) ?_⟩
    show E_B.HasTwistSec (B.add M (B.add L (B.neg M)))
    rw [B.add_comm L, cancel_left]; exact hs
  · intro hN
    have : ¬ B.deg M < 0 := fun hlt => hN.2 M hlt (by
      have := hM.1
      change E_B.HasTwistSec (B.add M B.zero) at this
      rwa [add_zero'] at this)
    linarith

theorem normDecomp (C : CurvePic) (L₁ L₂ : C.Pic) (hle : C.deg L₂ ≤ C.deg L₁) :
    IsNormalized (twist (decompBundle L₁ L₂) (C.neg L₁)) ∧
    hartshorneInv (twist (decompBundle L₁ L₂) (C.neg L₁)) = C.deg L₁ - C.deg L₂ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show C.HasSec (C.add L₁ (C.add (C.neg L₁) C.zero)) ∨
      C.HasSec (C.add L₂ (C.add (C.neg L₁) C.zero))
    left; rw [cancel_left]; exact C.hasSec_zero
  · intro L hL hs
    change C.HasSec (C.add L₁ (C.add (C.neg L₁) L)) ∨
      C.HasSec (C.add L₂ (C.add (C.neg L₁) L)) at hs
    rcases hs with hs | hs
    · rw [cancel_left] at hs; have := C.deg_nonneg_of_hasSec _ hs; linarith
    · have := C.deg_nonneg_of_hasSec _ hs
      rw [C.deg_add, C.deg_add, C.deg_neg] at this; linarith
  · rw [invTwist, C.deg_neg]
    show -(C.deg (C.add L₁ L₂)) - 2 * -C.deg L₁ = _
    rw [C.deg_add]; ring

theorem normDecomp' (C : CurvePic) (L₁ L₂ : C.Pic) (hle : C.deg L₁ ≤ C.deg L₂) :
    IsNormalized (twist (decompBundle L₁ L₂) (C.neg L₂)) ∧
    hartshorneInv (twist (decompBundle L₁ L₂) (C.neg L₂)) = C.deg L₂ - C.deg L₁ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show C.HasSec (C.add L₁ (C.add (C.neg L₂) C.zero)) ∨
      C.HasSec (C.add L₂ (C.add (C.neg L₂) C.zero))
    right; rw [cancel_left]; exact C.hasSec_zero
  · intro L hL hs
    change C.HasSec (C.add L₁ (C.add (C.neg L₂) L)) ∨
      C.HasSec (C.add L₂ (C.add (C.neg L₂) L)) at hs
    rcases hs with hs | hs
    · have := C.deg_nonneg_of_hasSec _ hs
      rw [C.deg_add, C.deg_add, C.deg_neg] at this; linarith
    · rw [cancel_left] at hs; have := C.deg_nonneg_of_hasSec _ hs; linarith
  · rw [invTwist, C.deg_neg]
    show -(C.deg (C.add L₁ L₂)) - 2 * -C.deg L₂ = _
    rw [C.deg_add]; ring

theorem part3 : Part3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro C L₁ L₂
    by_cases hle : C.deg L₂ ≤ C.deg L₁
    · obtain ⟨h1, h2⟩ := normDecomp C L₁ L₂ hle
      exact ⟨_, h1, by rw [h2, abs_of_nonneg (by linarith)]⟩
    · obtain ⟨h1, h2⟩ := normDecomp' C L₁ L₂ (by linarith)
      exact ⟨_, h1, by rw [h2, abs_of_neg (by linarith)]; ring⟩
  · intro C B f L₁ L₂ hle
    intro E₀ E_B
    have hd : (0:ℤ) ≤ f.degMap := by positivity
    obtain ⟨h1, _⟩ := normDecomp C L₁ L₂ hle
    refine ⟨h1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · show B.add (f.pull (C.add L₁ (C.neg L₁))) (f.pull (C.add L₂ (C.neg L₁))) =
        f.pull (C.add (C.add L₁ L₂) (C.add (C.neg L₁) (C.neg L₁)))
      rw [← f.pull_add]
      rw [C.add_neg, C.zero_add, C.add_assoc, left_comm C L₁ L₂, cancel_left]
    · intro L hL
      change C.HasSec (C.add L₁ (C.add (C.neg L₁) L)) ∨
        C.HasSec (C.add L₂ (C.add (C.neg L₁) L)) at hL
      show B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) (f.pull L)) ∨
        B.HasSec (B.add (f.pull (C.add L₂ (C.neg L₁))) (f.pull L))
      rw [← f.pull_add, ← f.pull_add, C.add_assoc, C.add_assoc]
      rcases hL with h | h
      · left; exact f.hasSec_pull _ h
      · right; exact f.hasSec_pull _ h
    · show B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) B.zero) ∨
        B.HasSec (B.add (f.pull (C.add L₂ (C.neg L₁))) B.zero)
      left; rw [C.add_neg, f.pull_zero, B.zero_add]; exact B.hasSec_zero
    · intro L hL hs
      change B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) L) ∨
        B.HasSec (B.add (f.pull (C.add L₂ (C.neg L₁))) L) at hs
      rcases hs with hs | hs
      · rw [C.add_neg, f.pull_zero, B.zero_add] at hs
        have := B.deg_nonneg_of_hasSec _ hs; omega
      · have h1 := B.deg_nonneg_of_hasSec _ hs
        rw [B.deg_add, f.deg_pull, C.deg_add, C.deg_neg] at h1
        nlinarith [mul_nonneg hd (sub_nonneg.mpr hle)]
    · show -(B.deg (B.add (f.pull (C.add L₁ (C.neg L₁))) (f.pull (C.add L₂ (C.neg L₁))))) =
        (f.degMap : ℤ) * -(C.deg (C.add (C.add L₁ L₂) (C.add (C.neg L₁) (C.neg L₁))))
      simp only [B.deg_add, f.deg_pull, C.deg_add, C.deg_neg]; ring
  · intro B f e he
    intro E_B
    have hd : (0:ℤ) ≤ f.degMap := by positivity
    have hpz : f.pull (projLineO 0) = B.zero := f.pull_zero
    have hinvEB : hartshorneInv E_B = (f.degMap : ℤ) * e := by
      show -(B.deg (B.add (f.pull (projLineO 0)) (f.pull (projLineO (-e))))) = f.degMap * e
      rw [B.deg_add, f.deg_pull, f.deg_pull]
      show -((f.degMap:ℤ) * 0 + f.degMap * (-e)) = _
      ring
    refine ⟨⟨Or.inl (show (0:ℤ) ≤ 0 + 0 by norm_num), ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hinvEB, ?_⟩
    · show ∀ L : ℤ, L < 0 → ¬ ((0:ℤ) ≤ 0 + L ∨ (0:ℤ) ≤ -e + L)
      intro L hL hs; omega
    · show -((0:ℤ) + -e) = e; ring
    · show B.add (f.pull (projLineO 0)) (f.pull (projLineO (-e))) =
        f.pull (projLinePic.add (projLineO 0) (projLineO (-e)))
      rw [f.pull_add]
    · intro L hL
      change projLinePic.HasSec (projLinePic.add (projLineO 0) L) ∨
        projLinePic.HasSec (projLinePic.add (projLineO (-e)) L) at hL
      show B.HasSec (B.add (f.pull (projLineO 0)) (f.pull L)) ∨
        B.HasSec (B.add (f.pull (projLineO (-e))) (f.pull L))
      rw [← f.pull_add, ← f.pull_add]
      rcases hL with h | h
      · left; exact f.hasSec_pull _ h
      · right; exact f.hasSec_pull _ h
    · show B.HasSec (B.add (f.pull (projLineO 0)) B.zero) ∨
        B.HasSec (B.add (f.pull (projLineO (-e))) B.zero)
      left; rw [hpz, B.zero_add]; exact B.hasSec_zero
    · intro L hL hs
      change B.HasSec (B.add (f.pull (projLineO 0)) L) ∨
        B.HasSec (B.add (f.pull (projLineO (-e))) L) at hs
      rcases hs with hs | hs
      · rw [hpz, B.zero_add] at hs
        have := B.deg_nonneg_of_hasSec _ hs; omega
      · have h1 := B.deg_nonneg_of_hasSec _ hs
        rw [B.deg_add, f.deg_pull] at h1
        have h2 : projLinePic.deg (projLineO (-e)) = -e := rfl
        rw [h2] at h1
        nlinarith [mul_nonneg hd he]
    · intro h2; rw [hinvEB, h2]; norm_num

def dbl : CurveMorphism projLinePic projLinePic where
  degMap := 2
  degMap_pos := by norm_num
  pull := fun (n : ℤ) => 2 * n
  pull_zero := by show (2:ℤ) * 0 = 0; norm_num
  pull_add := fun (a b : ℤ) => by show (2:ℤ) * (a + b) = 2 * a + 2 * b; ring
  pull_neg := fun (a : ℤ) => by show (2:ℤ) * -a = -(2 * a); ring
  deg_pull := fun (a : ℤ) => by show (2:ℤ) * a = ((2:ℕ):ℤ) * a; norm_num
  hasSec_pull := fun (a : ℤ) (h : (0:ℤ) ≤ a) => by show (0:ℤ) ≤ 2 * a; omega

def E0 : Rank2Bundle projLinePic := ⟨(1:ℤ), fun (L : ℤ) => 0 ≤ L⟩
def EB : Rank2Bundle projLinePic := ⟨(2:ℤ), fun (L : ℤ) => -1 ≤ L⟩

theorem part4 : Part4 := by
  refine ⟨?_, ?_⟩
  · intro e d k D₁ D₂
    refine ⟨by simp [numInter], by simp [numInter], by simp [numInter], ?_⟩
    simp only [numInter, numPull]; ring
  · refine ⟨projLinePic, projLinePic, dbl, E0, EB, (-1 : ℤ), rfl, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩,
      ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · show (0:ℤ) ≤ 0; exact le_refl _
    · show ∀ L : ℤ, L < 0 → ¬ (0:ℤ) ≤ L
      intro L hL h; omega
    · show -(1:ℤ) = -1; rfl
    · show (2:ℤ) = 2 * 1; rfl
    · show ∀ L : ℤ, (0:ℤ) ≤ L → (-1:ℤ) ≤ 2 * L
      intro L h; omega
    · intro h
      exact h.2 (-1 : ℤ) (show (-1:ℤ) < 0 by norm_num) (show (-1:ℤ) ≤ -1 from le_refl _)
    · show (-1:ℤ) ≤ -1 + 0; norm_num
    · show ∀ L : ℤ, L < 0 → ¬ (-1:ℤ) ≤ -1 + L
      intro L hL h; omega
    · show -((2:ℤ) + (-1 + -1)) = 0; rfl
    · show ((2:ℕ):ℤ) * -(1:ℤ) < -((2:ℤ) + (-1 + -1)); norm_num

end OMAHelper

theorem OMA.solution : type_of% @OMA.S_mo_491587.main :=
  ⟨OMAHelper.part1, OMAHelper.part2, OMAHelper.part3, OMAHelper.part4⟩
